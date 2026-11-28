module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.Bounds

/-! # Gram checks for row 22008 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram1_right.bind (run row22008Orientation.signs 2 0x712073b8))).map Grid.toRows)
private def box22008_9_gram31_run0 : Option (Grid 12) := box22008_9_gram31_run0Rows.map Grid.ofRows
private theorem box22008_9_gram31_run0_eq : (box22008_9_gram1_right.bind (run row22008Orientation.signs 2 0x712073b8)) = box22008_9_gram31_run0 := by decide +kernel

private theorem box22008_9_gram31_run : box22008_9_gram1_right.bind (run row22008Orientation.signs 2 0x712073b8) = box22008_9_gram31_run0 :=
  box22008_9_gram31_run0_eq

private def box22008_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram31_run0 0 0 1 11 (70274246969371) false).map Grid.toRows)
private def box22008_9_gram31_left : Option (Grid 12) := box22008_9_gram31_leftRows.map Grid.ofRows
private theorem box22008_9_gram31_left_eq : splitChild? row22008Orientation.signs box22008_9_gram31_run0 0 0 1 11 (70274246969371) false = box22008_9_gram31_left := by decide +kernel

private def box22008_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram31_run0 0 0 1 11 (70274246969371) true).map Grid.toRows)
private def box22008_9_gram31_right : Option (Grid 12) := box22008_9_gram31_rightRows.map Grid.ofRows
private theorem box22008_9_gram31_right_eq : splitChild? row22008Orientation.signs box22008_9_gram31_run0 0 0 1 11 (70274246969371) true = box22008_9_gram31_right := by decide +kernel

private theorem box22008_9_gram32_run : box22008_9_gram31_left.bind (run row22008Orientation.signs 0 0x0) = box22008_9_gram31_left :=
  run_from_zero row22008Orientation.signs 0 box22008_9_gram31_left

private def box22008_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram31_left 0 0 3 11 (-95233451326920) false).map Grid.toRows)
private def box22008_9_gram32_left : Option (Grid 12) := box22008_9_gram32_leftRows.map Grid.ofRows
private theorem box22008_9_gram32_left_eq : splitChild? row22008Orientation.signs box22008_9_gram31_left 0 0 3 11 (-95233451326920) false = box22008_9_gram32_left := by decide +kernel

private def box22008_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram31_left 0 0 3 11 (-95233451326920) true).map Grid.toRows)
private def box22008_9_gram32_right : Option (Grid 12) := box22008_9_gram32_rightRows.map Grid.ofRows
private theorem box22008_9_gram32_right_eq : splitChild? row22008Orientation.signs box22008_9_gram31_left 0 0 3 11 (-95233451326920) true = box22008_9_gram32_right := by decide +kernel

private def box22008_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram32_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083))).map Grid.toRows)
private def box22008_9_gram33_run0 : Option (Grid 12) := box22008_9_gram33_run0Rows.map Grid.ofRows
private theorem box22008_9_gram33_run0_eq : (box22008_9_gram32_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083)) = box22008_9_gram33_run0 := by decide +kernel

private theorem box22008_9_gram33_run : box22008_9_gram32_left.bind (run row22008Orientation.signs 3 0xa283a3b8b083) = box22008_9_gram33_run0 :=
  box22008_9_gram33_run0_eq

private def box22008_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram33_run0 0 0 1 11 (47885108687234) false).map Grid.toRows)
private def box22008_9_gram33_left : Option (Grid 12) := box22008_9_gram33_leftRows.map Grid.ofRows
private theorem box22008_9_gram33_left_eq : splitChild? row22008Orientation.signs box22008_9_gram33_run0 0 0 1 11 (47885108687234) false = box22008_9_gram33_left := by decide +kernel

private def box22008_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram33_run0 0 0 1 11 (47885108687234) true).map Grid.toRows)
private def box22008_9_gram33_right : Option (Grid 12) := box22008_9_gram33_rightRows.map Grid.ofRows
private theorem box22008_9_gram33_right_eq : splitChild? row22008Orientation.signs box22008_9_gram33_run0 0 0 1 11 (47885108687234) true = box22008_9_gram33_right := by decide +kernel

private def box22008_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram33_left.bind (run row22008Orientation.signs 2 0xa5b1a1b8))).map Grid.toRows)
private def box22008_9_gram34_run0 : Option (Grid 12) := box22008_9_gram34_run0Rows.map Grid.ofRows
private theorem box22008_9_gram34_run0_eq : (box22008_9_gram33_left.bind (run row22008Orientation.signs 2 0xa5b1a1b8)) = box22008_9_gram34_run0 := by decide +kernel

private theorem box22008_9_gram34_run : box22008_9_gram33_left.bind (run row22008Orientation.signs 2 0xa5b1a1b8) = box22008_9_gram34_run0 :=
  box22008_9_gram34_run0_eq

private def box22008_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram34_run0 0 0 3 11 (-113256799719219) false).map Grid.toRows)
private def box22008_9_gram34_left : Option (Grid 12) := box22008_9_gram34_leftRows.map Grid.ofRows
private theorem box22008_9_gram34_left_eq : splitChild? row22008Orientation.signs box22008_9_gram34_run0 0 0 3 11 (-113256799719219) false = box22008_9_gram34_left := by decide +kernel

private def box22008_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram34_run0 0 0 3 11 (-113256799719219) true).map Grid.toRows)
private def box22008_9_gram34_right : Option (Grid 12) := box22008_9_gram34_rightRows.map Grid.ofRows
private theorem box22008_9_gram34_right_eq : splitChild? row22008Orientation.signs box22008_9_gram34_run0 0 0 3 11 (-113256799719219) true = box22008_9_gram34_right := by decide +kernel

private def box22008_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram34_left.bind (run row22008Orientation.signs 32 0x92a4a294926494a392a342a3a253a943a24343a243b1b4a153813210a1b421a4a1938193a243b4a143919460a1b491b39083a253a5b1b4a18051a9b8a3b8a1b891b898b381b3))).map Grid.toRows)
private def box22008_9_gram35_run0 : Option (Grid 12) := box22008_9_gram35_run0Rows.map Grid.ofRows
private theorem box22008_9_gram35_run0_eq : (box22008_9_gram34_left.bind (run row22008Orientation.signs 32 0x92a4a294926494a392a342a3a253a943a24343a243b1b4a153813210a1b421a4a1938193a243b4a143919460a1b491b39083a253a5b1b4a18051a9b8a3b8a1b891b898b381b3)) = box22008_9_gram35_run0 := by decide +kernel

private def box22008_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram35_run0.bind (run row22008Orientation.signs 3 0x92a4a2949264))).map Grid.toRows)
private def box22008_9_gram35_run32 : Option (Grid 12) := box22008_9_gram35_run32Rows.map Grid.ofRows
private theorem box22008_9_gram35_run32_eq : (box22008_9_gram35_run0.bind (run row22008Orientation.signs 3 0x92a4a2949264)) = box22008_9_gram35_run32 := by decide +kernel

private theorem box22008_9_gram35_run : box22008_9_gram34_left.bind (run row22008Orientation.signs 35 0x92a4a294926494a392a342a3a253a943a24343a243b1b4a153813210a1b421a4a1938193a243b4a143919460a1b491b39083a253a5b1b4a18051a9b8a3b8a1b891b898b381b3) = box22008_9_gram35_run32 :=
  run_from_eq row22008Orientation.signs 32 3 0x92a4a294926494a392a342a3a253a943a24343a243b1b4a153813210a1b421a4a1938193a243b4a143919460a1b491b39083a253a5b1b4a18051a9b8a3b8a1b891b898b381b3 box22008_9_gram35_run0_eq (box22008_9_gram35_run32_eq)

def box22008_9_gram35 : Tree 12 := .close 35 0x92a4a294926494a392a342a3a253a943a24343a243b1b4a153813210a1b421a4a1938193a243b4a143919460a1b491b39083a253a5b1b4a18051a9b8a3b8a1b891b898b381b3
private theorem box22008_9_gram35_checked : box22008_9_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram35_run (by decide +kernel)

private def box22008_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram34_right.bind (run row22008Orientation.signs 5 0xa5b3a5b153baa3b8a1b3))).map Grid.toRows)
private def box22008_9_gram36_run0 : Option (Grid 12) := box22008_9_gram36_run0Rows.map Grid.ofRows
private theorem box22008_9_gram36_run0_eq : (box22008_9_gram34_right.bind (run row22008Orientation.signs 5 0xa5b3a5b153baa3b8a1b3)) = box22008_9_gram36_run0 := by decide +kernel

private theorem box22008_9_gram36_run : box22008_9_gram34_right.bind (run row22008Orientation.signs 5 0xa5b3a5b153baa3b8a1b3) = box22008_9_gram36_run0 :=
  box22008_9_gram36_run0_eq

def box22008_9_gram36 : Tree 12 := .close 5 0xa5b3a5b153baa3b8a1b3
private theorem box22008_9_gram36_checked : box22008_9_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram36_run (by decide +kernel)

def box22008_9_gram34 : Tree 12 := .split 2 0xa5b1a1b8 3 11 (-113256799719219) box22008_9_gram35 box22008_9_gram36
private theorem box22008_9_gram34_checked : box22008_9_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram34_run box22008_9_gram34_left_eq box22008_9_gram34_right_eq box22008_9_gram35_checked box22008_9_gram36_checked

private def box22008_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram33_right.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_9_gram37_run0 : Option (Grid 12) := box22008_9_gram37_run0Rows.map Grid.ofRows
private theorem box22008_9_gram37_run0_eq : (box22008_9_gram33_right.bind (run row22008Orientation.signs 1 0xb051)) = box22008_9_gram37_run0 := by decide +kernel

private theorem box22008_9_gram37_run : box22008_9_gram33_right.bind (run row22008Orientation.signs 1 0xb051) = box22008_9_gram37_run0 :=
  box22008_9_gram37_run0_eq

private def box22008_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram37_run0 0 0 3 11 (-113256799719219) false).map Grid.toRows)
private def box22008_9_gram37_left : Option (Grid 12) := box22008_9_gram37_leftRows.map Grid.ofRows
private theorem box22008_9_gram37_left_eq : splitChild? row22008Orientation.signs box22008_9_gram37_run0 0 0 3 11 (-113256799719219) false = box22008_9_gram37_left := by decide +kernel

private def box22008_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram37_run0 0 0 3 11 (-113256799719219) true).map Grid.toRows)
private def box22008_9_gram37_right : Option (Grid 12) := box22008_9_gram37_rightRows.map Grid.ofRows
private theorem box22008_9_gram37_right_eq : splitChild? row22008Orientation.signs box22008_9_gram37_run0 0 0 3 11 (-113256799719219) true = box22008_9_gram37_right := by decide +kernel

private def box22008_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram37_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_9_gram38_run0 : Option (Grid 12) := box22008_9_gram38_run0Rows.map Grid.ofRows
private theorem box22008_9_gram38_run0_eq : (box22008_9_gram37_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_9_gram38_run0 := by decide +kernel

private theorem box22008_9_gram38_run : box22008_9_gram37_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_9_gram38_run0 :=
  box22008_9_gram38_run0_eq

private def box22008_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram38_run0 0 0 1 11 (59079677828302) false).map Grid.toRows)
private def box22008_9_gram38_left : Option (Grid 12) := box22008_9_gram38_leftRows.map Grid.ofRows
private theorem box22008_9_gram38_left_eq : splitChild? row22008Orientation.signs box22008_9_gram38_run0 0 0 1 11 (59079677828302) false = box22008_9_gram38_left := by decide +kernel

private def box22008_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram38_run0 0 0 1 11 (59079677828302) true).map Grid.toRows)
private def box22008_9_gram38_right : Option (Grid 12) := box22008_9_gram38_rightRows.map Grid.ofRows
private theorem box22008_9_gram38_right_eq : splitChild? row22008Orientation.signs box22008_9_gram38_run0 0 0 1 11 (59079677828302) true = box22008_9_gram38_right := by decide +kernel

private def box22008_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram38_left.bind (run row22008Orientation.signs 32 0xa49343a243b14391b4a094a0b4909460321021a4a0b3a1939083a253a5b1a0b180b140b191b0b4a0b49094605310a1b881b3a0b3a083908380b150b1b051b031))).map Grid.toRows)
private def box22008_9_gram39_run0 : Option (Grid 12) := box22008_9_gram39_run0Rows.map Grid.ofRows
private theorem box22008_9_gram39_run0_eq : (box22008_9_gram38_left.bind (run row22008Orientation.signs 32 0xa49343a243b14391b4a094a0b4909460321021a4a0b3a1939083a253a5b1a0b180b140b191b0b4a0b49094605310a1b881b3a0b3a083908380b150b1b051b031)) = box22008_9_gram39_run0 := by decide +kernel

private theorem box22008_9_gram39_run : box22008_9_gram38_left.bind (run row22008Orientation.signs 32 0xa49343a243b14391b4a094a0b4909460321021a4a0b3a1939083a253a5b1a0b180b140b191b0b4a0b49094605310a1b881b3a0b3a083908380b150b1b051b031) = box22008_9_gram39_run0 :=
  box22008_9_gram39_run0_eq

def box22008_9_gram39 : Tree 12 := .close 32 0xa49343a243b14391b4a094a0b4909460321021a4a0b3a1939083a253a5b1a0b180b140b191b0b4a0b49094605310a1b881b3a0b3a083908380b150b1b051b031
private theorem box22008_9_gram39_checked : box22008_9_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram39_run (by decide +kernel)

private def box22008_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram38_right.bind (run row22008Orientation.signs 12 0xa6909460a0b3b083a083908380b380b1a1b8b08380b1b051))).map Grid.toRows)
private def box22008_9_gram40_run0 : Option (Grid 12) := box22008_9_gram40_run0Rows.map Grid.ofRows
private theorem box22008_9_gram40_run0_eq : (box22008_9_gram38_right.bind (run row22008Orientation.signs 12 0xa6909460a0b3b083a083908380b380b1a1b8b08380b1b051)) = box22008_9_gram40_run0 := by decide +kernel

private theorem box22008_9_gram40_run : box22008_9_gram38_right.bind (run row22008Orientation.signs 12 0xa6909460a0b3b083a083908380b380b1a1b8b08380b1b051) = box22008_9_gram40_run0 :=
  box22008_9_gram40_run0_eq

private def box22008_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram40_run0 0 0 3 11 (-122268473915368) false).map Grid.toRows)
private def box22008_9_gram40_left : Option (Grid 12) := box22008_9_gram40_leftRows.map Grid.ofRows
private theorem box22008_9_gram40_left_eq : splitChild? row22008Orientation.signs box22008_9_gram40_run0 0 0 3 11 (-122268473915368) false = box22008_9_gram40_left := by decide +kernel

private def box22008_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram40_run0 0 0 3 11 (-122268473915368) true).map Grid.toRows)
private def box22008_9_gram40_right : Option (Grid 12) := box22008_9_gram40_rightRows.map Grid.ofRows
private theorem box22008_9_gram40_right_eq : splitChild? row22008Orientation.signs box22008_9_gram40_run0 0 0 3 11 (-122268473915368) true = box22008_9_gram40_right := by decide +kernel

private def box22008_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram40_left.bind (run row22008Orientation.signs 25 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a09481939183a0839083a9b8a3b898b391b3a0b380b3b083))).map Grid.toRows)
private def box22008_9_gram41_run0 : Option (Grid 12) := box22008_9_gram41_run0Rows.map Grid.ofRows
private theorem box22008_9_gram41_run0_eq : (box22008_9_gram40_left.bind (run row22008Orientation.signs 25 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a09481939183a0839083a9b8a3b898b391b3a0b380b3b083)) = box22008_9_gram41_run0 := by decide +kernel

private theorem box22008_9_gram41_run : box22008_9_gram40_left.bind (run row22008Orientation.signs 25 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a09481939183a0839083a9b8a3b898b391b3a0b380b3b083) = box22008_9_gram41_run0 :=
  box22008_9_gram41_run0_eq

def box22008_9_gram41 : Tree 12 := .close 25 0x3120219691a461a4a16492a3a253a5b161b0b690a6909460a1b8a09481939183a0839083a9b8a3b898b391b3a0b380b3b083
private theorem box22008_9_gram41_checked : box22008_9_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram41_run (by decide +kernel)

private def box22008_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram40_right.bind (run row22008Orientation.signs 10 0xb640b610b41040a9a9b861a498b3a1b3a0b3b031))).map Grid.toRows)
private def box22008_9_gram42_run0 : Option (Grid 12) := box22008_9_gram42_run0Rows.map Grid.ofRows
private theorem box22008_9_gram42_run0_eq : (box22008_9_gram40_right.bind (run row22008Orientation.signs 10 0xb640b610b41040a9a9b861a498b3a1b3a0b3b031)) = box22008_9_gram42_run0 := by decide +kernel

private theorem box22008_9_gram42_run : box22008_9_gram40_right.bind (run row22008Orientation.signs 10 0xb640b610b41040a9a9b861a498b3a1b3a0b3b031) = box22008_9_gram42_run0 :=
  box22008_9_gram42_run0_eq

def box22008_9_gram42 : Tree 12 := .close 10 0xb640b610b41040a9a9b861a498b3a1b3a0b3b031
private theorem box22008_9_gram42_checked : box22008_9_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram42_run (by decide +kernel)

def box22008_9_gram40 : Tree 12 := .split 12 0xa6909460a0b3b083a083908380b380b1a1b8b08380b1b051 3 11 (-122268473915368) box22008_9_gram41 box22008_9_gram42
private theorem box22008_9_gram40_checked : box22008_9_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram40_run box22008_9_gram40_left_eq box22008_9_gram40_right_eq box22008_9_gram41_checked box22008_9_gram42_checked

def box22008_9_gram38 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (59079677828302) box22008_9_gram39 box22008_9_gram40
private theorem box22008_9_gram38_checked : box22008_9_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram38_run box22008_9_gram38_left_eq box22008_9_gram38_right_eq box22008_9_gram39_checked box22008_9_gram40_checked

private def box22008_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram37_right.bind (run row22008Orientation.signs 10 0xa931a1b5a5b3a1b391b3a19391b0b310a3b8b031))).map Grid.toRows)
private def box22008_9_gram43_run0 : Option (Grid 12) := box22008_9_gram43_run0Rows.map Grid.ofRows
private theorem box22008_9_gram43_run0_eq : (box22008_9_gram37_right.bind (run row22008Orientation.signs 10 0xa931a1b5a5b3a1b391b3a19391b0b310a3b8b031)) = box22008_9_gram43_run0 := by decide +kernel

private theorem box22008_9_gram43_run : box22008_9_gram37_right.bind (run row22008Orientation.signs 10 0xa931a1b5a5b3a1b391b3a19391b0b310a3b8b031) = box22008_9_gram43_run0 :=
  box22008_9_gram43_run0_eq

def box22008_9_gram43 : Tree 12 := .close 10 0xa931a1b5a5b3a1b391b3a19391b0b310a3b8b031
private theorem box22008_9_gram43_checked : box22008_9_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram43_run (by decide +kernel)

def box22008_9_gram37 : Tree 12 := .split 1 0xb051 3 11 (-113256799719219) box22008_9_gram38 box22008_9_gram43
private theorem box22008_9_gram37_checked : box22008_9_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram37_run box22008_9_gram37_left_eq box22008_9_gram37_right_eq box22008_9_gram38_checked box22008_9_gram43_checked

def box22008_9_gram33 : Tree 12 := .split 3 0xa283a3b8b083 1 11 (47885108687234) box22008_9_gram34 box22008_9_gram37
private theorem box22008_9_gram33_checked : box22008_9_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram33_run box22008_9_gram33_left_eq box22008_9_gram33_right_eq box22008_9_gram34_checked box22008_9_gram37_checked

private def box22008_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram32_right.bind (run row22008Orientation.signs 4 0x73b5b37575b3b753))).map Grid.toRows)
private def box22008_9_gram44_run0 : Option (Grid 12) := box22008_9_gram44_run0Rows.map Grid.ofRows
private theorem box22008_9_gram44_run0_eq : (box22008_9_gram32_right.bind (run row22008Orientation.signs 4 0x73b5b37575b3b753)) = box22008_9_gram44_run0 := by decide +kernel

private theorem box22008_9_gram44_run : box22008_9_gram32_right.bind (run row22008Orientation.signs 4 0x73b5b37575b3b753) = box22008_9_gram44_run0 :=
  box22008_9_gram44_run0_eq

def box22008_9_gram44 : Tree 12 := .close 4 0x73b5b37575b3b753
private theorem box22008_9_gram44_checked : box22008_9_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram44_run (by decide +kernel)

def box22008_9_gram32 : Tree 12 := .split 0 0x0 3 11 (-95233451326920) box22008_9_gram33 box22008_9_gram44
private theorem box22008_9_gram32_checked : box22008_9_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram32_run box22008_9_gram32_left_eq box22008_9_gram32_right_eq box22008_9_gram33_checked box22008_9_gram44_checked

private def box22008_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram31_right.bind (run row22008Orientation.signs 2 0x71b871b5))).map Grid.toRows)
private def box22008_9_gram45_run0 : Option (Grid 12) := box22008_9_gram45_run0Rows.map Grid.ofRows
private theorem box22008_9_gram45_run0_eq : (box22008_9_gram31_right.bind (run row22008Orientation.signs 2 0x71b871b5)) = box22008_9_gram45_run0 := by decide +kernel

private theorem box22008_9_gram45_run : box22008_9_gram31_right.bind (run row22008Orientation.signs 2 0x71b871b5) = box22008_9_gram45_run0 :=
  box22008_9_gram45_run0_eq

private def box22008_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram45_run0 0 0 3 11 (-95233451326920) false).map Grid.toRows)
private def box22008_9_gram45_left : Option (Grid 12) := box22008_9_gram45_leftRows.map Grid.ofRows
private theorem box22008_9_gram45_left_eq : splitChild? row22008Orientation.signs box22008_9_gram45_run0 0 0 3 11 (-95233451326920) false = box22008_9_gram45_left := by decide +kernel

private def box22008_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram45_run0 0 0 3 11 (-95233451326920) true).map Grid.toRows)
private def box22008_9_gram45_right : Option (Grid 12) := box22008_9_gram45_rightRows.map Grid.ofRows
private theorem box22008_9_gram45_right_eq : splitChild? row22008Orientation.signs box22008_9_gram45_run0 0 0 3 11 (-95233451326920) true = box22008_9_gram45_right := by decide +kernel

private def box22008_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram45_left.bind (run row22008Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box22008_9_gram46_run0 : Option (Grid 12) := box22008_9_gram46_run0Rows.map Grid.ofRows
private theorem box22008_9_gram46_run0_eq : (box22008_9_gram45_left.bind (run row22008Orientation.signs 1 0xa3b8)) = box22008_9_gram46_run0 := by decide +kernel

private theorem box22008_9_gram46_run : box22008_9_gram45_left.bind (run row22008Orientation.signs 1 0xa3b8) = box22008_9_gram46_run0 :=
  box22008_9_gram46_run0_eq

private def box22008_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram46_run0 0 0 1 11 (92663385251507) false).map Grid.toRows)
private def box22008_9_gram46_left : Option (Grid 12) := box22008_9_gram46_leftRows.map Grid.ofRows
private theorem box22008_9_gram46_left_eq : splitChild? row22008Orientation.signs box22008_9_gram46_run0 0 0 1 11 (92663385251507) false = box22008_9_gram46_left := by decide +kernel

private def box22008_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram46_run0 0 0 1 11 (92663385251507) true).map Grid.toRows)
private def box22008_9_gram46_right : Option (Grid 12) := box22008_9_gram46_rightRows.map Grid.ofRows
private theorem box22008_9_gram46_right_eq : splitChild? row22008Orientation.signs box22008_9_gram46_run0 0 0 1 11 (92663385251507) true = box22008_9_gram46_right := by decide +kernel

private def box22008_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram46_left.bind (run row22008Orientation.signs 1 0xa1b8))).map Grid.toRows)
private def box22008_9_gram47_run0 : Option (Grid 12) := box22008_9_gram47_run0Rows.map Grid.ofRows
private theorem box22008_9_gram47_run0_eq : (box22008_9_gram46_left.bind (run row22008Orientation.signs 1 0xa1b8)) = box22008_9_gram47_run0 := by decide +kernel

private theorem box22008_9_gram47_run : box22008_9_gram46_left.bind (run row22008Orientation.signs 1 0xa1b8) = box22008_9_gram47_run0 :=
  box22008_9_gram47_run0_eq

private def box22008_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram47_run0 0 0 3 11 (-113256799719219) false).map Grid.toRows)
private def box22008_9_gram47_left : Option (Grid 12) := box22008_9_gram47_leftRows.map Grid.ofRows
private theorem box22008_9_gram47_left_eq : splitChild? row22008Orientation.signs box22008_9_gram47_run0 0 0 3 11 (-113256799719219) false = box22008_9_gram47_left := by decide +kernel

private def box22008_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram47_run0 0 0 3 11 (-113256799719219) true).map Grid.toRows)
private def box22008_9_gram47_right : Option (Grid 12) := box22008_9_gram47_rightRows.map Grid.ofRows
private theorem box22008_9_gram47_right_eq : splitChild? row22008Orientation.signs box22008_9_gram47_run0 0 0 3 11 (-113256799719219) true = box22008_9_gram47_right := by decide +kernel

private def box22008_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram47_left.bind (run row22008Orientation.signs 7 0x9183b0838091a9b8a3b898b391b3))).map Grid.toRows)
private def box22008_9_gram48_run0 : Option (Grid 12) := box22008_9_gram48_run0Rows.map Grid.ofRows
private theorem box22008_9_gram48_run0_eq : (box22008_9_gram47_left.bind (run row22008Orientation.signs 7 0x9183b0838091a9b8a3b898b391b3)) = box22008_9_gram48_run0 := by decide +kernel

private theorem box22008_9_gram48_run : box22008_9_gram47_left.bind (run row22008Orientation.signs 7 0x9183b0838091a9b8a3b898b391b3) = box22008_9_gram48_run0 :=
  box22008_9_gram48_run0_eq

private def box22008_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram48_run0 0 0 1 11 (81468816110439) false).map Grid.toRows)
private def box22008_9_gram48_left : Option (Grid 12) := box22008_9_gram48_leftRows.map Grid.ofRows
private theorem box22008_9_gram48_left_eq : splitChild? row22008Orientation.signs box22008_9_gram48_run0 0 0 1 11 (81468816110439) false = box22008_9_gram48_left := by decide +kernel

private def box22008_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram48_run0 0 0 1 11 (81468816110439) true).map Grid.toRows)
private def box22008_9_gram48_right : Option (Grid 12) := box22008_9_gram48_rightRows.map Grid.ofRows
private theorem box22008_9_gram48_right_eq : splitChild? row22008Orientation.signs box22008_9_gram48_run0 0 0 1 11 (81468816110439) true = box22008_9_gram48_right := by decide +kernel

private def box22008_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram48_left.bind (run row22008Orientation.signs 8 0xb6909460a0839083a1b880b380b1b051))).map Grid.toRows)
private def box22008_9_gram49_run0 : Option (Grid 12) := box22008_9_gram49_run0Rows.map Grid.ofRows
private theorem box22008_9_gram49_run0_eq : (box22008_9_gram48_left.bind (run row22008Orientation.signs 8 0xb6909460a0839083a1b880b380b1b051)) = box22008_9_gram49_run0 := by decide +kernel

private theorem box22008_9_gram49_run : box22008_9_gram48_left.bind (run row22008Orientation.signs 8 0xb6909460a0839083a1b880b380b1b051) = box22008_9_gram49_run0 :=
  box22008_9_gram49_run0_eq

private def box22008_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram49_run0 0 0 3 11 (-122268473915368) false).map Grid.toRows)
private def box22008_9_gram49_left : Option (Grid 12) := box22008_9_gram49_leftRows.map Grid.ofRows
private theorem box22008_9_gram49_left_eq : splitChild? row22008Orientation.signs box22008_9_gram49_run0 0 0 3 11 (-122268473915368) false = box22008_9_gram49_left := by decide +kernel

private def box22008_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_9_gram49_run0 0 0 3 11 (-122268473915368) true).map Grid.toRows)
private def box22008_9_gram49_right : Option (Grid 12) := box22008_9_gram49_rightRows.map Grid.ofRows
private theorem box22008_9_gram49_right_eq : splitChild? row22008Orientation.signs box22008_9_gram49_run0 0 0 3 11 (-122268473915368) true = box22008_9_gram49_right := by decide +kernel

private def box22008_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram49_left.bind (run row22008Orientation.signs 28 0x762161902130321071a9219691a461a4a194a16492a391839083a273a253a5b161b094a0a790a69080a970a9a9b8a094a9b398b3a0b3b083))).map Grid.toRows)
private def box22008_9_gram50_run0 : Option (Grid 12) := box22008_9_gram50_run0Rows.map Grid.ofRows
private theorem box22008_9_gram50_run0_eq : (box22008_9_gram49_left.bind (run row22008Orientation.signs 28 0x762161902130321071a9219691a461a4a194a16492a391839083a273a253a5b161b094a0a790a69080a970a9a9b8a094a9b398b3a0b3b083)) = box22008_9_gram50_run0 := by decide +kernel

private theorem box22008_9_gram50_run : box22008_9_gram49_left.bind (run row22008Orientation.signs 28 0x762161902130321071a9219691a461a4a194a16492a391839083a273a253a5b161b094a0a790a69080a970a9a9b8a094a9b398b3a0b3b083) = box22008_9_gram50_run0 :=
  box22008_9_gram50_run0_eq

def box22008_9_gram50 : Tree 12 := .close 28 0x762161902130321071a9219691a461a4a194a16492a391839083a273a253a5b161b094a0a790a69080a970a9a9b8a094a9b398b3a0b3b083
private theorem box22008_9_gram50_checked : box22008_9_gram50.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box22008_9_gram50_run (by decide +kernel)

private def box22008_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram49_right.bind (run row22008Orientation.signs 14 0x71622130321071b6217661a461b0a690a9b8a094a9b398b3a0b3b083))).map Grid.toRows)
private def box22008_9_gram51_run0 : Option (Grid 12) := box22008_9_gram51_run0Rows.map Grid.ofRows
private theorem box22008_9_gram51_run0_eq : (box22008_9_gram49_right.bind (run row22008Orientation.signs 14 0x71622130321071b6217661a461b0a690a9b8a094a9b398b3a0b3b083)) = box22008_9_gram51_run0 := by decide +kernel

private theorem box22008_9_gram51_run : box22008_9_gram49_right.bind (run row22008Orientation.signs 14 0x71622130321071b6217661a461b0a690a9b8a094a9b398b3a0b3b083) = box22008_9_gram51_run0 :=
  box22008_9_gram51_run0_eq

def box22008_9_gram51 : Tree 12 := .close 14 0x71622130321071b6217661a461b0a690a9b8a094a9b398b3a0b3b083
private theorem box22008_9_gram51_checked : box22008_9_gram51.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram51_run (by decide +kernel)

def box22008_9_gram49 : Tree 12 := .split 8 0xb6909460a0839083a1b880b380b1b051 3 11 (-122268473915368) box22008_9_gram50 box22008_9_gram51
private theorem box22008_9_gram49_checked : box22008_9_gram49.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram49_run box22008_9_gram49_left_eq box22008_9_gram49_right_eq box22008_9_gram50_checked box22008_9_gram51_checked

private def box22008_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram48_right.bind (run row22008Orientation.signs 32 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210217661a4a164a690a094a0b361b7a064a693a2736372b690a690946063b9a09770b3a0839083a7b873b8a0b380b38091b781b690a1b871b871b5a7b391b3b051))).map Grid.toRows)
private def box22008_9_gram52_run0 : Option (Grid 12) := box22008_9_gram52_run0Rows.map Grid.ofRows
private theorem box22008_9_gram52_run0_eq : (box22008_9_gram48_right.bind (run row22008Orientation.signs 32 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210217661a4a164a690a094a0b361b7a064a693a2736372b690a690946063b9a09770b3a0839083a7b873b8a0b380b38091b781b690a1b871b871b5a7b391b3b051)) = box22008_9_gram52_run0 := by decide +kernel

private def box22008_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram52_run0.bind (run row22008Orientation.signs 20 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210))).map Grid.toRows)
private def box22008_9_gram52_run32 : Option (Grid 12) := box22008_9_gram52_run32Rows.map Grid.ofRows
private theorem box22008_9_gram52_run32_eq : (box22008_9_gram52_run0.bind (run row22008Orientation.signs 20 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210)) = box22008_9_gram52_run32 := by decide +kernel

private theorem box22008_9_gram52_run : box22008_9_gram48_right.bind (run row22008Orientation.signs 52 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210217661a4a164a690a094a0b361b7a064a693a2736372b690a690946063b9a09770b3a0839083a7b873b8a0b380b38091b781b690a1b871b871b5a7b391b3b051) = box22008_9_gram52_run32 :=
  run_from_eq row22008Orientation.signs 32 20 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210217661a4a164a690a094a0b361b7a064a693a2736372b690a690946063b9a09770b3a0839083a7b873b8a0b380b38091b781b690a1b871b871b5a7b391b3b051 box22008_9_gram52_run0_eq (box22008_9_gram52_run32_eq)

def box22008_9_gram52 : Tree 12 := .close 52 0xa3424231432121303210219661a492a343a2a13221303210219692a3a273a253a5b1916021303210217661a4a164a690a094a0b361b7a064a693a2736372b690a690946063b9a09770b3a0839083a7b873b8a0b380b38091b781b690a1b871b871b5a7b391b3b051
private theorem box22008_9_gram52_checked : box22008_9_gram52.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram52_run (by decide +kernel)

def box22008_9_gram48 : Tree 12 := .split 7 0x9183b0838091a9b8a3b898b391b3 1 11 (81468816110439) box22008_9_gram49 box22008_9_gram52
private theorem box22008_9_gram48_checked : box22008_9_gram48.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram48_run box22008_9_gram48_left_eq box22008_9_gram48_right_eq box22008_9_gram49_checked box22008_9_gram52_checked

private def box22008_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram47_right.bind (run row22008Orientation.signs 25 0xa342423143212130321021a4a273a25343a22130321021a4a273a753a25373b9a1b5a5b3a273b753537175b3a3b873b8a7b3))).map Grid.toRows)
private def box22008_9_gram53_run0 : Option (Grid 12) := box22008_9_gram53_run0Rows.map Grid.ofRows
private theorem box22008_9_gram53_run0_eq : (box22008_9_gram47_right.bind (run row22008Orientation.signs 25 0xa342423143212130321021a4a273a25343a22130321021a4a273a753a25373b9a1b5a5b3a273b753537175b3a3b873b8a7b3)) = box22008_9_gram53_run0 := by decide +kernel

private theorem box22008_9_gram53_run : box22008_9_gram47_right.bind (run row22008Orientation.signs 25 0xa342423143212130321021a4a273a25343a22130321021a4a273a753a25373b9a1b5a5b3a273b753537175b3a3b873b8a7b3) = box22008_9_gram53_run0 :=
  box22008_9_gram53_run0_eq

def box22008_9_gram53 : Tree 12 := .close 25 0xa342423143212130321021a4a273a25343a22130321021a4a273a753a25373b9a1b5a5b3a273b753537175b3a3b873b8a7b3
private theorem box22008_9_gram53_checked : box22008_9_gram53.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram53_run (by decide +kernel)

def box22008_9_gram47 : Tree 12 := .split 1 0xa1b8 3 11 (-113256799719219) box22008_9_gram48 box22008_9_gram53
private theorem box22008_9_gram47_checked : box22008_9_gram47.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram47_run box22008_9_gram47_left_eq box22008_9_gram47_right_eq box22008_9_gram48_checked box22008_9_gram53_checked

private def box22008_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram46_right.bind (run row22008Orientation.signs 31 0xb732b371b271b25173212130321021b521a4a273a253a5b15371b27173513210a1b8a1b781b721b5b175a2732153a7b175b1b7815371b271a1b871b871b5))).map Grid.toRows)
private def box22008_9_gram54_run0 : Option (Grid 12) := box22008_9_gram54_run0Rows.map Grid.ofRows
private theorem box22008_9_gram54_run0_eq : (box22008_9_gram46_right.bind (run row22008Orientation.signs 31 0xb732b371b271b25173212130321021b521a4a273a253a5b15371b27173513210a1b8a1b781b721b5b175a2732153a7b175b1b7815371b271a1b871b871b5)) = box22008_9_gram54_run0 := by decide +kernel

private theorem box22008_9_gram54_run : box22008_9_gram46_right.bind (run row22008Orientation.signs 31 0xb732b371b271b25173212130321021b521a4a273a253a5b15371b27173513210a1b8a1b781b721b5b175a2732153a7b175b1b7815371b271a1b871b871b5) = box22008_9_gram54_run0 :=
  box22008_9_gram54_run0_eq

def box22008_9_gram54 : Tree 12 := .close 31 0xb732b371b271b25173212130321021b521a4a273a253a5b15371b27173513210a1b8a1b781b721b5b175a2732153a7b175b1b7815371b271a1b871b871b5
private theorem box22008_9_gram54_checked : box22008_9_gram54.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram54_run (by decide +kernel)

def box22008_9_gram46 : Tree 12 := .split 1 0xa3b8 1 11 (92663385251507) box22008_9_gram47 box22008_9_gram54
private theorem box22008_9_gram46_checked : box22008_9_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram46_run box22008_9_gram46_left_eq box22008_9_gram46_right_eq box22008_9_gram47_checked box22008_9_gram54_checked

private def box22008_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_9_gram45_right.bind (run row22008Orientation.signs 4 0x73b5b37575b3b753))).map Grid.toRows)
private def box22008_9_gram55_run0 : Option (Grid 12) := box22008_9_gram55_run0Rows.map Grid.ofRows
private theorem box22008_9_gram55_run0_eq : (box22008_9_gram45_right.bind (run row22008Orientation.signs 4 0x73b5b37575b3b753)) = box22008_9_gram55_run0 := by decide +kernel

private theorem box22008_9_gram55_run : box22008_9_gram45_right.bind (run row22008Orientation.signs 4 0x73b5b37575b3b753) = box22008_9_gram55_run0 :=
  box22008_9_gram55_run0_eq

def box22008_9_gram55 : Tree 12 := .close 4 0x73b5b37575b3b753
private theorem box22008_9_gram55_checked : box22008_9_gram55.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box22008_9_gram55_run (by decide +kernel)

def box22008_9_gram45 : Tree 12 := .split 2 0x71b871b5 3 11 (-95233451326920) box22008_9_gram46 box22008_9_gram55
private theorem box22008_9_gram45_checked : box22008_9_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram45_run box22008_9_gram45_left_eq box22008_9_gram45_right_eq box22008_9_gram46_checked box22008_9_gram55_checked

def box22008_9_gram31 : Tree 12 := .split 2 0x712073b8 1 11 (70274246969371) box22008_9_gram32 box22008_9_gram45
theorem box22008_9_gram31_checked : box22008_9_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_9_gram31_run box22008_9_gram31_left_eq box22008_9_gram31_right_eq box22008_9_gram32_checked box22008_9_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
