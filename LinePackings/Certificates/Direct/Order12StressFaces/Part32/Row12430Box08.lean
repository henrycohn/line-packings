module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12430 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12430_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12430Pattern row12430Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12430_8_start : Option (Grid 12) := box12430_8_startRows.map Grid.ofRows
private theorem box12430_8_start_eq : (some (angleStart row12430Pattern row12430Cuts (206743370393976, 207112806300908))) = box12430_8_start := by decide +kernel

private def box12430_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_start.bind (run row12430Orientation.signs 2 0x327074ba))).map Grid.toRows)
private def box12430_8_gram0_run0 : Option (Grid 12) := box12430_8_gram0_run0Rows.map Grid.ofRows
private theorem box12430_8_gram0_run0_eq : (box12430_8_start.bind (run row12430Orientation.signs 2 0x327074ba)) = box12430_8_gram0_run0 := by decide +kernel

private theorem box12430_8_gram0_run : box12430_8_start.bind (run row12430Orientation.signs 2 0x327074ba) = box12430_8_gram0_run0 :=
  box12430_8_gram0_run0_eq

private def box12430_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram0_run0 0 0 3 4 (104340977294766) false).map Grid.toRows)
private def box12430_8_gram0_left : Option (Grid 12) := box12430_8_gram0_leftRows.map Grid.ofRows
private theorem box12430_8_gram0_left_eq : splitChild? row12430Orientation.signs box12430_8_gram0_run0 0 0 3 4 (104340977294766) false = box12430_8_gram0_left := by decide +kernel

private def box12430_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram0_run0 0 0 3 4 (104340977294766) true).map Grid.toRows)
private def box12430_8_gram0_right : Option (Grid 12) := box12430_8_gram0_rightRows.map Grid.ofRows
private theorem box12430_8_gram0_right_eq : splitChild? row12430Orientation.signs box12430_8_gram0_run0 0 0 3 4 (104340977294766) true = box12430_8_gram0_right := by decide +kernel

private theorem box12430_8_gram1_run : box12430_8_gram0_left.bind (run row12430Orientation.signs 0 0x0) = box12430_8_gram0_left :=
  run_from_zero row12430Orientation.signs 0 box12430_8_gram0_left

private def box12430_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram0_left 0 0 4 7 (-129366020148848) false).map Grid.toRows)
private def box12430_8_gram1_left : Option (Grid 12) := box12430_8_gram1_leftRows.map Grid.ofRows
private theorem box12430_8_gram1_left_eq : splitChild? row12430Orientation.signs box12430_8_gram0_left 0 0 4 7 (-129366020148848) false = box12430_8_gram1_left := by decide +kernel

private def box12430_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram0_left 0 0 4 7 (-129366020148848) true).map Grid.toRows)
private def box12430_8_gram1_right : Option (Grid 12) := box12430_8_gram1_rightRows.map Grid.ofRows
private theorem box12430_8_gram1_right_eq : splitChild? row12430Orientation.signs box12430_8_gram0_left 0 0 4 7 (-129366020148848) true = box12430_8_gram1_right := by decide +kernel

private theorem box12430_8_gram2_run : box12430_8_gram1_left.bind (run row12430Orientation.signs 0 0x0) = box12430_8_gram1_left :=
  run_from_zero row12430Orientation.signs 0 box12430_8_gram1_left

private def box12430_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram1_left 0 0 3 4 (63286005846429) false).map Grid.toRows)
private def box12430_8_gram2_left : Option (Grid 12) := box12430_8_gram2_leftRows.map Grid.ofRows
private theorem box12430_8_gram2_left_eq : splitChild? row12430Orientation.signs box12430_8_gram1_left 0 0 3 4 (63286005846429) false = box12430_8_gram2_left := by decide +kernel

private def box12430_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram1_left 0 0 3 4 (63286005846429) true).map Grid.toRows)
private def box12430_8_gram2_right : Option (Grid 12) := box12430_8_gram2_rightRows.map Grid.ofRows
private theorem box12430_8_gram2_right_eq : splitChild? row12430Orientation.signs box12430_8_gram1_left 0 0 3 4 (63286005846429) true = box12430_8_gram2_right := by decide +kernel

private theorem box12430_8_gram3_run : box12430_8_gram2_left.bind (run row12430Orientation.signs 0 0x0) = box12430_8_gram2_left :=
  run_from_zero row12430Orientation.signs 0 box12430_8_gram2_left

private def box12430_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram2_left 0 0 4 7 (-168239413224878) false).map Grid.toRows)
private def box12430_8_gram3_left : Option (Grid 12) := box12430_8_gram3_leftRows.map Grid.ofRows
private theorem box12430_8_gram3_left_eq : splitChild? row12430Orientation.signs box12430_8_gram2_left 0 0 4 7 (-168239413224878) false = box12430_8_gram3_left := by decide +kernel

private def box12430_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram2_left 0 0 4 7 (-168239413224878) true).map Grid.toRows)
private def box12430_8_gram3_right : Option (Grid 12) := box12430_8_gram3_rightRows.map Grid.ofRows
private theorem box12430_8_gram3_right_eq : splitChild? row12430Orientation.signs box12430_8_gram2_left 0 0 4 7 (-168239413224878) true = box12430_8_gram3_right := by decide +kernel

private def box12430_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram3_left.bind (run row12430Orientation.signs 25 0xa743a39797a4a394974393b843a7b975b9a4a394b374a953974393b84375b9a4a354a95153b791a5b47551a4a574b3745174))).map Grid.toRows)
private def box12430_8_gram4_run0 : Option (Grid 12) := box12430_8_gram4_run0Rows.map Grid.ofRows
private theorem box12430_8_gram4_run0_eq : (box12430_8_gram3_left.bind (run row12430Orientation.signs 25 0xa743a39797a4a394974393b843a7b975b9a4a394b374a953974393b84375b9a4a354a95153b791a5b47551a4a574b3745174)) = box12430_8_gram4_run0 := by decide +kernel

private theorem box12430_8_gram4_run : box12430_8_gram3_left.bind (run row12430Orientation.signs 25 0xa743a39797a4a394974393b843a7b975b9a4a394b374a953974393b84375b9a4a354a95153b791a5b47551a4a574b3745174) = box12430_8_gram4_run0 :=
  box12430_8_gram4_run0_eq

def box12430_8_gram4 : Tree 12 := .close 25 0xa743a39797a4a394974393b843a7b975b9a4a394b374a953974393b84375b9a4a354a95153b791a5b47551a4a574b3745174
private theorem box12430_8_gram4_checked : box12430_8_gram4.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box12430_8_gram4_run (by decide +kernel)

private def box12430_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram3_right.bind (run row12430Orientation.signs 4 0xa965a5b4b475a574))).map Grid.toRows)
private def box12430_8_gram5_run0 : Option (Grid 12) := box12430_8_gram5_run0Rows.map Grid.ofRows
private theorem box12430_8_gram5_run0_eq : (box12430_8_gram3_right.bind (run row12430Orientation.signs 4 0xa965a5b4b475a574)) = box12430_8_gram5_run0 := by decide +kernel

private theorem box12430_8_gram5_run : box12430_8_gram3_right.bind (run row12430Orientation.signs 4 0xa965a5b4b475a574) = box12430_8_gram5_run0 :=
  box12430_8_gram5_run0_eq

private def box12430_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram5_run0 0 0 3 4 (42758520122260) false).map Grid.toRows)
private def box12430_8_gram5_left : Option (Grid 12) := box12430_8_gram5_leftRows.map Grid.ofRows
private theorem box12430_8_gram5_left_eq : splitChild? row12430Orientation.signs box12430_8_gram5_run0 0 0 3 4 (42758520122260) false = box12430_8_gram5_left := by decide +kernel

private def box12430_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram5_run0 0 0 3 4 (42758520122260) true).map Grid.toRows)
private def box12430_8_gram5_right : Option (Grid 12) := box12430_8_gram5_rightRows.map Grid.ofRows
private theorem box12430_8_gram5_right_eq : splitChild? row12430Orientation.signs box12430_8_gram5_run0 0 0 3 4 (42758520122260) true = box12430_8_gram5_right := by decide +kernel

private def box12430_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram5_left.bind (run row12430Orientation.signs 1 0xa354))).map Grid.toRows)
private def box12430_8_gram6_run0 : Option (Grid 12) := box12430_8_gram6_run0Rows.map Grid.ofRows
private theorem box12430_8_gram6_run0_eq : (box12430_8_gram5_left.bind (run row12430Orientation.signs 1 0xa354)) = box12430_8_gram6_run0 := by decide +kernel

private theorem box12430_8_gram6_run : box12430_8_gram5_left.bind (run row12430Orientation.signs 1 0xa354) = box12430_8_gram6_run0 :=
  box12430_8_gram6_run0_eq

private def box12430_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram6_run0 0 0 4 7 (-148802716686863) false).map Grid.toRows)
private def box12430_8_gram6_left : Option (Grid 12) := box12430_8_gram6_leftRows.map Grid.ofRows
private theorem box12430_8_gram6_left_eq : splitChild? row12430Orientation.signs box12430_8_gram6_run0 0 0 4 7 (-148802716686863) false = box12430_8_gram6_left := by decide +kernel

private def box12430_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram6_run0 0 0 4 7 (-148802716686863) true).map Grid.toRows)
private def box12430_8_gram6_right : Option (Grid 12) := box12430_8_gram6_rightRows.map Grid.ofRows
private theorem box12430_8_gram6_right_eq : splitChild? row12430Orientation.signs box12430_8_gram6_run0 0 0 4 7 (-148802716686863) true = box12430_8_gram6_right := by decide +kernel

private def box12430_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram6_left.bind (run row12430Orientation.signs 13 0x95b8b97595b8b9a497a4a953974393b8ba75b475b9a4a574b374))).map Grid.toRows)
private def box12430_8_gram7_run0 : Option (Grid 12) := box12430_8_gram7_run0Rows.map Grid.ofRows
private theorem box12430_8_gram7_run0_eq : (box12430_8_gram6_left.bind (run row12430Orientation.signs 13 0x95b8b97595b8b9a497a4a953974393b8ba75b475b9a4a574b374)) = box12430_8_gram7_run0 := by decide +kernel

private theorem box12430_8_gram7_run : box12430_8_gram6_left.bind (run row12430Orientation.signs 13 0x95b8b97595b8b9a497a4a953974393b8ba75b475b9a4a574b374) = box12430_8_gram7_run0 :=
  box12430_8_gram7_run0_eq

def box12430_8_gram7 : Tree 12 := .close 13 0x95b8b97595b8b9a497a4a953974393b8ba75b475b9a4a574b374
private theorem box12430_8_gram7_checked : box12430_8_gram7.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12430_8_gram7_run (by decide +kernel)

private def box12430_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram6_right.bind (run row12430Orientation.signs 14 0x95b8b975974395b8b9a497a4a95393b8b9a4ba74b374a354b475a574))).map Grid.toRows)
private def box12430_8_gram8_run0 : Option (Grid 12) := box12430_8_gram8_run0Rows.map Grid.ofRows
private theorem box12430_8_gram8_run0_eq : (box12430_8_gram6_right.bind (run row12430Orientation.signs 14 0x95b8b975974395b8b9a497a4a95393b8b9a4ba74b374a354b475a574)) = box12430_8_gram8_run0 := by decide +kernel

private theorem box12430_8_gram8_run : box12430_8_gram6_right.bind (run row12430Orientation.signs 14 0x95b8b975974395b8b9a497a4a95393b8b9a4ba74b374a354b475a574) = box12430_8_gram8_run0 :=
  box12430_8_gram8_run0_eq

def box12430_8_gram8 : Tree 12 := .close 14 0x95b8b975974395b8b9a497a4a95393b8b9a4ba74b374a354b475a574
private theorem box12430_8_gram8_checked : box12430_8_gram8.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram8_run (by decide +kernel)

def box12430_8_gram6 : Tree 12 := .split 1 0xa354 4 7 (-148802716686863) box12430_8_gram7 box12430_8_gram8
private theorem box12430_8_gram6_checked : box12430_8_gram6.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12430_8_gram6_run box12430_8_gram6_left_eq box12430_8_gram6_right_eq box12430_8_gram7_checked box12430_8_gram8_checked

private def box12430_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram5_right.bind (run row12430Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12430_8_gram9_run0 : Option (Grid 12) := box12430_8_gram9_run0Rows.map Grid.ofRows
private theorem box12430_8_gram9_run0_eq : (box12430_8_gram5_right.bind (run row12430Orientation.signs 3 0x432042534031)) = box12430_8_gram9_run0 := by decide +kernel

private theorem box12430_8_gram9_run : box12430_8_gram5_right.bind (run row12430Orientation.signs 3 0x432042534031) = box12430_8_gram9_run0 :=
  box12430_8_gram9_run0_eq

def box12430_8_gram9 : Tree 12 := .close 3 0x432042534031
private theorem box12430_8_gram9_checked : box12430_8_gram9.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram9_run (by decide +kernel)

def box12430_8_gram5 : Tree 12 := .split 4 0xa965a5b4b475a574 3 4 (42758520122260) box12430_8_gram6 box12430_8_gram9
private theorem box12430_8_gram5_checked : box12430_8_gram5.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12430_8_gram5_run box12430_8_gram5_left_eq box12430_8_gram5_right_eq box12430_8_gram6_checked box12430_8_gram9_checked

def box12430_8_gram3 : Tree 12 := .split 0 0x0 4 7 (-168239413224878) box12430_8_gram4 box12430_8_gram5
private theorem box12430_8_gram3_checked : box12430_8_gram3.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12430_8_gram3_run box12430_8_gram3_left_eq box12430_8_gram3_right_eq box12430_8_gram4_checked box12430_8_gram5_checked

private def box12430_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram2_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_8_gram10_run0 : Option (Grid 12) := box12430_8_gram10_run0Rows.map Grid.ofRows
private theorem box12430_8_gram10_run0_eq : (box12430_8_gram2_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_8_gram10_run0 := by decide +kernel

private theorem box12430_8_gram10_run : box12430_8_gram2_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_8_gram10_run0 :=
  box12430_8_gram10_run0_eq

def box12430_8_gram10 : Tree 12 := .close 2 0x43204031
private theorem box12430_8_gram10_checked : box12430_8_gram10.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram10_run (by decide +kernel)

def box12430_8_gram2 : Tree 12 := .split 0 0x0 3 4 (63286005846429) box12430_8_gram3 box12430_8_gram10
private theorem box12430_8_gram2_checked : box12430_8_gram2.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12430_8_gram2_run box12430_8_gram2_left_eq box12430_8_gram2_right_eq box12430_8_gram3_checked box12430_8_gram10_checked

private def box12430_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram1_right.bind (run row12430Orientation.signs 2 0x42a74275))).map Grid.toRows)
private def box12430_8_gram11_run0 : Option (Grid 12) := box12430_8_gram11_run0Rows.map Grid.ofRows
private theorem box12430_8_gram11_run0_eq : (box12430_8_gram1_right.bind (run row12430Orientation.signs 2 0x42a74275)) = box12430_8_gram11_run0 := by decide +kernel

private theorem box12430_8_gram11_run : box12430_8_gram1_right.bind (run row12430Orientation.signs 2 0x42a74275) = box12430_8_gram11_run0 :=
  box12430_8_gram11_run0_eq

private def box12430_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram11_run0 0 0 3 4 (63286005846429) false).map Grid.toRows)
private def box12430_8_gram11_left : Option (Grid 12) := box12430_8_gram11_leftRows.map Grid.ofRows
private theorem box12430_8_gram11_left_eq : splitChild? row12430Orientation.signs box12430_8_gram11_run0 0 0 3 4 (63286005846429) false = box12430_8_gram11_left := by decide +kernel

private def box12430_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram11_run0 0 0 3 4 (63286005846429) true).map Grid.toRows)
private def box12430_8_gram11_right : Option (Grid 12) := box12430_8_gram11_rightRows.map Grid.ofRows
private theorem box12430_8_gram11_right_eq : splitChild? row12430Orientation.signs box12430_8_gram11_run0 0 0 3 4 (63286005846429) true = box12430_8_gram11_right := by decide +kernel

private theorem box12430_8_gram12_run : box12430_8_gram11_left.bind (run row12430Orientation.signs 0 0x0) = box12430_8_gram11_left :=
  run_from_zero row12430Orientation.signs 0 box12430_8_gram11_left

private def box12430_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram11_left 0 0 4 7 (-90492627072818) false).map Grid.toRows)
private def box12430_8_gram12_left : Option (Grid 12) := box12430_8_gram12_leftRows.map Grid.ofRows
private theorem box12430_8_gram12_left_eq : splitChild? row12430Orientation.signs box12430_8_gram11_left 0 0 4 7 (-90492627072818) false = box12430_8_gram12_left := by decide +kernel

private def box12430_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram11_left 0 0 4 7 (-90492627072818) true).map Grid.toRows)
private def box12430_8_gram12_right : Option (Grid 12) := box12430_8_gram12_rightRows.map Grid.ofRows
private theorem box12430_8_gram12_right_eq : splitChild? row12430Orientation.signs box12430_8_gram11_left 0 0 4 7 (-90492627072818) true = box12430_8_gram12_right := by decide +kernel

private theorem box12430_8_gram13_run : box12430_8_gram12_left.bind (run row12430Orientation.signs 0 0x0) = box12430_8_gram12_left :=
  run_from_zero row12430Orientation.signs 0 box12430_8_gram12_left

private def box12430_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram12_left 0 0 3 4 (42758520122260) false).map Grid.toRows)
private def box12430_8_gram13_left : Option (Grid 12) := box12430_8_gram13_leftRows.map Grid.ofRows
private theorem box12430_8_gram13_left_eq : splitChild? row12430Orientation.signs box12430_8_gram12_left 0 0 3 4 (42758520122260) false = box12430_8_gram13_left := by decide +kernel

private def box12430_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_8_gram12_left 0 0 3 4 (42758520122260) true).map Grid.toRows)
private def box12430_8_gram13_right : Option (Grid 12) := box12430_8_gram13_rightRows.map Grid.ofRows
private theorem box12430_8_gram13_right_eq : splitChild? row12430Orientation.signs box12430_8_gram12_left 0 0 3 4 (42758520122260) true = box12430_8_gram13_right := by decide +kernel

private def box12430_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram13_left.bind (run row12430Orientation.signs 7 0x4320327442533241213032744031))).map Grid.toRows)
private def box12430_8_gram14_run0 : Option (Grid 12) := box12430_8_gram14_run0Rows.map Grid.ofRows
private theorem box12430_8_gram14_run0_eq : (box12430_8_gram13_left.bind (run row12430Orientation.signs 7 0x4320327442533241213032744031)) = box12430_8_gram14_run0 := by decide +kernel

private theorem box12430_8_gram14_run : box12430_8_gram13_left.bind (run row12430Orientation.signs 7 0x4320327442533241213032744031) = box12430_8_gram14_run0 :=
  box12430_8_gram14_run0_eq

def box12430_8_gram14 : Tree 12 := .close 7 0x4320327442533241213032744031
private theorem box12430_8_gram14_checked : box12430_8_gram14.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12430_8_gram14_run (by decide +kernel)

private def box12430_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram13_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_8_gram15_run0 : Option (Grid 12) := box12430_8_gram15_run0Rows.map Grid.ofRows
private theorem box12430_8_gram15_run0_eq : (box12430_8_gram13_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_8_gram15_run0 := by decide +kernel

private theorem box12430_8_gram15_run : box12430_8_gram13_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_8_gram15_run0 :=
  box12430_8_gram15_run0_eq

def box12430_8_gram15 : Tree 12 := .close 2 0x43204031
private theorem box12430_8_gram15_checked : box12430_8_gram15.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram15_run (by decide +kernel)

def box12430_8_gram13 : Tree 12 := .split 0 0x0 3 4 (42758520122260) box12430_8_gram14 box12430_8_gram15
private theorem box12430_8_gram13_checked : box12430_8_gram13.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box12430_8_gram13_run box12430_8_gram13_left_eq box12430_8_gram13_right_eq box12430_8_gram14_checked box12430_8_gram15_checked

private def box12430_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram12_right.bind (run row12430Orientation.signs 7 0x312021a732b5b2a5a275a574b374))).map Grid.toRows)
private def box12430_8_gram16_run0 : Option (Grid 12) := box12430_8_gram16_run0Rows.map Grid.ofRows
private theorem box12430_8_gram16_run0_eq : (box12430_8_gram12_right.bind (run row12430Orientation.signs 7 0x312021a732b5b2a5a275a574b374)) = box12430_8_gram16_run0 := by decide +kernel

private theorem box12430_8_gram16_run : box12430_8_gram12_right.bind (run row12430Orientation.signs 7 0x312021a732b5b2a5a275a574b374) = box12430_8_gram16_run0 :=
  box12430_8_gram16_run0_eq

def box12430_8_gram16 : Tree 12 := .close 7 0x312021a732b5b2a5a275a574b374
private theorem box12430_8_gram16_checked : box12430_8_gram16.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram16_run (by decide +kernel)

def box12430_8_gram12 : Tree 12 := .split 0 0x0 4 7 (-90492627072818) box12430_8_gram13 box12430_8_gram16
private theorem box12430_8_gram12_checked : box12430_8_gram12.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box12430_8_gram12_run box12430_8_gram12_left_eq box12430_8_gram12_right_eq box12430_8_gram13_checked box12430_8_gram16_checked

private def box12430_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram11_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_8_gram17_run0 : Option (Grid 12) := box12430_8_gram17_run0Rows.map Grid.ofRows
private theorem box12430_8_gram17_run0_eq : (box12430_8_gram11_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_8_gram17_run0 := by decide +kernel

private theorem box12430_8_gram17_run : box12430_8_gram11_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_8_gram17_run0 :=
  box12430_8_gram17_run0_eq

def box12430_8_gram17 : Tree 12 := .close 2 0x43204031
private theorem box12430_8_gram17_checked : box12430_8_gram17.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram17_run (by decide +kernel)

def box12430_8_gram11 : Tree 12 := .split 2 0x42a74275 3 4 (63286005846429) box12430_8_gram12 box12430_8_gram17
private theorem box12430_8_gram11_checked : box12430_8_gram11.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12430_8_gram11_run box12430_8_gram11_left_eq box12430_8_gram11_right_eq box12430_8_gram12_checked box12430_8_gram17_checked

def box12430_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-129366020148848) box12430_8_gram2 box12430_8_gram11
private theorem box12430_8_gram1_checked : box12430_8_gram1.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12430_8_gram1_run box12430_8_gram1_left_eq box12430_8_gram1_right_eq box12430_8_gram2_checked box12430_8_gram11_checked

private def box12430_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_8_gram0_right.bind (run row12430Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12430_8_gram18_run0 : Option (Grid 12) := box12430_8_gram18_run0Rows.map Grid.ofRows
private theorem box12430_8_gram18_run0_eq : (box12430_8_gram0_right.bind (run row12430Orientation.signs 1 0x3041)) = box12430_8_gram18_run0 := by decide +kernel

private theorem box12430_8_gram18_run : box12430_8_gram0_right.bind (run row12430Orientation.signs 1 0x3041) = box12430_8_gram18_run0 :=
  box12430_8_gram18_run0_eq

def box12430_8_gram18 : Tree 12 := .close 1 0x3041
private theorem box12430_8_gram18_checked : box12430_8_gram18.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12430_8_gram18_run (by decide +kernel)

def box12430_8_gram0 : Tree 12 := .split 2 0x327074ba 3 4 (104340977294766) box12430_8_gram1 box12430_8_gram18
private theorem box12430_8_gram0_checked : box12430_8_gram0.checkToFrom row12430Orientation.signs (fun _ => false) box12430_8_start = true :=
  Tree.checkToFrom_split_eq box12430_8_gram0_run box12430_8_gram0_left_eq box12430_8_gram0_right_eq box12430_8_gram1_checked box12430_8_gram18_checked

def box12430_8 : CoherenceTree 12 := .box box12430_8_gram0

theorem box12430_8_checked : box12430_8.withAngles row12430Pattern row12430Orientation.signs row12430Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12430Pattern) (s := row12430Orientation.signs) (cuts := row12430Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12430_8_gram0)
    box12430_8_start_eq box12430_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
