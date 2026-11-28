module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12430 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12430_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12430Pattern row12430Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12430_15_start : Option (Grid 12) := box12430_15_startRows.map Grid.ofRows
private theorem box12430_15_start_eq : (some (angleStart row12430Pattern row12430Cuts (209329421742506, 209698857649439))) = box12430_15_start := by decide +kernel

private def box12430_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_start.bind (run row12430Orientation.signs 2 0x21303270))).map Grid.toRows)
private def box12430_15_gram0_run0 : Option (Grid 12) := box12430_15_gram0_run0Rows.map Grid.ofRows
private theorem box12430_15_gram0_run0_eq : (box12430_15_start.bind (run row12430Orientation.signs 2 0x21303270)) = box12430_15_gram0_run0 := by decide +kernel

private theorem box12430_15_gram0_run : box12430_15_start.bind (run row12430Orientation.signs 2 0x21303270) = box12430_15_gram0_run0 :=
  box12430_15_gram0_run0_eq

private def box12430_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram0_run0 0 0 4 7 (-133844419259797) false).map Grid.toRows)
private def box12430_15_gram0_left : Option (Grid 12) := box12430_15_gram0_leftRows.map Grid.ofRows
private theorem box12430_15_gram0_left_eq : splitChild? row12430Orientation.signs box12430_15_gram0_run0 0 0 4 7 (-133844419259797) false = box12430_15_gram0_left := by decide +kernel

private def box12430_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram0_run0 0 0 4 7 (-133844419259797) true).map Grid.toRows)
private def box12430_15_gram0_right : Option (Grid 12) := box12430_15_gram0_rightRows.map Grid.ofRows
private theorem box12430_15_gram0_right_eq : splitChild? row12430Orientation.signs box12430_15_gram0_run0 0 0 4 7 (-133844419259797) true = box12430_15_gram0_right := by decide +kernel

private theorem box12430_15_gram1_run : box12430_15_gram0_left.bind (run row12430Orientation.signs 0 0x0) = box12430_15_gram0_left :=
  run_from_zero row12430Orientation.signs 0 box12430_15_gram0_left

private def box12430_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram0_left 0 0 3 4 (69728330280886) false).map Grid.toRows)
private def box12430_15_gram1_left : Option (Grid 12) := box12430_15_gram1_leftRows.map Grid.ofRows
private theorem box12430_15_gram1_left_eq : splitChild? row12430Orientation.signs box12430_15_gram0_left 0 0 3 4 (69728330280886) false = box12430_15_gram1_left := by decide +kernel

private def box12430_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram0_left 0 0 3 4 (69728330280886) true).map Grid.toRows)
private def box12430_15_gram1_right : Option (Grid 12) := box12430_15_gram1_rightRows.map Grid.ofRows
private theorem box12430_15_gram1_right_eq : splitChild? row12430Orientation.signs box12430_15_gram0_left 0 0 3 4 (69728330280886) true = box12430_15_gram1_right := by decide +kernel

private theorem box12430_15_gram2_run : box12430_15_gram1_left.bind (run row12430Orientation.signs 0 0x0) = box12430_15_gram1_left :=
  run_from_zero row12430Orientation.signs 0 box12430_15_gram1_left

private def box12430_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram1_left 0 0 4 7 (-171771638454618) false).map Grid.toRows)
private def box12430_15_gram2_left : Option (Grid 12) := box12430_15_gram2_leftRows.map Grid.ofRows
private theorem box12430_15_gram2_left_eq : splitChild? row12430Orientation.signs box12430_15_gram1_left 0 0 4 7 (-171771638454618) false = box12430_15_gram2_left := by decide +kernel

private def box12430_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram1_left 0 0 4 7 (-171771638454618) true).map Grid.toRows)
private def box12430_15_gram2_right : Option (Grid 12) := box12430_15_gram2_rightRows.map Grid.ofRows
private theorem box12430_15_gram2_right_eq : splitChild? row12430Orientation.signs box12430_15_gram1_left 0 0 4 7 (-171771638454618) true = box12430_15_gram2_right := by decide +kernel

private def box12430_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram2_left.bind (run row12430Orientation.signs 1 0x7041))).map Grid.toRows)
private def box12430_15_gram3_run0 : Option (Grid 12) := box12430_15_gram3_run0Rows.map Grid.ofRows
private theorem box12430_15_gram3_run0_eq : (box12430_15_gram2_left.bind (run row12430Orientation.signs 1 0x7041)) = box12430_15_gram3_run0 := by decide +kernel

private theorem box12430_15_gram3_run : box12430_15_gram2_left.bind (run row12430Orientation.signs 1 0x7041) = box12430_15_gram3_run0 :=
  box12430_15_gram3_run0_eq

def box12430_15_gram3 : Tree 12 := .close 1 0x7041
private theorem box12430_15_gram3_checked : box12430_15_gram3.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box12430_15_gram3_run (by decide +kernel)

private def box12430_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram2_right.bind (run row12430Orientation.signs 3 0xb475a965a574))).map Grid.toRows)
private def box12430_15_gram4_run0 : Option (Grid 12) := box12430_15_gram4_run0Rows.map Grid.ofRows
private theorem box12430_15_gram4_run0_eq : (box12430_15_gram2_right.bind (run row12430Orientation.signs 3 0xb475a965a574)) = box12430_15_gram4_run0 := by decide +kernel

private theorem box12430_15_gram4_run : box12430_15_gram2_right.bind (run row12430Orientation.signs 3 0xb475a965a574) = box12430_15_gram4_run0 :=
  box12430_15_gram4_run0_eq

private def box12430_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram4_run0 0 0 3 4 (49802351117244) false).map Grid.toRows)
private def box12430_15_gram4_left : Option (Grid 12) := box12430_15_gram4_leftRows.map Grid.ofRows
private theorem box12430_15_gram4_left_eq : splitChild? row12430Orientation.signs box12430_15_gram4_run0 0 0 3 4 (49802351117244) false = box12430_15_gram4_left := by decide +kernel

private def box12430_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram4_run0 0 0 3 4 (49802351117244) true).map Grid.toRows)
private def box12430_15_gram4_right : Option (Grid 12) := box12430_15_gram4_rightRows.map Grid.ofRows
private theorem box12430_15_gram4_right_eq : splitChild? row12430Orientation.signs box12430_15_gram4_run0 0 0 3 4 (49802351117244) true = box12430_15_gram4_right := by decide +kernel

private theorem box12430_15_gram5_run : box12430_15_gram4_left.bind (run row12430Orientation.signs 0 0x0) = box12430_15_gram4_left :=
  run_from_zero row12430Orientation.signs 0 box12430_15_gram4_left

private def box12430_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram4_left 0 0 4 7 (-152808028857208) false).map Grid.toRows)
private def box12430_15_gram5_left : Option (Grid 12) := box12430_15_gram5_leftRows.map Grid.ofRows
private theorem box12430_15_gram5_left_eq : splitChild? row12430Orientation.signs box12430_15_gram4_left 0 0 4 7 (-152808028857208) false = box12430_15_gram5_left := by decide +kernel

private def box12430_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram4_left 0 0 4 7 (-152808028857208) true).map Grid.toRows)
private def box12430_15_gram5_right : Option (Grid 12) := box12430_15_gram5_rightRows.map Grid.ofRows
private theorem box12430_15_gram5_right_eq : splitChild? row12430Orientation.signs box12430_15_gram4_left 0 0 4 7 (-152808028857208) true = box12430_15_gram5_right := by decide +kernel

private def box12430_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram5_left.bind (run row12430Orientation.signs 23 0x97a47493974393b8b39843a7b9a4a394937493b8ba75a5b4b9a497a4b374a95393b8b475b9a4ba74a574b374a374))).map Grid.toRows)
private def box12430_15_gram6_run0 : Option (Grid 12) := box12430_15_gram6_run0Rows.map Grid.ofRows
private theorem box12430_15_gram6_run0_eq : (box12430_15_gram5_left.bind (run row12430Orientation.signs 23 0x97a47493974393b8b39843a7b9a4a394937493b8ba75a5b4b9a497a4b374a95393b8b475b9a4ba74a574b374a374)) = box12430_15_gram6_run0 := by decide +kernel

private theorem box12430_15_gram6_run : box12430_15_gram5_left.bind (run row12430Orientation.signs 23 0x97a47493974393b8b39843a7b9a4a394937493b8ba75a5b4b9a497a4b374a95393b8b475b9a4ba74a574b374a374) = box12430_15_gram6_run0 :=
  box12430_15_gram6_run0_eq

def box12430_15_gram6 : Tree 12 := .close 23 0x97a47493974393b8b39843a7b9a4a394937493b8ba75a5b4b9a497a4b374a95393b8b475b9a4ba74a574b374a374
private theorem box12430_15_gram6_checked : box12430_15_gram6.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12430_15_gram6_run (by decide +kernel)

private def box12430_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram5_right.bind (run row12430Orientation.signs 17 0x95b8b97595b8b975974395b893b8b9a497a4a95393b8b9a4b374a354ba75b475a574))).map Grid.toRows)
private def box12430_15_gram7_run0 : Option (Grid 12) := box12430_15_gram7_run0Rows.map Grid.ofRows
private theorem box12430_15_gram7_run0_eq : (box12430_15_gram5_right.bind (run row12430Orientation.signs 17 0x95b8b97595b8b975974395b893b8b9a497a4a95393b8b9a4b374a354ba75b475a574)) = box12430_15_gram7_run0 := by decide +kernel

private theorem box12430_15_gram7_run : box12430_15_gram5_right.bind (run row12430Orientation.signs 17 0x95b8b97595b8b975974395b893b8b9a497a4a95393b8b9a4b374a354ba75b475a574) = box12430_15_gram7_run0 :=
  box12430_15_gram7_run0_eq

def box12430_15_gram7 : Tree 12 := .close 17 0x95b8b97595b8b975974395b893b8b9a497a4a95393b8b9a4b374a354ba75b475a574
private theorem box12430_15_gram7_checked : box12430_15_gram7.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram7_run (by decide +kernel)

def box12430_15_gram5 : Tree 12 := .split 0 0x0 4 7 (-152808028857208) box12430_15_gram6 box12430_15_gram7
private theorem box12430_15_gram5_checked : box12430_15_gram5.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram5_run box12430_15_gram5_left_eq box12430_15_gram5_right_eq box12430_15_gram6_checked box12430_15_gram7_checked

private def box12430_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram4_right.bind (run row12430Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12430_15_gram8_run0 : Option (Grid 12) := box12430_15_gram8_run0Rows.map Grid.ofRows
private theorem box12430_15_gram8_run0_eq : (box12430_15_gram4_right.bind (run row12430Orientation.signs 3 0x432042534031)) = box12430_15_gram8_run0 := by decide +kernel

private theorem box12430_15_gram8_run : box12430_15_gram4_right.bind (run row12430Orientation.signs 3 0x432042534031) = box12430_15_gram8_run0 :=
  box12430_15_gram8_run0_eq

def box12430_15_gram8 : Tree 12 := .close 3 0x432042534031
private theorem box12430_15_gram8_checked : box12430_15_gram8.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram8_run (by decide +kernel)

def box12430_15_gram4 : Tree 12 := .split 3 0xb475a965a574 3 4 (49802351117244) box12430_15_gram5 box12430_15_gram8
private theorem box12430_15_gram4_checked : box12430_15_gram4.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12430_15_gram4_run box12430_15_gram4_left_eq box12430_15_gram4_right_eq box12430_15_gram5_checked box12430_15_gram8_checked

def box12430_15_gram2 : Tree 12 := .split 0 0x0 4 7 (-171771638454618) box12430_15_gram3 box12430_15_gram4
private theorem box12430_15_gram2_checked : box12430_15_gram2.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram2_run box12430_15_gram2_left_eq box12430_15_gram2_right_eq box12430_15_gram3_checked box12430_15_gram4_checked

private def box12430_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram1_right.bind (run row12430Orientation.signs 1 0x7043))).map Grid.toRows)
private def box12430_15_gram9_run0 : Option (Grid 12) := box12430_15_gram9_run0Rows.map Grid.ofRows
private theorem box12430_15_gram9_run0_eq : (box12430_15_gram1_right.bind (run row12430Orientation.signs 1 0x7043)) = box12430_15_gram9_run0 := by decide +kernel

private theorem box12430_15_gram9_run : box12430_15_gram1_right.bind (run row12430Orientation.signs 1 0x7043) = box12430_15_gram9_run0 :=
  box12430_15_gram9_run0_eq

def box12430_15_gram9 : Tree 12 := .close 1 0x7043
private theorem box12430_15_gram9_checked : box12430_15_gram9.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram9_run (by decide +kernel)

def box12430_15_gram1 : Tree 12 := .split 0 0x0 3 4 (69728330280886) box12430_15_gram2 box12430_15_gram9
private theorem box12430_15_gram1_checked : box12430_15_gram1.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram1_run box12430_15_gram1_left_eq box12430_15_gram1_right_eq box12430_15_gram2_checked box12430_15_gram9_checked

private def box12430_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram0_right.bind (run row12430Orientation.signs 4 0x43b774a242a74275))).map Grid.toRows)
private def box12430_15_gram10_run0 : Option (Grid 12) := box12430_15_gram10_run0Rows.map Grid.ofRows
private theorem box12430_15_gram10_run0_eq : (box12430_15_gram0_right.bind (run row12430Orientation.signs 4 0x43b774a242a74275)) = box12430_15_gram10_run0 := by decide +kernel

private theorem box12430_15_gram10_run : box12430_15_gram0_right.bind (run row12430Orientation.signs 4 0x43b774a242a74275) = box12430_15_gram10_run0 :=
  box12430_15_gram10_run0_eq

private def box12430_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram10_run0 0 0 3 4 (95827171620450) false).map Grid.toRows)
private def box12430_15_gram10_left : Option (Grid 12) := box12430_15_gram10_leftRows.map Grid.ofRows
private theorem box12430_15_gram10_left_eq : splitChild? row12430Orientation.signs box12430_15_gram10_run0 0 0 3 4 (95827171620450) false = box12430_15_gram10_left := by decide +kernel

private def box12430_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram10_run0 0 0 3 4 (95827171620450) true).map Grid.toRows)
private def box12430_15_gram10_right : Option (Grid 12) := box12430_15_gram10_rightRows.map Grid.ofRows
private theorem box12430_15_gram10_right_eq : splitChild? row12430Orientation.signs box12430_15_gram10_run0 0 0 3 4 (95827171620450) true = box12430_15_gram10_right := by decide +kernel

private theorem box12430_15_gram11_run : box12430_15_gram10_left.bind (run row12430Orientation.signs 0 0x0) = box12430_15_gram10_left :=
  run_from_zero row12430Orientation.signs 0 box12430_15_gram10_left

private def box12430_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram10_left 0 0 3 4 (62851771787026) false).map Grid.toRows)
private def box12430_15_gram11_left : Option (Grid 12) := box12430_15_gram11_leftRows.map Grid.ofRows
private theorem box12430_15_gram11_left_eq : splitChild? row12430Orientation.signs box12430_15_gram10_left 0 0 3 4 (62851771787026) false = box12430_15_gram11_left := by decide +kernel

private def box12430_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram10_left 0 0 3 4 (62851771787026) true).map Grid.toRows)
private def box12430_15_gram11_right : Option (Grid 12) := box12430_15_gram11_rightRows.map Grid.ofRows
private theorem box12430_15_gram11_right_eq : splitChild? row12430Orientation.signs box12430_15_gram10_left 0 0 3 4 (62851771787026) true = box12430_15_gram11_right := by decide +kernel

private theorem box12430_15_gram12_run : box12430_15_gram11_left.bind (run row12430Orientation.signs 0 0x0) = box12430_15_gram11_left :=
  run_from_zero row12430Orientation.signs 0 box12430_15_gram11_left

private def box12430_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram11_left 0 0 4 7 (-101566476930783) false).map Grid.toRows)
private def box12430_15_gram12_left : Option (Grid 12) := box12430_15_gram12_leftRows.map Grid.ofRows
private theorem box12430_15_gram12_left_eq : splitChild? row12430Orientation.signs box12430_15_gram11_left 0 0 4 7 (-101566476930783) false = box12430_15_gram12_left := by decide +kernel

private def box12430_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram11_left 0 0 4 7 (-101566476930783) true).map Grid.toRows)
private def box12430_15_gram12_right : Option (Grid 12) := box12430_15_gram12_rightRows.map Grid.ofRows
private theorem box12430_15_gram12_right_eq : splitChild? row12430Orientation.signs box12430_15_gram11_left 0 0 4 7 (-101566476930783) true = box12430_15_gram12_right := by decide +kernel

private theorem box12430_15_gram13_run : box12430_15_gram12_left.bind (run row12430Orientation.signs 0 0x0) = box12430_15_gram12_left :=
  run_from_zero row12430Orientation.signs 0 box12430_15_gram12_left

private def box12430_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram12_left 0 0 3 4 (46364071870314) false).map Grid.toRows)
private def box12430_15_gram13_left : Option (Grid 12) := box12430_15_gram13_leftRows.map Grid.ofRows
private theorem box12430_15_gram13_left_eq : splitChild? row12430Orientation.signs box12430_15_gram12_left 0 0 3 4 (46364071870314) false = box12430_15_gram13_left := by decide +kernel

private def box12430_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram12_left 0 0 3 4 (46364071870314) true).map Grid.toRows)
private def box12430_15_gram13_right : Option (Grid 12) := box12430_15_gram13_rightRows.map Grid.ofRows
private theorem box12430_15_gram13_right_eq : splitChild? row12430Orientation.signs box12430_15_gram12_left 0 0 3 4 (46364071870314) true = box12430_15_gram13_right := by decide +kernel

private def box12430_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram13_left.bind (run row12430Orientation.signs 11 0x42533240425332404253324042533240425332404031))).map Grid.toRows)
private def box12430_15_gram14_run0 : Option (Grid 12) := box12430_15_gram14_run0Rows.map Grid.ofRows
private theorem box12430_15_gram14_run0_eq : (box12430_15_gram13_left.bind (run row12430Orientation.signs 11 0x42533240425332404253324042533240425332404031)) = box12430_15_gram14_run0 := by decide +kernel

private theorem box12430_15_gram14_run : box12430_15_gram13_left.bind (run row12430Orientation.signs 11 0x42533240425332404253324042533240425332404031) = box12430_15_gram14_run0 :=
  box12430_15_gram14_run0_eq

private def box12430_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram14_run0 0 0 4 7 (-117705448095290) false).map Grid.toRows)
private def box12430_15_gram14_left : Option (Grid 12) := box12430_15_gram14_leftRows.map Grid.ofRows
private theorem box12430_15_gram14_left_eq : splitChild? row12430Orientation.signs box12430_15_gram14_run0 0 0 4 7 (-117705448095290) false = box12430_15_gram14_left := by decide +kernel

private def box12430_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12430Orientation.signs box12430_15_gram14_run0 0 0 4 7 (-117705448095290) true).map Grid.toRows)
private def box12430_15_gram14_right : Option (Grid 12) := box12430_15_gram14_rightRows.map Grid.ofRows
private theorem box12430_15_gram14_right_eq : splitChild? row12430Orientation.signs box12430_15_gram14_run0 0 0 4 7 (-117705448095290) true = box12430_15_gram14_right := by decide +kernel

private def box12430_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram14_left.bind (run row12430Orientation.signs 8 0x95b8b95495b8b9a4ba75b475a965a574))).map Grid.toRows)
private def box12430_15_gram15_run0 : Option (Grid 12) := box12430_15_gram15_run0Rows.map Grid.ofRows
private theorem box12430_15_gram15_run0_eq : (box12430_15_gram14_left.bind (run row12430Orientation.signs 8 0x95b8b95495b8b9a4ba75b475a965a574)) = box12430_15_gram15_run0 := by decide +kernel

private theorem box12430_15_gram15_run : box12430_15_gram14_left.bind (run row12430Orientation.signs 8 0x95b8b95495b8b9a4ba75b475a965a574) = box12430_15_gram15_run0 :=
  box12430_15_gram15_run0_eq

def box12430_15_gram15 : Tree 12 := .close 8 0x95b8b95495b8b9a4ba75b475a965a574
private theorem box12430_15_gram15_checked : box12430_15_gram15.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box12430_15_gram15_run (by decide +kernel)

private def box12430_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram14_right.bind (run row12430Orientation.signs 6 0x312032742174427372433240))).map Grid.toRows)
private def box12430_15_gram16_run0 : Option (Grid 12) := box12430_15_gram16_run0Rows.map Grid.ofRows
private theorem box12430_15_gram16_run0_eq : (box12430_15_gram14_right.bind (run row12430Orientation.signs 6 0x312032742174427372433240)) = box12430_15_gram16_run0 := by decide +kernel

private theorem box12430_15_gram16_run : box12430_15_gram14_right.bind (run row12430Orientation.signs 6 0x312032742174427372433240) = box12430_15_gram16_run0 :=
  box12430_15_gram16_run0_eq

def box12430_15_gram16 : Tree 12 := .close 6 0x312032742174427372433240
private theorem box12430_15_gram16_checked : box12430_15_gram16.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram16_run (by decide +kernel)

def box12430_15_gram14 : Tree 12 := .split 11 0x42533240425332404253324042533240425332404031 4 7 (-117705448095290) box12430_15_gram15 box12430_15_gram16
private theorem box12430_15_gram14_checked : box12430_15_gram14.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram14_run box12430_15_gram14_left_eq box12430_15_gram14_right_eq box12430_15_gram15_checked box12430_15_gram16_checked

private def box12430_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram13_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_15_gram17_run0 : Option (Grid 12) := box12430_15_gram17_run0Rows.map Grid.ofRows
private theorem box12430_15_gram17_run0_eq : (box12430_15_gram13_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_15_gram17_run0 := by decide +kernel

private theorem box12430_15_gram17_run : box12430_15_gram13_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_15_gram17_run0 :=
  box12430_15_gram17_run0_eq

def box12430_15_gram17 : Tree 12 := .close 2 0x43204031
private theorem box12430_15_gram17_checked : box12430_15_gram17.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram17_run (by decide +kernel)

def box12430_15_gram13 : Tree 12 := .split 0 0x0 3 4 (46364071870314) box12430_15_gram14 box12430_15_gram17
private theorem box12430_15_gram13_checked : box12430_15_gram13.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram13_run box12430_15_gram13_left_eq box12430_15_gram13_right_eq box12430_15_gram14_checked box12430_15_gram17_checked

private def box12430_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram12_right.bind (run row12430Orientation.signs 2 0xa065a574))).map Grid.toRows)
private def box12430_15_gram18_run0 : Option (Grid 12) := box12430_15_gram18_run0Rows.map Grid.ofRows
private theorem box12430_15_gram18_run0_eq : (box12430_15_gram12_right.bind (run row12430Orientation.signs 2 0xa065a574)) = box12430_15_gram18_run0 := by decide +kernel

private theorem box12430_15_gram18_run : box12430_15_gram12_right.bind (run row12430Orientation.signs 2 0xa065a574) = box12430_15_gram18_run0 :=
  box12430_15_gram18_run0_eq

def box12430_15_gram18 : Tree 12 := .close 2 0xa065a574
private theorem box12430_15_gram18_checked : box12430_15_gram18.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram18_run (by decide +kernel)

def box12430_15_gram12 : Tree 12 := .split 0 0x0 4 7 (-101566476930783) box12430_15_gram13 box12430_15_gram18
private theorem box12430_15_gram12_checked : box12430_15_gram12.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram12_run box12430_15_gram12_left_eq box12430_15_gram12_right_eq box12430_15_gram13_checked box12430_15_gram18_checked

private def box12430_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram11_right.bind (run row12430Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12430_15_gram19_run0 : Option (Grid 12) := box12430_15_gram19_run0Rows.map Grid.ofRows
private theorem box12430_15_gram19_run0_eq : (box12430_15_gram11_right.bind (run row12430Orientation.signs 2 0x43204031)) = box12430_15_gram19_run0 := by decide +kernel

private theorem box12430_15_gram19_run : box12430_15_gram11_right.bind (run row12430Orientation.signs 2 0x43204031) = box12430_15_gram19_run0 :=
  box12430_15_gram19_run0_eq

def box12430_15_gram19 : Tree 12 := .close 2 0x43204031
private theorem box12430_15_gram19_checked : box12430_15_gram19.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram19_run (by decide +kernel)

def box12430_15_gram11 : Tree 12 := .split 0 0x0 3 4 (62851771787026) box12430_15_gram12 box12430_15_gram19
private theorem box12430_15_gram11_checked : box12430_15_gram11.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12430_15_gram11_run box12430_15_gram11_left_eq box12430_15_gram11_right_eq box12430_15_gram12_checked box12430_15_gram19_checked

private def box12430_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12430_15_gram10_right.bind (run row12430Orientation.signs 3 0x403232414031))).map Grid.toRows)
private def box12430_15_gram20_run0 : Option (Grid 12) := box12430_15_gram20_run0Rows.map Grid.ofRows
private theorem box12430_15_gram20_run0_eq : (box12430_15_gram10_right.bind (run row12430Orientation.signs 3 0x403232414031)) = box12430_15_gram20_run0 := by decide +kernel

private theorem box12430_15_gram20_run : box12430_15_gram10_right.bind (run row12430Orientation.signs 3 0x403232414031) = box12430_15_gram20_run0 :=
  box12430_15_gram20_run0_eq

def box12430_15_gram20 : Tree 12 := .close 3 0x403232414031
private theorem box12430_15_gram20_checked : box12430_15_gram20.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12430_15_gram20_run (by decide +kernel)

def box12430_15_gram10 : Tree 12 := .split 4 0x43b774a242a74275 3 4 (95827171620450) box12430_15_gram11 box12430_15_gram20
private theorem box12430_15_gram10_checked : box12430_15_gram10.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12430_15_gram10_run box12430_15_gram10_left_eq box12430_15_gram10_right_eq box12430_15_gram11_checked box12430_15_gram20_checked

def box12430_15_gram0 : Tree 12 := .split 2 0x21303270 4 7 (-133844419259797) box12430_15_gram1 box12430_15_gram10
private theorem box12430_15_gram0_checked : box12430_15_gram0.checkToFrom row12430Orientation.signs (fun _ => false) box12430_15_start = true :=
  Tree.checkToFrom_split_eq box12430_15_gram0_run box12430_15_gram0_left_eq box12430_15_gram0_right_eq box12430_15_gram1_checked box12430_15_gram10_checked

def box12430_15 : CoherenceTree 12 := .box box12430_15_gram0

theorem box12430_15_checked : box12430_15.withAngles row12430Pattern row12430Orientation.signs row12430Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12430Pattern) (s := row12430Orientation.signs) (cuts := row12430Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12430_15_gram0)
    box12430_15_start_eq box12430_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
