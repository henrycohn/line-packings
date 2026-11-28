module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12107_14_start : Option (Grid 12) := box12107_14_startRows.map Grid.ofRows
private theorem box12107_14_start_eq : (some (angleStart row12107Pattern row12107Cuts (208959985835573, 209329421742506))) = box12107_14_start := by decide +kernel

private def box12107_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_start.bind (run row12107Orientation.signs 22 0x92b6b2962130321092b6b2962130321092b6b2962130321092b6b2962130321092b6b29682b5b08343712130))).map Grid.toRows)
private def box12107_14_gram0_run0 : Option (Grid 12) := box12107_14_gram0_run0Rows.map Grid.ofRows
private theorem box12107_14_gram0_run0_eq : (box12107_14_start.bind (run row12107Orientation.signs 22 0x92b6b2962130321092b6b2962130321092b6b2962130321092b6b2962130321092b6b29682b5b08343712130)) = box12107_14_gram0_run0 := by decide +kernel

private theorem box12107_14_gram0_run : box12107_14_start.bind (run row12107Orientation.signs 22 0x92b6b2962130321092b6b2962130321092b6b2962130321092b6b2962130321092b6b29682b5b08343712130) = box12107_14_gram0_run0 :=
  box12107_14_gram0_run0_eq

private def box12107_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram0_run0 0 0 4 8 (121023470286590) false).map Grid.toRows)
private def box12107_14_gram0_left : Option (Grid 12) := box12107_14_gram0_leftRows.map Grid.ofRows
private theorem box12107_14_gram0_left_eq : splitChild? row12107Orientation.signs box12107_14_gram0_run0 0 0 4 8 (121023470286590) false = box12107_14_gram0_left := by decide +kernel

private def box12107_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram0_run0 0 0 4 8 (121023470286590) true).map Grid.toRows)
private def box12107_14_gram0_right : Option (Grid 12) := box12107_14_gram0_rightRows.map Grid.ofRows
private theorem box12107_14_gram0_right_eq : splitChild? row12107Orientation.signs box12107_14_gram0_run0 0 0 4 8 (121023470286590) true = box12107_14_gram0_right := by decide +kernel

private theorem box12107_14_gram1_run : box12107_14_gram0_left.bind (run row12107Orientation.signs 0 0x0) = box12107_14_gram0_left :=
  run_from_zero row12107Orientation.signs 0 box12107_14_gram0_left

private def box12107_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram0_left 0 0 4 11 (-130937673921286) false).map Grid.toRows)
private def box12107_14_gram1_left : Option (Grid 12) := box12107_14_gram1_leftRows.map Grid.ofRows
private theorem box12107_14_gram1_left_eq : splitChild? row12107Orientation.signs box12107_14_gram0_left 0 0 4 11 (-130937673921286) false = box12107_14_gram1_left := by decide +kernel

private def box12107_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram0_left 0 0 4 11 (-130937673921286) true).map Grid.toRows)
private def box12107_14_gram1_right : Option (Grid 12) := box12107_14_gram1_rightRows.map Grid.ofRows
private theorem box12107_14_gram1_right_eq : splitChild? row12107Orientation.signs box12107_14_gram0_left 0 0 4 11 (-130937673921286) true = box12107_14_gram1_right := by decide +kernel

private theorem box12107_14_gram2_run : box12107_14_gram1_left.bind (run row12107Orientation.signs 0 0x0) = box12107_14_gram1_left :=
  run_from_zero row12107Orientation.signs 0 box12107_14_gram1_left

private def box12107_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram1_left 0 0 4 8 (76870494558632) false).map Grid.toRows)
private def box12107_14_gram2_left : Option (Grid 12) := box12107_14_gram2_leftRows.map Grid.ofRows
private theorem box12107_14_gram2_left_eq : splitChild? row12107Orientation.signs box12107_14_gram1_left 0 0 4 8 (76870494558632) false = box12107_14_gram2_left := by decide +kernel

private def box12107_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram1_left 0 0 4 8 (76870494558632) true).map Grid.toRows)
private def box12107_14_gram2_right : Option (Grid 12) := box12107_14_gram2_rightRows.map Grid.ofRows
private theorem box12107_14_gram2_right_eq : splitChild? row12107Orientation.signs box12107_14_gram1_left 0 0 4 8 (76870494558632) true = box12107_14_gram2_right := by decide +kernel

private def box12107_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram2_left.bind (run row12107Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12107_14_gram3_run0 : Option (Grid 12) := box12107_14_gram3_run0Rows.map Grid.ofRows
private theorem box12107_14_gram3_run0_eq : (box12107_14_gram2_left.bind (run row12107Orientation.signs 1 0x9184)) = box12107_14_gram3_run0 := by decide +kernel

private theorem box12107_14_gram3_run : box12107_14_gram2_left.bind (run row12107Orientation.signs 1 0x9184) = box12107_14_gram3_run0 :=
  box12107_14_gram3_run0_eq

private def box12107_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram3_run0 0 0 4 11 (-170133547831896) false).map Grid.toRows)
private def box12107_14_gram3_left : Option (Grid 12) := box12107_14_gram3_leftRows.map Grid.ofRows
private theorem box12107_14_gram3_left_eq : splitChild? row12107Orientation.signs box12107_14_gram3_run0 0 0 4 11 (-170133547831896) false = box12107_14_gram3_left := by decide +kernel

private def box12107_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram3_run0 0 0 4 11 (-170133547831896) true).map Grid.toRows)
private def box12107_14_gram3_right : Option (Grid 12) := box12107_14_gram3_rightRows.map Grid.ofRows
private theorem box12107_14_gram3_right_eq : splitChild? row12107Orientation.signs box12107_14_gram3_run0 0 0 4 11 (-170133547831896) true = box12107_14_gram3_right := by decide +kernel

private def box12107_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram3_left.bind (run row12107Orientation.signs 16 0x40737043438140818041431070949084849140818041903181949174403174ba))).map Grid.toRows)
private def box12107_14_gram4_run0 : Option (Grid 12) := box12107_14_gram4_run0Rows.map Grid.ofRows
private theorem box12107_14_gram4_run0_eq : (box12107_14_gram3_left.bind (run row12107Orientation.signs 16 0x40737043438140818041431070949084849140818041903181949174403174ba)) = box12107_14_gram4_run0 := by decide +kernel

private theorem box12107_14_gram4_run : box12107_14_gram3_left.bind (run row12107Orientation.signs 16 0x40737043438140818041431070949084849140818041903181949174403174ba) = box12107_14_gram4_run0 :=
  box12107_14_gram4_run0_eq

def box12107_14_gram4 : Tree 12 := .close 16 0x40737043438140818041431070949084849140818041903181949174403174ba
private theorem box12107_14_gram4_checked : box12107_14_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12107_14_gram4_run (by decide +kernel)

private def box12107_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba))).map Grid.toRows)
private def box12107_14_gram5_run0 : Option (Grid 12) := box12107_14_gram5_run0Rows.map Grid.ofRows
private theorem box12107_14_gram5_run0_eq : (box12107_14_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba)) = box12107_14_gram5_run0 := by decide +kernel

private theorem box12107_14_gram5_run : box12107_14_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba) = box12107_14_gram5_run0 :=
  box12107_14_gram5_run0_eq

def box12107_14_gram5 : Tree 12 := .close 3 0x8194917474ba
private theorem box12107_14_gram5_checked : box12107_14_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram5_run (by decide +kernel)

def box12107_14_gram3 : Tree 12 := .split 1 0x9184 4 11 (-170133547831896) box12107_14_gram4 box12107_14_gram5
private theorem box12107_14_gram3_checked : box12107_14_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram3_run box12107_14_gram3_left_eq box12107_14_gram3_right_eq box12107_14_gram4_checked box12107_14_gram5_checked

private theorem box12107_14_gram6_run : box12107_14_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_14_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_14_gram2_right

private def box12107_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram2_right 0 0 4 11 (-170133547831896) false).map Grid.toRows)
private def box12107_14_gram6_left : Option (Grid 12) := box12107_14_gram6_leftRows.map Grid.ofRows
private theorem box12107_14_gram6_left_eq : splitChild? row12107Orientation.signs box12107_14_gram2_right 0 0 4 11 (-170133547831896) false = box12107_14_gram6_left := by decide +kernel

private def box12107_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram2_right 0 0 4 11 (-170133547831896) true).map Grid.toRows)
private def box12107_14_gram6_right : Option (Grid 12) := box12107_14_gram6_rightRows.map Grid.ofRows
private theorem box12107_14_gram6_right_eq : splitChild? row12107Orientation.signs box12107_14_gram2_right 0 0 4 11 (-170133547831896) true = box12107_14_gram6_right := by decide +kernel

private def box12107_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram6_left.bind (run row12107Orientation.signs 6 0x4081403181946194917474ba))).map Grid.toRows)
private def box12107_14_gram7_run0 : Option (Grid 12) := box12107_14_gram7_run0Rows.map Grid.ofRows
private theorem box12107_14_gram7_run0_eq : (box12107_14_gram6_left.bind (run row12107Orientation.signs 6 0x4081403181946194917474ba)) = box12107_14_gram7_run0 := by decide +kernel

private theorem box12107_14_gram7_run : box12107_14_gram6_left.bind (run row12107Orientation.signs 6 0x4081403181946194917474ba) = box12107_14_gram7_run0 :=
  box12107_14_gram7_run0_eq

private def box12107_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram7_run0 0 0 4 8 (98946982422611) false).map Grid.toRows)
private def box12107_14_gram7_left : Option (Grid 12) := box12107_14_gram7_leftRows.map Grid.ofRows
private theorem box12107_14_gram7_left_eq : splitChild? row12107Orientation.signs box12107_14_gram7_run0 0 0 4 8 (98946982422611) false = box12107_14_gram7_left := by decide +kernel

private def box12107_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram7_run0 0 0 4 8 (98946982422611) true).map Grid.toRows)
private def box12107_14_gram7_right : Option (Grid 12) := box12107_14_gram7_rightRows.map Grid.ofRows
private theorem box12107_14_gram7_right_eq : splitChild? row12107Orientation.signs box12107_14_gram7_run0 0 0 4 8 (98946982422611) true = box12107_14_gram7_right := by decide +kernel

private def box12107_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram7_left.bind (run row12107Orientation.signs 13 0x7230431090847084408190418041408143818794869481949184))).map Grid.toRows)
private def box12107_14_gram8_run0 : Option (Grid 12) := box12107_14_gram8_run0Rows.map Grid.ofRows
private theorem box12107_14_gram8_run0_eq : (box12107_14_gram7_left.bind (run row12107Orientation.signs 13 0x7230431090847084408190418041408143818794869481949184)) = box12107_14_gram8_run0 := by decide +kernel

private theorem box12107_14_gram8_run : box12107_14_gram7_left.bind (run row12107Orientation.signs 13 0x7230431090847084408190418041408143818794869481949184) = box12107_14_gram8_run0 :=
  box12107_14_gram8_run0_eq

private def box12107_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram8_run0 0 0 4 11 (-189731484787201) false).map Grid.toRows)
private def box12107_14_gram8_left : Option (Grid 12) := box12107_14_gram8_leftRows.map Grid.ofRows
private theorem box12107_14_gram8_left_eq : splitChild? row12107Orientation.signs box12107_14_gram8_run0 0 0 4 11 (-189731484787201) false = box12107_14_gram8_left := by decide +kernel

private def box12107_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram8_run0 0 0 4 11 (-189731484787201) true).map Grid.toRows)
private def box12107_14_gram8_right : Option (Grid 12) := box12107_14_gram8_rightRows.map Grid.ofRows
private theorem box12107_14_gram8_right_eq : splitChild? row12107Orientation.signs box12107_14_gram8_run0 0 0 4 11 (-189731484787201) true = box12107_14_gram8_right := by decide +kernel

private def box12107_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram8_left.bind (run row12107Orientation.signs 32 0x76417631632121306120321021a02130a09790a67084a06440818741804132606340631061b960a9a0b8a197a8948794769481946384b0849174a964a04174ba64b9a1b7a9b4b894b184))).map Grid.toRows)
private def box12107_14_gram9_run0 : Option (Grid 12) := box12107_14_gram9_run0Rows.map Grid.ofRows
private theorem box12107_14_gram9_run0_eq : (box12107_14_gram8_left.bind (run row12107Orientation.signs 32 0x76417631632121306120321021a02130a09790a67084a06440818741804132606340631061b960a9a0b8a197a8948794769481946384b0849174a964a04174ba64b9a1b7a9b4b894b184)) = box12107_14_gram9_run0 := by decide +kernel

private def box12107_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram9_run0.bind (run row12107Orientation.signs 5 0x76417631632121306120))).map Grid.toRows)
private def box12107_14_gram9_run32 : Option (Grid 12) := box12107_14_gram9_run32Rows.map Grid.ofRows
private theorem box12107_14_gram9_run32_eq : (box12107_14_gram9_run0.bind (run row12107Orientation.signs 5 0x76417631632121306120)) = box12107_14_gram9_run32 := by decide +kernel

private theorem box12107_14_gram9_run : box12107_14_gram8_left.bind (run row12107Orientation.signs 37 0x76417631632121306120321021a02130a09790a67084a06440818741804132606340631061b960a9a0b8a197a8948794769481946384b0849174a964a04174ba64b9a1b7a9b4b894b184) = box12107_14_gram9_run32 :=
  run_from_eq row12107Orientation.signs 32 5 0x76417631632121306120321021a02130a09790a67084a06440818741804132606340631061b960a9a0b8a197a8948794769481946384b0849174a964a04174ba64b9a1b7a9b4b894b184 box12107_14_gram9_run0_eq (box12107_14_gram9_run32_eq)

def box12107_14_gram9 : Tree 12 := .close 37 0x76417631632121306120321021a02130a09790a67084a06440818741804132606340631061b960a9a0b8a197a8948794769481946384b0849174a964a04174ba64b9a1b7a9b4b894b184
private theorem box12107_14_gram9_checked : box12107_14_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box12107_14_gram9_run (by decide +kernel)

private def box12107_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram8_right.bind (run row12107Orientation.signs 14 0x6120219792b697b461a460849174b23074ba64b9a1b7b384b184b084))).map Grid.toRows)
private def box12107_14_gram10_run0 : Option (Grid 12) := box12107_14_gram10_run0Rows.map Grid.ofRows
private theorem box12107_14_gram10_run0_eq : (box12107_14_gram8_right.bind (run row12107Orientation.signs 14 0x6120219792b697b461a460849174b23074ba64b9a1b7b384b184b084)) = box12107_14_gram10_run0 := by decide +kernel

private theorem box12107_14_gram10_run : box12107_14_gram8_right.bind (run row12107Orientation.signs 14 0x6120219792b697b461a460849174b23074ba64b9a1b7b384b184b084) = box12107_14_gram10_run0 :=
  box12107_14_gram10_run0_eq

def box12107_14_gram10 : Tree 12 := .close 14 0x6120219792b697b461a460849174b23074ba64b9a1b7b384b184b084
private theorem box12107_14_gram10_checked : box12107_14_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram10_run (by decide +kernel)

def box12107_14_gram8 : Tree 12 := .split 13 0x7230431090847084408190418041408143818794869481949184 4 11 (-189731484787201) box12107_14_gram9 box12107_14_gram10
private theorem box12107_14_gram8_checked : box12107_14_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram8_run box12107_14_gram8_left_eq box12107_14_gram8_right_eq box12107_14_gram9_checked box12107_14_gram10_checked

private def box12107_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram7_right.bind (run row12107Orientation.signs 1 0x5194))).map Grid.toRows)
private def box12107_14_gram11_run0 : Option (Grid 12) := box12107_14_gram11_run0Rows.map Grid.ofRows
private theorem box12107_14_gram11_run0_eq : (box12107_14_gram7_right.bind (run row12107Orientation.signs 1 0x5194)) = box12107_14_gram11_run0 := by decide +kernel

private theorem box12107_14_gram11_run : box12107_14_gram7_right.bind (run row12107Orientation.signs 1 0x5194) = box12107_14_gram11_run0 :=
  box12107_14_gram11_run0_eq

private def box12107_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram11_run0 0 0 4 11 (-189731484787201) false).map Grid.toRows)
private def box12107_14_gram11_left : Option (Grid 12) := box12107_14_gram11_leftRows.map Grid.ofRows
private theorem box12107_14_gram11_left_eq : splitChild? row12107Orientation.signs box12107_14_gram11_run0 0 0 4 11 (-189731484787201) false = box12107_14_gram11_left := by decide +kernel

private def box12107_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram11_run0 0 0 4 11 (-189731484787201) true).map Grid.toRows)
private def box12107_14_gram11_right : Option (Grid 12) := box12107_14_gram11_rightRows.map Grid.ofRows
private theorem box12107_14_gram11_right_eq : splitChild? row12107Orientation.signs box12107_14_gram11_run0 0 0 4 11 (-189731484787201) true = box12107_14_gram11_right := by decide +kernel

private def box12107_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram11_left.bind (run row12107Orientation.signs 8 0x72b6869476948194917474ba64b9a9b4))).map Grid.toRows)
private def box12107_14_gram12_run0 : Option (Grid 12) := box12107_14_gram12_run0Rows.map Grid.ofRows
private theorem box12107_14_gram12_run0_eq : (box12107_14_gram11_left.bind (run row12107Orientation.signs 8 0x72b6869476948194917474ba64b9a9b4)) = box12107_14_gram12_run0 := by decide +kernel

private theorem box12107_14_gram12_run : box12107_14_gram11_left.bind (run row12107Orientation.signs 8 0x72b6869476948194917474ba64b9a9b4) = box12107_14_gram12_run0 :=
  box12107_14_gram12_run0_eq

private def box12107_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram12_run0 0 0 4 8 (109985226354600) false).map Grid.toRows)
private def box12107_14_gram12_left : Option (Grid 12) := box12107_14_gram12_leftRows.map Grid.ofRows
private theorem box12107_14_gram12_left_eq : splitChild? row12107Orientation.signs box12107_14_gram12_run0 0 0 4 8 (109985226354600) false = box12107_14_gram12_left := by decide +kernel

private def box12107_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram12_run0 0 0 4 8 (109985226354600) true).map Grid.toRows)
private def box12107_14_gram12_right : Option (Grid 12) := box12107_14_gram12_rightRows.map Grid.ofRows
private theorem box12107_14_gram12_right_eq : splitChild? row12107Orientation.signs box12107_14_gram12_run0 0 0 4 8 (109985226354600) true = box12107_14_gram12_right := by decide +kernel

private def box12107_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram12_left.bind (run row12107Orientation.signs 18 0xa174a1647164615221606130631051b8b18461846084408165b8a197b894869481946384))).map Grid.toRows)
private def box12107_14_gram13_run0 : Option (Grid 12) := box12107_14_gram13_run0Rows.map Grid.ofRows
private theorem box12107_14_gram13_run0_eq : (box12107_14_gram12_left.bind (run row12107Orientation.signs 18 0xa174a1647164615221606130631051b8b18461846084408165b8a197b894869481946384)) = box12107_14_gram13_run0 := by decide +kernel

private theorem box12107_14_gram13_run : box12107_14_gram12_left.bind (run row12107Orientation.signs 18 0xa174a1647164615221606130631051b8b18461846084408165b8a197b894869481946384) = box12107_14_gram13_run0 :=
  box12107_14_gram13_run0_eq

def box12107_14_gram13 : Tree 12 := .close 18 0xa174a1647164615221606130631051b8b18461846084408165b8a197b894869481946384
private theorem box12107_14_gram13_checked : box12107_14_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box12107_14_gram13_run (by decide +kernel)

private def box12107_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram12_right.bind (run row12107Orientation.signs 20 0x632121606120321021b992b6b296927121606130632063106384b184618460846120b89486946084))).map Grid.toRows)
private def box12107_14_gram14_run0 : Option (Grid 12) := box12107_14_gram14_run0Rows.map Grid.ofRows
private theorem box12107_14_gram14_run0_eq : (box12107_14_gram12_right.bind (run row12107Orientation.signs 20 0x632121606120321021b992b6b296927121606130632063106384b184618460846120b89486946084)) = box12107_14_gram14_run0 := by decide +kernel

private theorem box12107_14_gram14_run : box12107_14_gram12_right.bind (run row12107Orientation.signs 20 0x632121606120321021b992b6b296927121606130632063106384b184618460846120b89486946084) = box12107_14_gram14_run0 :=
  box12107_14_gram14_run0_eq

def box12107_14_gram14 : Tree 12 := .close 20 0x632121606120321021b992b6b296927121606130632063106384b184618460846120b89486946084
private theorem box12107_14_gram14_checked : box12107_14_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram14_run (by decide +kernel)

def box12107_14_gram12 : Tree 12 := .split 8 0x72b6869476948194917474ba64b9a9b4 4 8 (109985226354600) box12107_14_gram13 box12107_14_gram14
private theorem box12107_14_gram12_checked : box12107_14_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram12_run box12107_14_gram12_left_eq box12107_14_gram12_right_eq box12107_14_gram13_checked box12107_14_gram14_checked

private def box12107_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram11_right.bind (run row12107Orientation.signs 32 0x9210219792b672b690a6b296a06492b19271a041904140312160723061306310431061a47694a1946384b184908460849174a0744381708140818041612097baa6b9879486948194a1749174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_14_gram15_run0 : Option (Grid 12) := box12107_14_gram15_run0Rows.map Grid.ofRows
private theorem box12107_14_gram15_run0_eq : (box12107_14_gram11_right.bind (run row12107Orientation.signs 32 0x9210219792b672b690a6b296a06492b19271a041904140312160723061306310431061a47694a1946384b184908460849174a0744381708140818041612097baa6b9879486948194a1749174a96474ba64b9a9b4)) = box12107_14_gram15_run0 := by decide +kernel

private def box12107_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram15_run0.bind (run row12107Orientation.signs 10 0x9210219792b672b690a6b296a06492b19271a041))).map Grid.toRows)
private def box12107_14_gram15_run32 : Option (Grid 12) := box12107_14_gram15_run32Rows.map Grid.ofRows
private theorem box12107_14_gram15_run32_eq : (box12107_14_gram15_run0.bind (run row12107Orientation.signs 10 0x9210219792b672b690a6b296a06492b19271a041)) = box12107_14_gram15_run32 := by decide +kernel

private theorem box12107_14_gram15_run : box12107_14_gram11_right.bind (run row12107Orientation.signs 42 0x9210219792b672b690a6b296a06492b19271a041904140312160723061306310431061a47694a1946384b184908460849174a0744381708140818041612097baa6b9879486948194a1749174a96474ba64b9a9b4) = box12107_14_gram15_run32 :=
  run_from_eq row12107Orientation.signs 32 10 0x9210219792b672b690a6b296a06492b19271a041904140312160723061306310431061a47694a1946384b184908460849174a0744381708140818041612097baa6b9879486948194a1749174a96474ba64b9a9b4 box12107_14_gram15_run0_eq (box12107_14_gram15_run32_eq)

def box12107_14_gram15 : Tree 12 := .close 42 0x9210219792b672b690a6b296a06492b19271a041904140312160723061306310431061a47694a1946384b184908460849174a0744381708140818041612097baa6b9879486948194a1749174a96474ba64b9a9b4
private theorem box12107_14_gram15_checked : box12107_14_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram15_run (by decide +kernel)

def box12107_14_gram11 : Tree 12 := .split 1 0x5194 4 11 (-189731484787201) box12107_14_gram12 box12107_14_gram15
private theorem box12107_14_gram11_checked : box12107_14_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box12107_14_gram11_run box12107_14_gram11_left_eq box12107_14_gram11_right_eq box12107_14_gram12_checked box12107_14_gram15_checked

def box12107_14_gram7 : Tree 12 := .split 6 0x4081403181946194917474ba 4 8 (98946982422611) box12107_14_gram8 box12107_14_gram11
private theorem box12107_14_gram7_checked : box12107_14_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram7_run box12107_14_gram7_left_eq box12107_14_gram7_right_eq box12107_14_gram8_checked box12107_14_gram11_checked

private def box12107_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram6_right.bind (run row12107Orientation.signs 32 0x621060b9219792b690b6b296b096603292719041403172b032606340b230723061306310431060b9b3a76384b08490847064a39190418041403161204310a1b7b184b1746174607443919381408176b48694769481946194917474ba64b9))).map Grid.toRows)
private def box12107_14_gram16_run0 : Option (Grid 12) := box12107_14_gram16_run0Rows.map Grid.ofRows
private theorem box12107_14_gram16_run0_eq : (box12107_14_gram6_right.bind (run row12107Orientation.signs 32 0x621060b9219792b690b6b296b096603292719041403172b032606340b230723061306310431060b9b3a76384b08490847064a39190418041403161204310a1b7b184b1746174607443919381408176b48694769481946194917474ba64b9)) = box12107_14_gram16_run0 := by decide +kernel

private def box12107_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram16_run0.bind (run row12107Orientation.signs 15 0x621060b9219792b690b6b296b096603292719041403172b032606340b230))).map Grid.toRows)
private def box12107_14_gram16_run32 : Option (Grid 12) := box12107_14_gram16_run32Rows.map Grid.ofRows
private theorem box12107_14_gram16_run32_eq : (box12107_14_gram16_run0.bind (run row12107Orientation.signs 15 0x621060b9219792b690b6b296b096603292719041403172b032606340b230)) = box12107_14_gram16_run32 := by decide +kernel

private theorem box12107_14_gram16_run : box12107_14_gram6_right.bind (run row12107Orientation.signs 47 0x621060b9219792b690b6b296b096603292719041403172b032606340b230723061306310431060b9b3a76384b08490847064a39190418041403161204310a1b7b184b1746174607443919381408176b48694769481946194917474ba64b9) = box12107_14_gram16_run32 :=
  run_from_eq row12107Orientation.signs 32 15 0x621060b9219792b690b6b296b096603292719041403172b032606340b230723061306310431060b9b3a76384b08490847064a39190418041403161204310a1b7b184b1746174607443919381408176b48694769481946194917474ba64b9 box12107_14_gram16_run0_eq (box12107_14_gram16_run32_eq)

def box12107_14_gram16 : Tree 12 := .close 47 0x621060b9219792b690b6b296b096603292719041403172b032606340b230723061306310431060b9b3a76384b08490847064a39190418041403161204310a1b7b184b1746174607443919381408176b48694769481946194917474ba64b9
private theorem box12107_14_gram16_checked : box12107_14_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram16_run (by decide +kernel)

def box12107_14_gram6 : Tree 12 := .split 0 0x0 4 11 (-170133547831896) box12107_14_gram7 box12107_14_gram16
private theorem box12107_14_gram6_checked : box12107_14_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_14_gram6_run box12107_14_gram6_left_eq box12107_14_gram6_right_eq box12107_14_gram7_checked box12107_14_gram16_checked

def box12107_14_gram2 : Tree 12 := .split 0 0x0 4 8 (76870494558632) box12107_14_gram3 box12107_14_gram6
private theorem box12107_14_gram2_checked : box12107_14_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram2_run box12107_14_gram2_left_eq box12107_14_gram2_right_eq box12107_14_gram3_checked box12107_14_gram6_checked

private def box12107_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram1_right.bind (run row12107Orientation.signs 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba))).map Grid.toRows)
private def box12107_14_gram17_run0 : Option (Grid 12) := box12107_14_gram17_run0Rows.map Grid.ofRows
private theorem box12107_14_gram17_run0_eq : (box12107_14_gram1_right.bind (run row12107Orientation.signs 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba)) = box12107_14_gram17_run0 := by decide +kernel

private theorem box12107_14_gram17_run : box12107_14_gram1_right.bind (run row12107Orientation.signs 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba) = box12107_14_gram17_run0 :=
  box12107_14_gram17_run0_eq

def box12107_14_gram17 : Tree 12 := .close 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba
private theorem box12107_14_gram17_checked : box12107_14_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram17_run (by decide +kernel)

def box12107_14_gram1 : Tree 12 := .split 0 0x0 4 11 (-130937673921286) box12107_14_gram2 box12107_14_gram17
private theorem box12107_14_gram1_checked : box12107_14_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram1_run box12107_14_gram1_left_eq box12107_14_gram1_right_eq box12107_14_gram2_checked box12107_14_gram17_checked

private def box12107_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12107_14_gram18_run0 : Option (Grid 12) := box12107_14_gram18_run0Rows.map Grid.ofRows
private theorem box12107_14_gram18_run0_eq : (box12107_14_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8)) = box12107_14_gram18_run0 := by decide +kernel

private theorem box12107_14_gram18_run : box12107_14_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8) = box12107_14_gram18_run0 :=
  box12107_14_gram18_run0_eq

private def box12107_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram18_run0 0 0 4 11 (-155410178661673) false).map Grid.toRows)
private def box12107_14_gram18_left : Option (Grid 12) := box12107_14_gram18_leftRows.map Grid.ofRows
private theorem box12107_14_gram18_left_eq : splitChild? row12107Orientation.signs box12107_14_gram18_run0 0 0 4 11 (-155410178661673) false = box12107_14_gram18_left := by decide +kernel

private def box12107_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram18_run0 0 0 4 11 (-155410178661673) true).map Grid.toRows)
private def box12107_14_gram18_right : Option (Grid 12) := box12107_14_gram18_rightRows.map Grid.ofRows
private theorem box12107_14_gram18_right_eq : splitChild? row12107Orientation.signs box12107_14_gram18_run0 0 0 4 11 (-155410178661673) true = box12107_14_gram18_right := by decide +kernel

private def box12107_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram18_left.bind (run row12107Orientation.signs 3 0x6194917474ba))).map Grid.toRows)
private def box12107_14_gram19_run0 : Option (Grid 12) := box12107_14_gram19_run0Rows.map Grid.ofRows
private theorem box12107_14_gram19_run0_eq : (box12107_14_gram18_left.bind (run row12107Orientation.signs 3 0x6194917474ba)) = box12107_14_gram19_run0 := by decide +kernel

private theorem box12107_14_gram19_run : box12107_14_gram18_left.bind (run row12107Orientation.signs 3 0x6194917474ba) = box12107_14_gram19_run0 :=
  box12107_14_gram19_run0_eq

private def box12107_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram19_run0 0 0 4 8 (165176446014548) false).map Grid.toRows)
private def box12107_14_gram19_left : Option (Grid 12) := box12107_14_gram19_leftRows.map Grid.ofRows
private theorem box12107_14_gram19_left_eq : splitChild? row12107Orientation.signs box12107_14_gram19_run0 0 0 4 8 (165176446014548) false = box12107_14_gram19_left := by decide +kernel

private def box12107_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram19_run0 0 0 4 8 (165176446014548) true).map Grid.toRows)
private def box12107_14_gram19_right : Option (Grid 12) := box12107_14_gram19_rightRows.map Grid.ofRows
private theorem box12107_14_gram19_right_eq : splitChild? row12107Orientation.signs box12107_14_gram19_run0 0 0 4 8 (165176446014548) true = box12107_14_gram19_right := by decide +kernel

private theorem box12107_14_gram20_run : box12107_14_gram19_left.bind (run row12107Orientation.signs 0 0x0) = box12107_14_gram19_left :=
  run_from_zero row12107Orientation.signs 0 box12107_14_gram19_left

private def box12107_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram19_left 0 0 4 11 (-182369800202090) false).map Grid.toRows)
private def box12107_14_gram20_left : Option (Grid 12) := box12107_14_gram20_leftRows.map Grid.ofRows
private theorem box12107_14_gram20_left_eq : splitChild? row12107Orientation.signs box12107_14_gram19_left 0 0 4 11 (-182369800202090) false = box12107_14_gram20_left := by decide +kernel

private def box12107_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram19_left 0 0 4 11 (-182369800202090) true).map Grid.toRows)
private def box12107_14_gram20_right : Option (Grid 12) := box12107_14_gram20_rightRows.map Grid.ofRows
private theorem box12107_14_gram20_right_eq : splitChild? row12107Orientation.signs box12107_14_gram19_left 0 0 4 11 (-182369800202090) true = box12107_14_gram20_right := by decide +kernel

private def box12107_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram20_left.bind (run row12107Orientation.signs 4 0x4391917474ba64b9))).map Grid.toRows)
private def box12107_14_gram21_run0 : Option (Grid 12) := box12107_14_gram21_run0Rows.map Grid.ofRows
private theorem box12107_14_gram21_run0_eq : (box12107_14_gram20_left.bind (run row12107Orientation.signs 4 0x4391917474ba64b9)) = box12107_14_gram21_run0 := by decide +kernel

private theorem box12107_14_gram21_run : box12107_14_gram20_left.bind (run row12107Orientation.signs 4 0x4391917474ba64b9) = box12107_14_gram21_run0 :=
  box12107_14_gram21_run0_eq

private def box12107_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram21_run0 0 0 4 8 (143099958150569) false).map Grid.toRows)
private def box12107_14_gram21_left : Option (Grid 12) := box12107_14_gram21_leftRows.map Grid.ofRows
private theorem box12107_14_gram21_left_eq : splitChild? row12107Orientation.signs box12107_14_gram21_run0 0 0 4 8 (143099958150569) false = box12107_14_gram21_left := by decide +kernel

private def box12107_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram21_run0 0 0 4 8 (143099958150569) true).map Grid.toRows)
private def box12107_14_gram21_right : Option (Grid 12) := box12107_14_gram21_rightRows.map Grid.ofRows
private theorem box12107_14_gram21_right_eq : splitChild? row12107Orientation.signs box12107_14_gram21_run0 0 0 4 8 (143099958150569) true = box12107_14_gram21_right := by decide +kernel

private def box12107_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram21_left.bind (run row12107Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box12107_14_gram22_run0 : Option (Grid 12) := box12107_14_gram22_run0Rows.map Grid.ofRows
private theorem box12107_14_gram22_run0_eq : (box12107_14_gram21_left.bind (run row12107Orientation.signs 5 0x40314310403143104031)) = box12107_14_gram22_run0 := by decide +kernel

private theorem box12107_14_gram22_run : box12107_14_gram21_left.bind (run row12107Orientation.signs 5 0x40314310403143104031) = box12107_14_gram22_run0 :=
  box12107_14_gram22_run0_eq

private def box12107_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram22_run0 0 0 4 11 (-195849610972298) false).map Grid.toRows)
private def box12107_14_gram22_left : Option (Grid 12) := box12107_14_gram22_leftRows.map Grid.ofRows
private theorem box12107_14_gram22_left_eq : splitChild? row12107Orientation.signs box12107_14_gram22_run0 0 0 4 11 (-195849610972298) false = box12107_14_gram22_left := by decide +kernel

private def box12107_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram22_run0 0 0 4 11 (-195849610972298) true).map Grid.toRows)
private def box12107_14_gram22_right : Option (Grid 12) := box12107_14_gram22_rightRows.map Grid.ofRows
private theorem box12107_14_gram22_right_eq : splitChild? row12107Orientation.signs box12107_14_gram22_run0 0 0 4 11 (-195849610972298) true = box12107_14_gram22_right := by decide +kernel

private def box12107_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram22_left.bind (run row12107Orientation.signs 14 0x612021b992b6b28661a460848296b1a48694a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_14_gram23_run0 : Option (Grid 12) := box12107_14_gram23_run0Rows.map Grid.ofRows
private theorem box12107_14_gram23_run0_eq : (box12107_14_gram22_left.bind (run row12107Orientation.signs 14 0x612021b992b6b28661a460848296b1a48694a17474ba64b9a197a9b4)) = box12107_14_gram23_run0 := by decide +kernel

private theorem box12107_14_gram23_run : box12107_14_gram22_left.bind (run row12107Orientation.signs 14 0x612021b992b6b28661a460848296b1a48694a17474ba64b9a197a9b4) = box12107_14_gram23_run0 :=
  box12107_14_gram23_run0_eq

def box12107_14_gram23 : Tree 12 := .close 14 0x612021b992b6b28661a460848296b1a48694a17474ba64b9a197a9b4
private theorem box12107_14_gram23_checked : box12107_14_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box12107_14_gram23_run (by decide +kernel)

private def box12107_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram22_right.bind (run row12107Orientation.signs 28 0x21b992b6b29692b1927121606130631063846084917497ba72b672a6a6b476b4b1a461a486947694a174a96474ba64b9a197a9b497b4a6b4))).map Grid.toRows)
private def box12107_14_gram24_run0 : Option (Grid 12) := box12107_14_gram24_run0Rows.map Grid.ofRows
private theorem box12107_14_gram24_run0_eq : (box12107_14_gram22_right.bind (run row12107Orientation.signs 28 0x21b992b6b29692b1927121606130631063846084917497ba72b672a6a6b476b4b1a461a486947694a174a96474ba64b9a197a9b497b4a6b4)) = box12107_14_gram24_run0 := by decide +kernel

private theorem box12107_14_gram24_run : box12107_14_gram22_right.bind (run row12107Orientation.signs 28 0x21b992b6b29692b1927121606130631063846084917497ba72b672a6a6b476b4b1a461a486947694a174a96474ba64b9a197a9b497b4a6b4) = box12107_14_gram24_run0 :=
  box12107_14_gram24_run0_eq

def box12107_14_gram24 : Tree 12 := .close 28 0x21b992b6b29692b1927121606130631063846084917497ba72b672a6a6b476b4b1a461a486947694a174a96474ba64b9a197a9b497b4a6b4
private theorem box12107_14_gram24_checked : box12107_14_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram24_run (by decide +kernel)

def box12107_14_gram22 : Tree 12 := .split 5 0x40314310403143104031 4 11 (-195849610972298) box12107_14_gram23 box12107_14_gram24
private theorem box12107_14_gram22_checked : box12107_14_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram22_run box12107_14_gram22_left_eq box12107_14_gram22_right_eq box12107_14_gram23_checked box12107_14_gram24_checked

private def box12107_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram21_right.bind (run row12107Orientation.signs 12 0x9384403143104031431040314310a864403186b9b8948694))).map Grid.toRows)
private def box12107_14_gram25_run0 : Option (Grid 12) := box12107_14_gram25_run0Rows.map Grid.ofRows
private theorem box12107_14_gram25_run0_eq : (box12107_14_gram21_right.bind (run row12107Orientation.signs 12 0x9384403143104031431040314310a864403186b9b8948694)) = box12107_14_gram25_run0 := by decide +kernel

private theorem box12107_14_gram25_run : box12107_14_gram21_right.bind (run row12107Orientation.signs 12 0x9384403143104031431040314310a864403186b9b8948694) = box12107_14_gram25_run0 :=
  box12107_14_gram25_run0_eq

private def box12107_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram25_run0 0 0 4 11 (-195849610972298) false).map Grid.toRows)
private def box12107_14_gram25_left : Option (Grid 12) := box12107_14_gram25_leftRows.map Grid.ofRows
private theorem box12107_14_gram25_left_eq : splitChild? row12107Orientation.signs box12107_14_gram25_run0 0 0 4 11 (-195849610972298) false = box12107_14_gram25_left := by decide +kernel

private def box12107_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_14_gram25_run0 0 0 4 11 (-195849610972298) true).map Grid.toRows)
private def box12107_14_gram25_right : Option (Grid 12) := box12107_14_gram25_rightRows.map Grid.ofRows
private theorem box12107_14_gram25_right_eq : splitChild? row12107Orientation.signs box12107_14_gram25_run0 0 0 4 11 (-195849610972298) true = box12107_14_gram25_right := by decide +kernel

private def box12107_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram25_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_14_gram26_run0 : Option (Grid 12) := box12107_14_gram26_run0Rows.map Grid.ofRows
private theorem box12107_14_gram26_run0_eq : (box12107_14_gram25_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4)) = box12107_14_gram26_run0 := by decide +kernel

private theorem box12107_14_gram26_run : box12107_14_gram25_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4) = box12107_14_gram26_run0 :=
  box12107_14_gram26_run0_eq

def box12107_14_gram26 : Tree 12 := .close 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4
private theorem box12107_14_gram26_checked : box12107_14_gram26.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box12107_14_gram26_run (by decide +kernel)

private def box12107_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram25_right.bind (run row12107Orientation.signs 32 0x806480734072703242717261426170617641603121306120321063a963a872a82197a38772b6408672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894))).map Grid.toRows)
private def box12107_14_gram27_run0 : Option (Grid 12) := box12107_14_gram27_run0Rows.map Grid.ofRows
private theorem box12107_14_gram27_run0_eq : (box12107_14_gram25_right.bind (run row12107Orientation.signs 32 0x806480734072703242717261426170617641603121306120321063a963a872a82197a38772b6408672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894)) = box12107_14_gram27_run0 := by decide +kernel

private def box12107_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram27_run0.bind (run row12107Orientation.signs 14 0x806480734072703242717261426170617641603121306120321063a9))).map Grid.toRows)
private def box12107_14_gram27_run32 : Option (Grid 12) := box12107_14_gram27_run32Rows.map Grid.ofRows
private theorem box12107_14_gram27_run32_eq : (box12107_14_gram27_run0.bind (run row12107Orientation.signs 14 0x806480734072703242717261426170617641603121306120321063a9)) = box12107_14_gram27_run32 := by decide +kernel

private theorem box12107_14_gram27_run : box12107_14_gram25_right.bind (run row12107Orientation.signs 46 0x806480734072703242717261426170617641603121306120321063a963a872a82197a38772b6408672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894) = box12107_14_gram27_run32 :=
  run_from_eq row12107Orientation.signs 32 14 0x806480734072703242717261426170617641603121306120321063a963a872a82197a38772b6408672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894 box12107_14_gram27_run0_eq (box12107_14_gram27_run32_eq)

def box12107_14_gram27 : Tree 12 := .close 46 0x806480734072703242717261426170617641603121306120321063a963a872a82197a38772b6408672a597b4a6b476b475a461a48794869476946084a1749174a964a864637174ba64b986a976a954b8a197a9b497b4a6b486b4b894
private theorem box12107_14_gram27_checked : box12107_14_gram27.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram27_run (by decide +kernel)

def box12107_14_gram25 : Tree 12 := .split 12 0x9384403143104031431040314310a864403186b9b8948694 4 11 (-195849610972298) box12107_14_gram26 box12107_14_gram27
private theorem box12107_14_gram25_checked : box12107_14_gram25.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box12107_14_gram25_run box12107_14_gram25_left_eq box12107_14_gram25_right_eq box12107_14_gram26_checked box12107_14_gram27_checked

def box12107_14_gram21 : Tree 12 := .split 4 0x4391917474ba64b9 4 8 (143099958150569) box12107_14_gram22 box12107_14_gram25
private theorem box12107_14_gram21_checked : box12107_14_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram21_run box12107_14_gram21_left_eq box12107_14_gram21_right_eq box12107_14_gram22_checked box12107_14_gram25_checked

private def box12107_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram20_right.bind (run row12107Orientation.signs 20 0x7641612021a0a064a07460747064403143104031a1946174439176b49174a04174ba64b9a197a9b4))).map Grid.toRows)
private def box12107_14_gram28_run0 : Option (Grid 12) := box12107_14_gram28_run0Rows.map Grid.ofRows
private theorem box12107_14_gram28_run0_eq : (box12107_14_gram20_right.bind (run row12107Orientation.signs 20 0x7641612021a0a064a07460747064403143104031a1946174439176b49174a04174ba64b9a197a9b4)) = box12107_14_gram28_run0 := by decide +kernel

private theorem box12107_14_gram28_run : box12107_14_gram20_right.bind (run row12107Orientation.signs 20 0x7641612021a0a064a07460747064403143104031a1946174439176b49174a04174ba64b9a197a9b4) = box12107_14_gram28_run0 :=
  box12107_14_gram28_run0_eq

def box12107_14_gram28 : Tree 12 := .close 20 0x7641612021a0a064a07460747064403143104031a1946174439176b49174a04174ba64b9a197a9b4
private theorem box12107_14_gram28_checked : box12107_14_gram28.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram28_run (by decide +kernel)

def box12107_14_gram20 : Tree 12 := .split 0 0x0 4 11 (-182369800202090) box12107_14_gram21 box12107_14_gram28
private theorem box12107_14_gram20_checked : box12107_14_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram20_run box12107_14_gram20_left_eq box12107_14_gram20_right_eq box12107_14_gram21_checked box12107_14_gram28_checked

private def box12107_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram19_right.bind (run row12107Orientation.signs 1 0x8054))).map Grid.toRows)
private def box12107_14_gram29_run0 : Option (Grid 12) := box12107_14_gram29_run0Rows.map Grid.ofRows
private theorem box12107_14_gram29_run0_eq : (box12107_14_gram19_right.bind (run row12107Orientation.signs 1 0x8054)) = box12107_14_gram29_run0 := by decide +kernel

private theorem box12107_14_gram29_run : box12107_14_gram19_right.bind (run row12107Orientation.signs 1 0x8054) = box12107_14_gram29_run0 :=
  box12107_14_gram29_run0_eq

def box12107_14_gram29 : Tree 12 := .close 1 0x8054
private theorem box12107_14_gram29_checked : box12107_14_gram29.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram29_run (by decide +kernel)

def box12107_14_gram19 : Tree 12 := .split 3 0x6194917474ba 4 8 (165176446014548) box12107_14_gram20 box12107_14_gram29
private theorem box12107_14_gram19_checked : box12107_14_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box12107_14_gram19_run box12107_14_gram19_left_eq box12107_14_gram19_right_eq box12107_14_gram20_checked box12107_14_gram29_checked

private def box12107_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_14_gram18_right.bind (run row12107Orientation.signs 19 0x6120219792b672b6b296927172306074706440316174439172a676b476946194917474ba64b9))).map Grid.toRows)
private def box12107_14_gram30_run0 : Option (Grid 12) := box12107_14_gram30_run0Rows.map Grid.ofRows
private theorem box12107_14_gram30_run0_eq : (box12107_14_gram18_right.bind (run row12107Orientation.signs 19 0x6120219792b672b6b296927172306074706440316174439172a676b476946194917474ba64b9)) = box12107_14_gram30_run0 := by decide +kernel

private theorem box12107_14_gram30_run : box12107_14_gram18_right.bind (run row12107Orientation.signs 19 0x6120219792b672b6b296927172306074706440316174439172a676b476946194917474ba64b9) = box12107_14_gram30_run0 :=
  box12107_14_gram30_run0_eq

def box12107_14_gram30 : Tree 12 := .close 19 0x6120219792b672b6b296927172306074706440316174439172a676b476946194917474ba64b9
private theorem box12107_14_gram30_checked : box12107_14_gram30.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box12107_14_gram30_run (by decide +kernel)

def box12107_14_gram18 : Tree 12 := .split 1 0xb4a8 4 11 (-155410178661673) box12107_14_gram19 box12107_14_gram30
private theorem box12107_14_gram18_checked : box12107_14_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_14_gram18_run box12107_14_gram18_left_eq box12107_14_gram18_right_eq box12107_14_gram19_checked box12107_14_gram30_checked

def box12107_14_gram0 : Tree 12 := .split 22 0x92b6b2962130321092b6b2962130321092b6b2962130321092b6b2962130321092b6b29682b5b08343712130 4 8 (121023470286590) box12107_14_gram1 box12107_14_gram18
private theorem box12107_14_gram0_checked : box12107_14_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_14_start = true :=
  Tree.checkToFrom_split_eq box12107_14_gram0_run box12107_14_gram0_left_eq box12107_14_gram0_right_eq box12107_14_gram1_checked box12107_14_gram18_checked

def box12107_14 : CoherenceTree 12 := .box box12107_14_gram0

theorem box12107_14_checked : box12107_14.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12107_14_gram0)
    box12107_14_start_eq box12107_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
