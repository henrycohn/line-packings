module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11132_7_start : Option (Grid 12) := box11132_7_startRows.map Grid.ofRows
private theorem box11132_7_start_eq : (some (angleStart row11132Pattern row11132Cuts (206373934487043, 206743370393976))) = box11132_7_start := by decide +kernel

private def box11132_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_start.bind (run row11132Orientation.signs 2 0x74a982a4))).map Grid.toRows)
private def box11132_7_gram0_run0 : Option (Grid 12) := box11132_7_gram0_run0Rows.map Grid.ofRows
private theorem box11132_7_gram0_run0_eq : (box11132_7_start.bind (run row11132Orientation.signs 2 0x74a982a4)) = box11132_7_gram0_run0 := by decide +kernel

private theorem box11132_7_gram0_run : box11132_7_start.bind (run row11132Orientation.signs 2 0x74a982a4) = box11132_7_gram0_run0 :=
  box11132_7_gram0_run0_eq

private def box11132_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram0_run0 0 0 4 7 (-126379104998198) false).map Grid.toRows)
private def box11132_7_gram0_left : Option (Grid 12) := box11132_7_gram0_leftRows.map Grid.ofRows
private theorem box11132_7_gram0_left_eq : splitChild? row11132Orientation.signs box11132_7_gram0_run0 0 0 4 7 (-126379104998198) false = box11132_7_gram0_left := by decide +kernel

private def box11132_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram0_run0 0 0 4 7 (-126379104998198) true).map Grid.toRows)
private def box11132_7_gram0_right : Option (Grid 12) := box11132_7_gram0_rightRows.map Grid.ofRows
private theorem box11132_7_gram0_right_eq : splitChild? row11132Orientation.signs box11132_7_gram0_run0 0 0 4 7 (-126379104998198) true = box11132_7_gram0_right := by decide +kernel

private theorem box11132_7_gram1_run : box11132_7_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram0_left

private def box11132_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram0_left 0 0 3 4 (72100635424775) false).map Grid.toRows)
private def box11132_7_gram1_left : Option (Grid 12) := box11132_7_gram1_leftRows.map Grid.ofRows
private theorem box11132_7_gram1_left_eq : splitChild? row11132Orientation.signs box11132_7_gram0_left 0 0 3 4 (72100635424775) false = box11132_7_gram1_left := by decide +kernel

private def box11132_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram0_left 0 0 3 4 (72100635424775) true).map Grid.toRows)
private def box11132_7_gram1_right : Option (Grid 12) := box11132_7_gram1_rightRows.map Grid.ofRows
private theorem box11132_7_gram1_right_eq : splitChild? row11132Orientation.signs box11132_7_gram0_left 0 0 3 4 (72100635424775) true = box11132_7_gram1_right := by decide +kernel

private theorem box11132_7_gram2_run : box11132_7_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram1_left

private def box11132_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram1_left 0 0 4 7 (-166561237696087) false).map Grid.toRows)
private def box11132_7_gram2_left : Option (Grid 12) := box11132_7_gram2_leftRows.map Grid.ofRows
private theorem box11132_7_gram2_left_eq : splitChild? row11132Orientation.signs box11132_7_gram1_left 0 0 4 7 (-166561237696087) false = box11132_7_gram2_left := by decide +kernel

private def box11132_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram1_left 0 0 4 7 (-166561237696087) true).map Grid.toRows)
private def box11132_7_gram2_right : Option (Grid 12) := box11132_7_gram2_rightRows.map Grid.ofRows
private theorem box11132_7_gram2_right_eq : splitChild? row11132Orientation.signs box11132_7_gram1_left 0 0 4 7 (-166561237696087) true = box11132_7_gram2_right := by decide +kernel

private theorem box11132_7_gram3_run : box11132_7_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram2_left

private def box11132_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram2_left 0 0 3 4 (43134875408436) false).map Grid.toRows)
private def box11132_7_gram3_left : Option (Grid 12) := box11132_7_gram3_leftRows.map Grid.ofRows
private theorem box11132_7_gram3_left_eq : splitChild? row11132Orientation.signs box11132_7_gram2_left 0 0 3 4 (43134875408436) false = box11132_7_gram3_left := by decide +kernel

private def box11132_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram2_left 0 0 3 4 (43134875408436) true).map Grid.toRows)
private def box11132_7_gram3_right : Option (Grid 12) := box11132_7_gram3_rightRows.map Grid.ofRows
private theorem box11132_7_gram3_right_eq : splitChild? row11132Orientation.signs box11132_7_gram2_left 0 0 3 4 (43134875408436) true = box11132_7_gram3_right := by decide +kernel

private theorem box11132_7_gram4_run : box11132_7_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram3_left

private def box11132_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram3_left 0 0 4 7 (-186652304045032) false).map Grid.toRows)
private def box11132_7_gram4_left : Option (Grid 12) := box11132_7_gram4_leftRows.map Grid.ofRows
private theorem box11132_7_gram4_left_eq : splitChild? row11132Orientation.signs box11132_7_gram3_left 0 0 4 7 (-186652304045032) false = box11132_7_gram4_left := by decide +kernel

private def box11132_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram3_left 0 0 4 7 (-186652304045032) true).map Grid.toRows)
private def box11132_7_gram4_right : Option (Grid 12) := box11132_7_gram4_rightRows.map Grid.ofRows
private theorem box11132_7_gram4_right_eq : splitChild? row11132Orientation.signs box11132_7_gram3_left 0 0 4 7 (-186652304045032) true = box11132_7_gram4_right := by decide +kernel

private def box11132_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_7_gram5_run0 : Option (Grid 12) := box11132_7_gram5_run0Rows.map Grid.ofRows
private theorem box11132_7_gram5_run0_eq : (box11132_7_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_7_gram5_run0 := by decide +kernel

private theorem box11132_7_gram5_run : box11132_7_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_7_gram5_run0 :=
  box11132_7_gram5_run0_eq

def box11132_7_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_7_gram5_checked : box11132_7_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram5_run (by decide +kernel)

private def box11132_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram4_right.bind (run row11132Orientation.signs 4 0xa964a164a6749764))).map Grid.toRows)
private def box11132_7_gram6_run0 : Option (Grid 12) := box11132_7_gram6_run0Rows.map Grid.ofRows
private theorem box11132_7_gram6_run0_eq : (box11132_7_gram4_right.bind (run row11132Orientation.signs 4 0xa964a164a6749764)) = box11132_7_gram6_run0 := by decide +kernel

private theorem box11132_7_gram6_run : box11132_7_gram4_right.bind (run row11132Orientation.signs 4 0xa964a164a6749764) = box11132_7_gram6_run0 :=
  box11132_7_gram6_run0_eq

private def box11132_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram6_run0 0 0 3 4 (32140738440608) false).map Grid.toRows)
private def box11132_7_gram6_left : Option (Grid 12) := box11132_7_gram6_leftRows.map Grid.ofRows
private theorem box11132_7_gram6_left_eq : splitChild? row11132Orientation.signs box11132_7_gram6_run0 0 0 3 4 (32140738440608) false = box11132_7_gram6_left := by decide +kernel

private def box11132_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram6_run0 0 0 3 4 (32140738440608) true).map Grid.toRows)
private def box11132_7_gram6_right : Option (Grid 12) := box11132_7_gram6_rightRows.map Grid.ofRows
private theorem box11132_7_gram6_right_eq : splitChild? row11132Orientation.signs box11132_7_gram6_run0 0 0 3 4 (32140738440608) true = box11132_7_gram6_right := by decide +kernel

private def box11132_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram6_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_7_gram7_run0 : Option (Grid 12) := box11132_7_gram7_run0Rows.map Grid.ofRows
private theorem box11132_7_gram7_run0_eq : (box11132_7_gram6_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_7_gram7_run0 := by decide +kernel

private theorem box11132_7_gram7_run : box11132_7_gram6_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_7_gram7_run0 :=
  box11132_7_gram7_run0_eq

private def box11132_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram7_run0 0 0 4 7 (-176606770870560) false).map Grid.toRows)
private def box11132_7_gram7_left : Option (Grid 12) := box11132_7_gram7_leftRows.map Grid.ofRows
private theorem box11132_7_gram7_left_eq : splitChild? row11132Orientation.signs box11132_7_gram7_run0 0 0 4 7 (-176606770870560) false = box11132_7_gram7_left := by decide +kernel

private def box11132_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram7_run0 0 0 4 7 (-176606770870560) true).map Grid.toRows)
private def box11132_7_gram7_right : Option (Grid 12) := box11132_7_gram7_rightRows.map Grid.ofRows
private theorem box11132_7_gram7_right_eq : splitChild? row11132Orientation.signs box11132_7_gram7_run0 0 0 4 7 (-176606770870560) true = box11132_7_gram7_right := by decide +kernel

private def box11132_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram7_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_7_gram8_run0 : Option (Grid 12) := box11132_7_gram8_run0Rows.map Grid.ofRows
private theorem box11132_7_gram8_run0_eq : (box11132_7_gram7_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_7_gram8_run0 := by decide +kernel

private theorem box11132_7_gram8_run : box11132_7_gram7_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_7_gram8_run0 :=
  box11132_7_gram8_run0_eq

def box11132_7_gram8 : Tree 12 := .close 1 0x7041
private theorem box11132_7_gram8_checked : box11132_7_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram8_run (by decide +kernel)

private def box11132_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram7_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764))).map Grid.toRows)
private def box11132_7_gram9_run0 : Option (Grid 12) := box11132_7_gram9_run0Rows.map Grid.ofRows
private theorem box11132_7_gram9_run0_eq : (box11132_7_gram7_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764)) = box11132_7_gram9_run0 := by decide +kernel

private theorem box11132_7_gram9_run : box11132_7_gram7_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764) = box11132_7_gram9_run0 :=
  box11132_7_gram9_run0_eq

def box11132_7_gram9 : Tree 12 := .close 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764
private theorem box11132_7_gram9_checked : box11132_7_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram9_run (by decide +kernel)

def box11132_7_gram7 : Tree 12 := .split 1 0x8743 4 7 (-176606770870560) box11132_7_gram8 box11132_7_gram9
private theorem box11132_7_gram7_checked : box11132_7_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram7_run box11132_7_gram7_left_eq box11132_7_gram7_right_eq box11132_7_gram8_checked box11132_7_gram9_checked

private def box11132_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram6_right.bind (run row11132Orientation.signs 20 0x82a58573a253a2438243536265326571324084b998a751a75397a374937463745374874371434031))).map Grid.toRows)
private def box11132_7_gram10_run0 : Option (Grid 12) := box11132_7_gram10_run0Rows.map Grid.ofRows
private theorem box11132_7_gram10_run0_eq : (box11132_7_gram6_right.bind (run row11132Orientation.signs 20 0x82a58573a253a2438243536265326571324084b998a751a75397a374937463745374874371434031)) = box11132_7_gram10_run0 := by decide +kernel

private theorem box11132_7_gram10_run : box11132_7_gram6_right.bind (run row11132Orientation.signs 20 0x82a58573a253a2438243536265326571324084b998a751a75397a374937463745374874371434031) = box11132_7_gram10_run0 :=
  box11132_7_gram10_run0_eq

def box11132_7_gram10 : Tree 12 := .close 20 0x82a58573a253a2438243536265326571324084b998a751a75397a374937463745374874371434031
private theorem box11132_7_gram10_checked : box11132_7_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram10_run (by decide +kernel)

def box11132_7_gram6 : Tree 12 := .split 4 0xa964a164a6749764 3 4 (32140738440608) box11132_7_gram7 box11132_7_gram10
private theorem box11132_7_gram6_checked : box11132_7_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram6_run box11132_7_gram6_left_eq box11132_7_gram6_right_eq box11132_7_gram7_checked box11132_7_gram10_checked

def box11132_7_gram4 : Tree 12 := .split 0 0x0 4 7 (-186652304045032) box11132_7_gram5 box11132_7_gram6
private theorem box11132_7_gram4_checked : box11132_7_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram4_run box11132_7_gram4_left_eq box11132_7_gram4_right_eq box11132_7_gram5_checked box11132_7_gram6_checked

private def box11132_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_7_gram11_run0 : Option (Grid 12) := box11132_7_gram11_run0Rows.map Grid.ofRows
private theorem box11132_7_gram11_run0_eq : (box11132_7_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_7_gram11_run0 := by decide +kernel

private theorem box11132_7_gram11_run : box11132_7_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_7_gram11_run0 :=
  box11132_7_gram11_run0_eq

def box11132_7_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_7_gram11_checked : box11132_7_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram11_run (by decide +kernel)

def box11132_7_gram3 : Tree 12 := .split 0 0x0 3 4 (43134875408436) box11132_7_gram4 box11132_7_gram11
private theorem box11132_7_gram3_checked : box11132_7_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram3_run box11132_7_gram3_left_eq box11132_7_gram3_right_eq box11132_7_gram4_checked box11132_7_gram11_checked

private theorem box11132_7_gram12_run : box11132_7_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram2_right

private def box11132_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram2_right 0 0 3 4 (46623618448777) false).map Grid.toRows)
private def box11132_7_gram12_left : Option (Grid 12) := box11132_7_gram12_leftRows.map Grid.ofRows
private theorem box11132_7_gram12_left_eq : splitChild? row11132Orientation.signs box11132_7_gram2_right 0 0 3 4 (46623618448777) false = box11132_7_gram12_left := by decide +kernel

private def box11132_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram2_right 0 0 3 4 (46623618448777) true).map Grid.toRows)
private def box11132_7_gram12_right : Option (Grid 12) := box11132_7_gram12_rightRows.map Grid.ofRows
private theorem box11132_7_gram12_right_eq : splitChild? row11132Orientation.signs box11132_7_gram2_right 0 0 3 4 (46623618448777) true = box11132_7_gram12_right := by decide +kernel

private theorem box11132_7_gram13_run : box11132_7_gram12_left.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram12_left :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram12_left

private def box11132_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram12_left 0 0 4 7 (-146470171347143) false).map Grid.toRows)
private def box11132_7_gram13_left : Option (Grid 12) := box11132_7_gram13_leftRows.map Grid.ofRows
private theorem box11132_7_gram13_left_eq : splitChild? row11132Orientation.signs box11132_7_gram12_left 0 0 4 7 (-146470171347143) false = box11132_7_gram13_left := by decide +kernel

private def box11132_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram12_left 0 0 4 7 (-146470171347143) true).map Grid.toRows)
private def box11132_7_gram13_right : Option (Grid 12) := box11132_7_gram13_rightRows.map Grid.ofRows
private theorem box11132_7_gram13_right_eq : splitChild? row11132Orientation.signs box11132_7_gram12_left 0 0 4 7 (-146470171347143) true = box11132_7_gram13_right := by decide +kernel

private def box11132_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram13_left.bind (run row11132Orientation.signs 1 0x9384))).map Grid.toRows)
private def box11132_7_gram14_run0 : Option (Grid 12) := box11132_7_gram14_run0Rows.map Grid.ofRows
private theorem box11132_7_gram14_run0_eq : (box11132_7_gram13_left.bind (run row11132Orientation.signs 1 0x9384)) = box11132_7_gram14_run0 := by decide +kernel

private theorem box11132_7_gram14_run : box11132_7_gram13_left.bind (run row11132Orientation.signs 1 0x9384) = box11132_7_gram14_run0 :=
  box11132_7_gram14_run0_eq

private def box11132_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram14_run0 0 0 3 4 (33885109960778) false).map Grid.toRows)
private def box11132_7_gram14_left : Option (Grid 12) := box11132_7_gram14_leftRows.map Grid.ofRows
private theorem box11132_7_gram14_left_eq : splitChild? row11132Orientation.signs box11132_7_gram14_run0 0 0 3 4 (33885109960778) false = box11132_7_gram14_left := by decide +kernel

private def box11132_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram14_run0 0 0 3 4 (33885109960778) true).map Grid.toRows)
private def box11132_7_gram14_right : Option (Grid 12) := box11132_7_gram14_rightRows.map Grid.ofRows
private theorem box11132_7_gram14_right_eq : splitChild? row11132Orientation.signs box11132_7_gram14_run0 0 0 3 4 (33885109960778) true = box11132_7_gram14_right := by decide +kernel

private def box11132_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram14_left.bind (run row11132Orientation.signs 2 0x87439341))).map Grid.toRows)
private def box11132_7_gram15_run0 : Option (Grid 12) := box11132_7_gram15_run0Rows.map Grid.ofRows
private theorem box11132_7_gram15_run0_eq : (box11132_7_gram14_left.bind (run row11132Orientation.signs 2 0x87439341)) = box11132_7_gram15_run0 := by decide +kernel

private theorem box11132_7_gram15_run : box11132_7_gram14_left.bind (run row11132Orientation.signs 2 0x87439341) = box11132_7_gram15_run0 :=
  box11132_7_gram15_run0_eq

private def box11132_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram15_run0 0 0 4 7 (-156515704521615) false).map Grid.toRows)
private def box11132_7_gram15_left : Option (Grid 12) := box11132_7_gram15_leftRows.map Grid.ofRows
private theorem box11132_7_gram15_left_eq : splitChild? row11132Orientation.signs box11132_7_gram15_run0 0 0 4 7 (-156515704521615) false = box11132_7_gram15_left := by decide +kernel

private def box11132_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram15_run0 0 0 4 7 (-156515704521615) true).map Grid.toRows)
private def box11132_7_gram15_right : Option (Grid 12) := box11132_7_gram15_rightRows.map Grid.ofRows
private theorem box11132_7_gram15_right_eq : splitChild? row11132Orientation.signs box11132_7_gram15_run0 0 0 4 7 (-156515704521615) true = box11132_7_gram15_right := by decide +kernel

private def box11132_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram15_left.bind (run row11132Orientation.signs 11 0x43b993a7a38484b9b39898a7a964a674937497648743))).map Grid.toRows)
private def box11132_7_gram16_run0 : Option (Grid 12) := box11132_7_gram16_run0Rows.map Grid.ofRows
private theorem box11132_7_gram16_run0_eq : (box11132_7_gram15_left.bind (run row11132Orientation.signs 11 0x43b993a7a38484b9b39898a7a964a674937497648743)) = box11132_7_gram16_run0 := by decide +kernel

private theorem box11132_7_gram16_run : box11132_7_gram15_left.bind (run row11132Orientation.signs 11 0x43b993a7a38484b9b39898a7a964a674937497648743) = box11132_7_gram16_run0 :=
  box11132_7_gram16_run0_eq

def box11132_7_gram16 : Tree 12 := .close 11 0x43b993a7a38484b9b39898a7a964a674937497648743
private theorem box11132_7_gram16_checked : box11132_7_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram16_run (by decide +kernel)

private def box11132_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram15_right.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a387a964874384b998a7a974a6749764))).map Grid.toRows)
private def box11132_7_gram17_run0 : Option (Grid 12) := box11132_7_gram17_run0Rows.map Grid.ofRows
private theorem box11132_7_gram17_run0_eq : (box11132_7_gram15_right.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a387a964874384b998a7a974a6749764)) = box11132_7_gram17_run0 := by decide +kernel

private theorem box11132_7_gram17_run : box11132_7_gram15_right.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a387a964874384b998a7a974a6749764) = box11132_7_gram17_run0 :=
  box11132_7_gram17_run0_eq

def box11132_7_gram17 : Tree 12 := .close 12 0x43b9b39898a793a7a387a964874384b998a7a974a6749764
private theorem box11132_7_gram17_checked : box11132_7_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram17_run (by decide +kernel)

def box11132_7_gram15 : Tree 12 := .split 2 0x87439341 4 7 (-156515704521615) box11132_7_gram16 box11132_7_gram17
private theorem box11132_7_gram15_checked : box11132_7_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram15_run box11132_7_gram15_left_eq box11132_7_gram15_right_eq box11132_7_gram16_checked box11132_7_gram17_checked

private def box11132_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram14_right.bind (run row11132Orientation.signs 4 0x3240936487434031))).map Grid.toRows)
private def box11132_7_gram18_run0 : Option (Grid 12) := box11132_7_gram18_run0Rows.map Grid.ofRows
private theorem box11132_7_gram18_run0_eq : (box11132_7_gram14_right.bind (run row11132Orientation.signs 4 0x3240936487434031)) = box11132_7_gram18_run0 := by decide +kernel

private theorem box11132_7_gram18_run : box11132_7_gram14_right.bind (run row11132Orientation.signs 4 0x3240936487434031) = box11132_7_gram18_run0 :=
  box11132_7_gram18_run0_eq

private def box11132_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram18_run0 0 0 4 7 (-156515704521615) false).map Grid.toRows)
private def box11132_7_gram18_left : Option (Grid 12) := box11132_7_gram18_leftRows.map Grid.ofRows
private theorem box11132_7_gram18_left_eq : splitChild? row11132Orientation.signs box11132_7_gram18_run0 0 0 4 7 (-156515704521615) false = box11132_7_gram18_left := by decide +kernel

private def box11132_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram18_run0 0 0 4 7 (-156515704521615) true).map Grid.toRows)
private def box11132_7_gram18_right : Option (Grid 12) := box11132_7_gram18_rightRows.map Grid.ofRows
private theorem box11132_7_gram18_right_eq : splitChild? row11132Orientation.signs box11132_7_gram18_run0 0 0 4 7 (-156515704521615) true = box11132_7_gram18_right := by decide +kernel

private def box11132_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram18_left.bind (run row11132Orientation.signs 26 0x206440836082408280426042428084b998a782b56084a964b2438243804384b985a9b498b39898a786a7a974a674937497648743))).map Grid.toRows)
private def box11132_7_gram19_run0 : Option (Grid 12) := box11132_7_gram19_run0Rows.map Grid.ofRows
private theorem box11132_7_gram19_run0_eq : (box11132_7_gram18_left.bind (run row11132Orientation.signs 26 0x206440836082408280426042428084b998a782b56084a964b2438243804384b985a9b498b39898a786a7a974a674937497648743)) = box11132_7_gram19_run0 := by decide +kernel

private theorem box11132_7_gram19_run : box11132_7_gram18_left.bind (run row11132Orientation.signs 26 0x206440836082408280426042428084b998a782b56084a964b2438243804384b985a9b498b39898a786a7a974a674937497648743) = box11132_7_gram19_run0 :=
  box11132_7_gram19_run0_eq

def box11132_7_gram19 : Tree 12 := .close 26 0x206440836082408280426042428084b998a782b56084a964b2438243804384b985a9b498b39898a786a7a974a674937497648743
private theorem box11132_7_gram19_checked : box11132_7_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram19_run (by decide +kernel)

private def box11132_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram18_right.bind (run row11132Orientation.signs 5 0x84b998a7a964a6749764))).map Grid.toRows)
private def box11132_7_gram20_run0 : Option (Grid 12) := box11132_7_gram20_run0Rows.map Grid.ofRows
private theorem box11132_7_gram20_run0_eq : (box11132_7_gram18_right.bind (run row11132Orientation.signs 5 0x84b998a7a964a6749764)) = box11132_7_gram20_run0 := by decide +kernel

private theorem box11132_7_gram20_run : box11132_7_gram18_right.bind (run row11132Orientation.signs 5 0x84b998a7a964a6749764) = box11132_7_gram20_run0 :=
  box11132_7_gram20_run0_eq

def box11132_7_gram20 : Tree 12 := .close 5 0x84b998a7a964a6749764
private theorem box11132_7_gram20_checked : box11132_7_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram20_run (by decide +kernel)

def box11132_7_gram18 : Tree 12 := .split 4 0x3240936487434031 4 7 (-156515704521615) box11132_7_gram19 box11132_7_gram20
private theorem box11132_7_gram18_checked : box11132_7_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram18_run box11132_7_gram18_left_eq box11132_7_gram18_right_eq box11132_7_gram19_checked box11132_7_gram20_checked

def box11132_7_gram14 : Tree 12 := .split 1 0x9384 3 4 (33885109960778) box11132_7_gram15 box11132_7_gram18
private theorem box11132_7_gram14_checked : box11132_7_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram14_run box11132_7_gram14_left_eq box11132_7_gram14_right_eq box11132_7_gram15_checked box11132_7_gram18_checked

private def box11132_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram13_right.bind (run row11132Orientation.signs 6 0x82a5a296a964b254a6749764))).map Grid.toRows)
private def box11132_7_gram21_run0 : Option (Grid 12) := box11132_7_gram21_run0Rows.map Grid.ofRows
private theorem box11132_7_gram21_run0_eq : (box11132_7_gram13_right.bind (run row11132Orientation.signs 6 0x82a5a296a964b254a6749764)) = box11132_7_gram21_run0 := by decide +kernel

private theorem box11132_7_gram21_run : box11132_7_gram13_right.bind (run row11132Orientation.signs 6 0x82a5a296a964b254a6749764) = box11132_7_gram21_run0 :=
  box11132_7_gram21_run0_eq

private def box11132_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram21_run0 0 0 3 4 (33885109960778) false).map Grid.toRows)
private def box11132_7_gram21_left : Option (Grid 12) := box11132_7_gram21_leftRows.map Grid.ofRows
private theorem box11132_7_gram21_left_eq : splitChild? row11132Orientation.signs box11132_7_gram21_run0 0 0 3 4 (33885109960778) false = box11132_7_gram21_left := by decide +kernel

private def box11132_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram21_run0 0 0 3 4 (33885109960778) true).map Grid.toRows)
private def box11132_7_gram21_right : Option (Grid 12) := box11132_7_gram21_rightRows.map Grid.ofRows
private theorem box11132_7_gram21_right_eq : splitChild? row11132Orientation.signs box11132_7_gram21_run0 0 0 3 4 (33885109960778) true = box11132_7_gram21_right := by decide +kernel

private def box11132_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram21_left.bind (run row11132Orientation.signs 12 0x70637043604340314376637463a7a3877084874363414031))).map Grid.toRows)
private def box11132_7_gram22_run0 : Option (Grid 12) := box11132_7_gram22_run0Rows.map Grid.ofRows
private theorem box11132_7_gram22_run0_eq : (box11132_7_gram21_left.bind (run row11132Orientation.signs 12 0x70637043604340314376637463a7a3877084874363414031)) = box11132_7_gram22_run0 := by decide +kernel

private theorem box11132_7_gram22_run : box11132_7_gram21_left.bind (run row11132Orientation.signs 12 0x70637043604340314376637463a7a3877084874363414031) = box11132_7_gram22_run0 :=
  box11132_7_gram22_run0_eq

def box11132_7_gram22 : Tree 12 := .close 12 0x70637043604340314376637463a7a3877084874363414031
private theorem box11132_7_gram22_checked : box11132_7_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram22_run (by decide +kernel)

private def box11132_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram21_right.bind (run row11132Orientation.signs 11 0x84b9b48284b998a787438243324084b998a787434031))).map Grid.toRows)
private def box11132_7_gram23_run0 : Option (Grid 12) := box11132_7_gram23_run0Rows.map Grid.ofRows
private theorem box11132_7_gram23_run0_eq : (box11132_7_gram21_right.bind (run row11132Orientation.signs 11 0x84b9b48284b998a787438243324084b998a787434031)) = box11132_7_gram23_run0 := by decide +kernel

private theorem box11132_7_gram23_run : box11132_7_gram21_right.bind (run row11132Orientation.signs 11 0x84b9b48284b998a787438243324084b998a787434031) = box11132_7_gram23_run0 :=
  box11132_7_gram23_run0_eq

def box11132_7_gram23 : Tree 12 := .close 11 0x84b9b48284b998a787438243324084b998a787434031
private theorem box11132_7_gram23_checked : box11132_7_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram23_run (by decide +kernel)

def box11132_7_gram21 : Tree 12 := .split 6 0x82a5a296a964b254a6749764 3 4 (33885109960778) box11132_7_gram22 box11132_7_gram23
private theorem box11132_7_gram21_checked : box11132_7_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram21_run box11132_7_gram21_left_eq box11132_7_gram21_right_eq box11132_7_gram22_checked box11132_7_gram23_checked

def box11132_7_gram13 : Tree 12 := .split 0 0x0 4 7 (-146470171347143) box11132_7_gram14 box11132_7_gram21
private theorem box11132_7_gram13_checked : box11132_7_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram13_run box11132_7_gram13_left_eq box11132_7_gram13_right_eq box11132_7_gram14_checked box11132_7_gram21_checked

private def box11132_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram12_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_7_gram24_run0 : Option (Grid 12) := box11132_7_gram24_run0Rows.map Grid.ofRows
private theorem box11132_7_gram24_run0_eq : (box11132_7_gram12_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_7_gram24_run0 := by decide +kernel

private theorem box11132_7_gram24_run : box11132_7_gram12_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_7_gram24_run0 :=
  box11132_7_gram24_run0_eq

private def box11132_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram24_run0 0 0 4 7 (-146470171347143) false).map Grid.toRows)
private def box11132_7_gram24_left : Option (Grid 12) := box11132_7_gram24_leftRows.map Grid.ofRows
private theorem box11132_7_gram24_left_eq : splitChild? row11132Orientation.signs box11132_7_gram24_run0 0 0 4 7 (-146470171347143) false = box11132_7_gram24_left := by decide +kernel

private def box11132_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram24_run0 0 0 4 7 (-146470171347143) true).map Grid.toRows)
private def box11132_7_gram24_right : Option (Grid 12) := box11132_7_gram24_rightRows.map Grid.ofRows
private theorem box11132_7_gram24_right_eq : splitChild? row11132Orientation.signs box11132_7_gram24_run0 0 0 4 7 (-146470171347143) true = box11132_7_gram24_right := by decide +kernel

private def box11132_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram24_left.bind (run row11132Orientation.signs 11 0xb49863a784b985a998a7a964a364a674937497648743))).map Grid.toRows)
private def box11132_7_gram25_run0 : Option (Grid 12) := box11132_7_gram25_run0Rows.map Grid.ofRows
private theorem box11132_7_gram25_run0_eq : (box11132_7_gram24_left.bind (run row11132Orientation.signs 11 0xb49863a784b985a998a7a964a364a674937497648743)) = box11132_7_gram25_run0 := by decide +kernel

private theorem box11132_7_gram25_run : box11132_7_gram24_left.bind (run row11132Orientation.signs 11 0xb49863a784b985a998a7a964a364a674937497648743) = box11132_7_gram25_run0 :=
  box11132_7_gram25_run0_eq

private def box11132_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram25_run0 0 0 3 4 (59362126936776) false).map Grid.toRows)
private def box11132_7_gram25_left : Option (Grid 12) := box11132_7_gram25_leftRows.map Grid.ofRows
private theorem box11132_7_gram25_left_eq : splitChild? row11132Orientation.signs box11132_7_gram25_run0 0 0 3 4 (59362126936776) false = box11132_7_gram25_left := by decide +kernel

private def box11132_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram25_run0 0 0 3 4 (59362126936776) true).map Grid.toRows)
private def box11132_7_gram25_right : Option (Grid 12) := box11132_7_gram25_rightRows.map Grid.ofRows
private theorem box11132_7_gram25_right_eq : splitChild? row11132Orientation.signs box11132_7_gram25_run0 0 0 3 4 (59362126936776) true = box11132_7_gram25_right := by decide +kernel

private def box11132_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram25_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031))).map Grid.toRows)
private def box11132_7_gram26_run0 : Option (Grid 12) := box11132_7_gram26_run0Rows.map Grid.ofRows
private theorem box11132_7_gram26_run0_eq : (box11132_7_gram25_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031)) = box11132_7_gram26_run0 := by decide +kernel

private theorem box11132_7_gram26_run : box11132_7_gram25_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031) = box11132_7_gram26_run0 :=
  box11132_7_gram26_run0_eq

def box11132_7_gram26 : Tree 12 := .close 10 0x84b9b48282b5b24382403240b398936480434031
private theorem box11132_7_gram26_checked : box11132_7_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram26_run (by decide +kernel)

private def box11132_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram25_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_7_gram27_run0 : Option (Grid 12) := box11132_7_gram27_run0Rows.map Grid.ofRows
private theorem box11132_7_gram27_run0_eq : (box11132_7_gram25_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_7_gram27_run0 := by decide +kernel

private theorem box11132_7_gram27_run : box11132_7_gram25_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_7_gram27_run0 :=
  box11132_7_gram27_run0_eq

def box11132_7_gram27 : Tree 12 := .close 1 0x7043
private theorem box11132_7_gram27_checked : box11132_7_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram27_run (by decide +kernel)

def box11132_7_gram25 : Tree 12 := .split 11 0xb49863a784b985a998a7a964a364a674937497648743 3 4 (59362126936776) box11132_7_gram26 box11132_7_gram27
private theorem box11132_7_gram25_checked : box11132_7_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram25_run box11132_7_gram25_left_eq box11132_7_gram25_right_eq box11132_7_gram26_checked box11132_7_gram27_checked

private def box11132_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram24_right.bind (run row11132Orientation.signs 8 0x82a584b998a7a296a964b254a6749764))).map Grid.toRows)
private def box11132_7_gram28_run0 : Option (Grid 12) := box11132_7_gram28_run0Rows.map Grid.ofRows
private theorem box11132_7_gram28_run0_eq : (box11132_7_gram24_right.bind (run row11132Orientation.signs 8 0x82a584b998a7a296a964b254a6749764)) = box11132_7_gram28_run0 := by decide +kernel

private theorem box11132_7_gram28_run : box11132_7_gram24_right.bind (run row11132Orientation.signs 8 0x82a584b998a7a296a964b254a6749764) = box11132_7_gram28_run0 :=
  box11132_7_gram28_run0_eq

private def box11132_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram28_run0 0 0 3 4 (59362126936776) false).map Grid.toRows)
private def box11132_7_gram28_left : Option (Grid 12) := box11132_7_gram28_leftRows.map Grid.ofRows
private theorem box11132_7_gram28_left_eq : splitChild? row11132Orientation.signs box11132_7_gram28_run0 0 0 3 4 (59362126936776) false = box11132_7_gram28_left := by decide +kernel

private def box11132_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram28_run0 0 0 3 4 (59362126936776) true).map Grid.toRows)
private def box11132_7_gram28_right : Option (Grid 12) := box11132_7_gram28_rightRows.map Grid.ofRows
private theorem box11132_7_gram28_right_eq : splitChild? row11132Orientation.signs box11132_7_gram28_run0 0 0 3 4 (59362126936776) true = box11132_7_gram28_right := by decide +kernel

private def box11132_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram28_left.bind (run row11132Orientation.signs 5 0x84b9b482824080434031))).map Grid.toRows)
private def box11132_7_gram29_run0 : Option (Grid 12) := box11132_7_gram29_run0Rows.map Grid.ofRows
private theorem box11132_7_gram29_run0_eq : (box11132_7_gram28_left.bind (run row11132Orientation.signs 5 0x84b9b482824080434031)) = box11132_7_gram29_run0 := by decide +kernel

private theorem box11132_7_gram29_run : box11132_7_gram28_left.bind (run row11132Orientation.signs 5 0x84b9b482824080434031) = box11132_7_gram29_run0 :=
  box11132_7_gram29_run0_eq

def box11132_7_gram29 : Tree 12 := .close 5 0x84b9b482824080434031
private theorem box11132_7_gram29_checked : box11132_7_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram29_run (by decide +kernel)

private def box11132_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram28_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_7_gram30_run0 : Option (Grid 12) := box11132_7_gram30_run0Rows.map Grid.ofRows
private theorem box11132_7_gram30_run0_eq : (box11132_7_gram28_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_7_gram30_run0 := by decide +kernel

private theorem box11132_7_gram30_run : box11132_7_gram28_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_7_gram30_run0 :=
  box11132_7_gram30_run0_eq

def box11132_7_gram30 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_7_gram30_checked : box11132_7_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram30_run (by decide +kernel)

def box11132_7_gram28 : Tree 12 := .split 8 0x82a584b998a7a296a964b254a6749764 3 4 (59362126936776) box11132_7_gram29 box11132_7_gram30
private theorem box11132_7_gram28_checked : box11132_7_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram28_run box11132_7_gram28_left_eq box11132_7_gram28_right_eq box11132_7_gram29_checked box11132_7_gram30_checked

def box11132_7_gram24 : Tree 12 := .split 1 0x8743 4 7 (-146470171347143) box11132_7_gram25 box11132_7_gram28
private theorem box11132_7_gram24_checked : box11132_7_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram24_run box11132_7_gram24_left_eq box11132_7_gram24_right_eq box11132_7_gram25_checked box11132_7_gram28_checked

def box11132_7_gram12 : Tree 12 := .split 0 0x0 3 4 (46623618448777) box11132_7_gram13 box11132_7_gram24
private theorem box11132_7_gram12_checked : box11132_7_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram12_run box11132_7_gram12_left_eq box11132_7_gram12_right_eq box11132_7_gram13_checked box11132_7_gram24_checked

def box11132_7_gram2 : Tree 12 := .split 0 0x0 4 7 (-166561237696087) box11132_7_gram3 box11132_7_gram12
private theorem box11132_7_gram2_checked : box11132_7_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram2_run box11132_7_gram2_left_eq box11132_7_gram2_right_eq box11132_7_gram3_checked box11132_7_gram12_checked

private def box11132_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram1_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_7_gram31_run0 : Option (Grid 12) := box11132_7_gram31_run0Rows.map Grid.ofRows
private theorem box11132_7_gram31_run0_eq : (box11132_7_gram1_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_7_gram31_run0 := by decide +kernel

private theorem box11132_7_gram31_run : box11132_7_gram1_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_7_gram31_run0 :=
  box11132_7_gram31_run0_eq

private def box11132_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram31_run0 0 0 3 4 (93251401626028) false).map Grid.toRows)
private def box11132_7_gram31_left : Option (Grid 12) := box11132_7_gram31_leftRows.map Grid.ofRows
private theorem box11132_7_gram31_left_eq : splitChild? row11132Orientation.signs box11132_7_gram31_run0 0 0 3 4 (93251401626028) false = box11132_7_gram31_left := by decide +kernel

private def box11132_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram31_run0 0 0 3 4 (93251401626028) true).map Grid.toRows)
private def box11132_7_gram31_right : Option (Grid 12) := box11132_7_gram31_rightRows.map Grid.ofRows
private theorem box11132_7_gram31_right_eq : splitChild? row11132Orientation.signs box11132_7_gram31_run0 0 0 3 4 (93251401626028) true = box11132_7_gram31_right := by decide +kernel

private theorem box11132_7_gram32_run : box11132_7_gram31_left.bind (run row11132Orientation.signs 0 0x0) = box11132_7_gram31_left :=
  run_from_zero row11132Orientation.signs 0 box11132_7_gram31_left

private def box11132_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram31_left 0 0 4 7 (-140598298924522) false).map Grid.toRows)
private def box11132_7_gram32_left : Option (Grid 12) := box11132_7_gram32_leftRows.map Grid.ofRows
private theorem box11132_7_gram32_left_eq : splitChild? row11132Orientation.signs box11132_7_gram31_left 0 0 4 7 (-140598298924522) false = box11132_7_gram32_left := by decide +kernel

private def box11132_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram31_left 0 0 4 7 (-140598298924522) true).map Grid.toRows)
private def box11132_7_gram32_right : Option (Grid 12) := box11132_7_gram32_rightRows.map Grid.ofRows
private theorem box11132_7_gram32_right_eq : splitChild? row11132Orientation.signs box11132_7_gram31_left 0 0 4 7 (-140598298924522) true = box11132_7_gram32_right := by decide +kernel

private def box11132_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram32_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_7_gram33_run0 : Option (Grid 12) := box11132_7_gram33_run0Rows.map Grid.ofRows
private theorem box11132_7_gram33_run0_eq : (box11132_7_gram32_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_7_gram33_run0 := by decide +kernel

private theorem box11132_7_gram33_run : box11132_7_gram32_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_7_gram33_run0 :=
  box11132_7_gram33_run0_eq

def box11132_7_gram33 : Tree 12 := .close 1 0x7043
private theorem box11132_7_gram33_checked : box11132_7_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram33_run (by decide +kernel)

private def box11132_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram32_right.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a974a6749764))).map Grid.toRows)
private def box11132_7_gram34_run0 : Option (Grid 12) := box11132_7_gram34_run0Rows.map Grid.ofRows
private theorem box11132_7_gram34_run0_eq : (box11132_7_gram32_right.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a974a6749764)) = box11132_7_gram34_run0 := by decide +kernel

private theorem box11132_7_gram34_run : box11132_7_gram32_right.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a974a6749764) = box11132_7_gram34_run0 :=
  box11132_7_gram34_run0_eq

def box11132_7_gram34 : Tree 12 := .close 8 0x84b9986484b998a786a7a974a6749764
private theorem box11132_7_gram34_checked : box11132_7_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram34_run (by decide +kernel)

def box11132_7_gram32 : Tree 12 := .split 0 0x0 4 7 (-140598298924522) box11132_7_gram33 box11132_7_gram34
private theorem box11132_7_gram32_checked : box11132_7_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram32_run box11132_7_gram32_left_eq box11132_7_gram32_right_eq box11132_7_gram33_checked box11132_7_gram34_checked

private def box11132_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram31_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_7_gram35_run0 : Option (Grid 12) := box11132_7_gram35_run0Rows.map Grid.ofRows
private theorem box11132_7_gram35_run0_eq : (box11132_7_gram31_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_7_gram35_run0 := by decide +kernel

private theorem box11132_7_gram35_run : box11132_7_gram31_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_7_gram35_run0 :=
  box11132_7_gram35_run0_eq

def box11132_7_gram35 : Tree 12 := .close 1 0x7043
private theorem box11132_7_gram35_checked : box11132_7_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram35_run (by decide +kernel)

def box11132_7_gram31 : Tree 12 := .split 1 0x8743 3 4 (93251401626028) box11132_7_gram32 box11132_7_gram35
private theorem box11132_7_gram31_checked : box11132_7_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram31_run box11132_7_gram31_left_eq box11132_7_gram31_right_eq box11132_7_gram32_checked box11132_7_gram35_checked

def box11132_7_gram1 : Tree 12 := .split 0 0x0 3 4 (72100635424775) box11132_7_gram2 box11132_7_gram31
private theorem box11132_7_gram1_checked : box11132_7_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram1_run box11132_7_gram1_left_eq box11132_7_gram1_right_eq box11132_7_gram2_checked box11132_7_gram31_checked

private def box11132_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram0_right.bind (run row11132Orientation.signs 1 0x5476))).map Grid.toRows)
private def box11132_7_gram36_run0 : Option (Grid 12) := box11132_7_gram36_run0Rows.map Grid.ofRows
private theorem box11132_7_gram36_run0_eq : (box11132_7_gram0_right.bind (run row11132Orientation.signs 1 0x5476)) = box11132_7_gram36_run0 := by decide +kernel

private theorem box11132_7_gram36_run : box11132_7_gram0_right.bind (run row11132Orientation.signs 1 0x5476) = box11132_7_gram36_run0 :=
  box11132_7_gram36_run0_eq

private def box11132_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram36_run0 0 0 3 4 (79000367845583) false).map Grid.toRows)
private def box11132_7_gram36_left : Option (Grid 12) := box11132_7_gram36_leftRows.map Grid.ofRows
private theorem box11132_7_gram36_left_eq : splitChild? row11132Orientation.signs box11132_7_gram36_run0 0 0 3 4 (79000367845583) false = box11132_7_gram36_left := by decide +kernel

private def box11132_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram36_run0 0 0 3 4 (79000367845583) true).map Grid.toRows)
private def box11132_7_gram36_right : Option (Grid 12) := box11132_7_gram36_rightRows.map Grid.ofRows
private theorem box11132_7_gram36_right_eq : splitChild? row11132Orientation.signs box11132_7_gram36_run0 0 0 3 4 (79000367845583) true = box11132_7_gram36_right := by decide +kernel

private def box11132_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram36_left.bind (run row11132Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11132_7_gram37_run0 : Option (Grid 12) := box11132_7_gram37_run0Rows.map Grid.ofRows
private theorem box11132_7_gram37_run0_eq : (box11132_7_gram36_left.bind (run row11132Orientation.signs 2 0x32102140)) = box11132_7_gram37_run0 := by decide +kernel

private theorem box11132_7_gram37_run : box11132_7_gram36_left.bind (run row11132Orientation.signs 2 0x32102140) = box11132_7_gram37_run0 :=
  box11132_7_gram37_run0_eq

private def box11132_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram37_run0 0 0 4 7 (-86196972300309) false).map Grid.toRows)
private def box11132_7_gram37_left : Option (Grid 12) := box11132_7_gram37_leftRows.map Grid.ofRows
private theorem box11132_7_gram37_left_eq : splitChild? row11132Orientation.signs box11132_7_gram37_run0 0 0 4 7 (-86196972300309) false = box11132_7_gram37_left := by decide +kernel

private def box11132_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram37_run0 0 0 4 7 (-86196972300309) true).map Grid.toRows)
private def box11132_7_gram37_right : Option (Grid 12) := box11132_7_gram37_rightRows.map Grid.ofRows
private theorem box11132_7_gram37_right_eq : splitChild? row11132Orientation.signs box11132_7_gram37_run0 0 0 4 7 (-86196972300309) true = box11132_7_gram37_right := by decide +kernel

private def box11132_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram37_left.bind (run row11132Orientation.signs 1 0xa674))).map Grid.toRows)
private def box11132_7_gram38_run0 : Option (Grid 12) := box11132_7_gram38_run0Rows.map Grid.ofRows
private theorem box11132_7_gram38_run0_eq : (box11132_7_gram37_left.bind (run row11132Orientation.signs 1 0xa674)) = box11132_7_gram38_run0 := by decide +kernel

private theorem box11132_7_gram38_run : box11132_7_gram37_left.bind (run row11132Orientation.signs 1 0xa674) = box11132_7_gram38_run0 :=
  box11132_7_gram38_run0_eq

private def box11132_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram38_run0 0 0 3 4 (50073484659181) false).map Grid.toRows)
private def box11132_7_gram38_left : Option (Grid 12) := box11132_7_gram38_leftRows.map Grid.ofRows
private theorem box11132_7_gram38_left_eq : splitChild? row11132Orientation.signs box11132_7_gram38_run0 0 0 3 4 (50073484659181) false = box11132_7_gram38_left := by decide +kernel

private def box11132_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram38_run0 0 0 3 4 (50073484659181) true).map Grid.toRows)
private def box11132_7_gram38_right : Option (Grid 12) := box11132_7_gram38_rightRows.map Grid.ofRows
private theorem box11132_7_gram38_right_eq : splitChild? row11132Orientation.signs box11132_7_gram38_run0 0 0 3 4 (50073484659181) true = box11132_7_gram38_right := by decide +kernel

private def box11132_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram38_left.bind (run row11132Orientation.signs 25 0x63a7a3872176875454a2a276724332102176724372843240214082b5b254407393a75487a387938470849874857487434031))).map Grid.toRows)
private def box11132_7_gram39_run0 : Option (Grid 12) := box11132_7_gram39_run0Rows.map Grid.ofRows
private theorem box11132_7_gram39_run0_eq : (box11132_7_gram38_left.bind (run row11132Orientation.signs 25 0x63a7a3872176875454a2a276724332102176724372843240214082b5b254407393a75487a387938470849874857487434031)) = box11132_7_gram39_run0 := by decide +kernel

private theorem box11132_7_gram39_run : box11132_7_gram38_left.bind (run row11132Orientation.signs 25 0x63a7a3872176875454a2a276724332102176724372843240214082b5b254407393a75487a387938470849874857487434031) = box11132_7_gram39_run0 :=
  box11132_7_gram39_run0_eq

private def box11132_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram39_run0 0 0 4 7 (-106288038649254) false).map Grid.toRows)
private def box11132_7_gram39_left : Option (Grid 12) := box11132_7_gram39_leftRows.map Grid.ofRows
private theorem box11132_7_gram39_left_eq : splitChild? row11132Orientation.signs box11132_7_gram39_run0 0 0 4 7 (-106288038649254) false = box11132_7_gram39_left := by decide +kernel

private def box11132_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram39_run0 0 0 4 7 (-106288038649254) true).map Grid.toRows)
private def box11132_7_gram39_right : Option (Grid 12) := box11132_7_gram39_rightRows.map Grid.ofRows
private theorem box11132_7_gram39_right_eq : splitChild? row11132Orientation.signs box11132_7_gram39_run0 0 0 4 7 (-106288038649254) true = box11132_7_gram39_right := by decide +kernel

private def box11132_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram39_left.bind (run row11132Orientation.signs 23 0x312032a8217682b572a48574a374a364b2548243724354a232105487a27642762176a67463748754724321303210))).map Grid.toRows)
private def box11132_7_gram40_run0 : Option (Grid 12) := box11132_7_gram40_run0Rows.map Grid.ofRows
private theorem box11132_7_gram40_run0_eq : (box11132_7_gram39_left.bind (run row11132Orientation.signs 23 0x312032a8217682b572a48574a374a364b2548243724354a232105487a27642762176a67463748754724321303210)) = box11132_7_gram40_run0 := by decide +kernel

private theorem box11132_7_gram40_run : box11132_7_gram39_left.bind (run row11132Orientation.signs 23 0x312032a8217682b572a48574a374a364b2548243724354a232105487a27642762176a67463748754724321303210) = box11132_7_gram40_run0 :=
  box11132_7_gram40_run0_eq

def box11132_7_gram40 : Tree 12 := .close 23 0x312032a8217682b572a48574a374a364b2548243724354a232105487a27642762176a67463748754724321303210
private theorem box11132_7_gram40_checked : box11132_7_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram40_run (by decide +kernel)

private def box11132_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram39_right.bind (run row11132Orientation.signs 3 0x319493749174))).map Grid.toRows)
private def box11132_7_gram41_run0 : Option (Grid 12) := box11132_7_gram41_run0Rows.map Grid.ofRows
private theorem box11132_7_gram41_run0_eq : (box11132_7_gram39_right.bind (run row11132Orientation.signs 3 0x319493749174)) = box11132_7_gram41_run0 := by decide +kernel

private theorem box11132_7_gram41_run : box11132_7_gram39_right.bind (run row11132Orientation.signs 3 0x319493749174) = box11132_7_gram41_run0 :=
  box11132_7_gram41_run0_eq

def box11132_7_gram41 : Tree 12 := .close 3 0x319493749174
private theorem box11132_7_gram41_checked : box11132_7_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram41_run (by decide +kernel)

def box11132_7_gram39 : Tree 12 := .split 25 0x63a7a3872176875454a2a276724332102176724372843240214082b5b254407393a75487a387938470849874857487434031 4 7 (-106288038649254) box11132_7_gram40 box11132_7_gram41
private theorem box11132_7_gram39_checked : box11132_7_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram39_run box11132_7_gram39_left_eq box11132_7_gram39_right_eq box11132_7_gram40_checked box11132_7_gram41_checked

private def box11132_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram38_right.bind (run row11132Orientation.signs 5 0x70843240824381434031))).map Grid.toRows)
private def box11132_7_gram42_run0 : Option (Grid 12) := box11132_7_gram42_run0Rows.map Grid.ofRows
private theorem box11132_7_gram42_run0_eq : (box11132_7_gram38_right.bind (run row11132Orientation.signs 5 0x70843240824381434031)) = box11132_7_gram42_run0 := by decide +kernel

private theorem box11132_7_gram42_run : box11132_7_gram38_right.bind (run row11132Orientation.signs 5 0x70843240824381434031) = box11132_7_gram42_run0 :=
  box11132_7_gram42_run0_eq

private def box11132_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram42_run0 0 0 4 7 (-106288038649254) false).map Grid.toRows)
private def box11132_7_gram42_left : Option (Grid 12) := box11132_7_gram42_leftRows.map Grid.ofRows
private theorem box11132_7_gram42_left_eq : splitChild? row11132Orientation.signs box11132_7_gram42_run0 0 0 4 7 (-106288038649254) false = box11132_7_gram42_left := by decide +kernel

private def box11132_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram42_run0 0 0 4 7 (-106288038649254) true).map Grid.toRows)
private def box11132_7_gram42_right : Option (Grid 12) := box11132_7_gram42_rightRows.map Grid.ofRows
private theorem box11132_7_gram42_right_eq : splitChild? row11132Orientation.signs box11132_7_gram42_run0 0 0 4 7 (-106288038649254) true = box11132_7_gram42_right := by decide +kernel

private def box11132_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram42_left.bind (run row11132Orientation.signs 11 0x874082a57084804384b998a7a296a964a67497648740))).map Grid.toRows)
private def box11132_7_gram43_run0 : Option (Grid 12) := box11132_7_gram43_run0Rows.map Grid.ofRows
private theorem box11132_7_gram43_run0_eq : (box11132_7_gram42_left.bind (run row11132Orientation.signs 11 0x874082a57084804384b998a7a296a964a67497648740)) = box11132_7_gram43_run0 := by decide +kernel

private theorem box11132_7_gram43_run : box11132_7_gram42_left.bind (run row11132Orientation.signs 11 0x874082a57084804384b998a7a296a964a67497648740) = box11132_7_gram43_run0 :=
  box11132_7_gram43_run0_eq

private def box11132_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram43_run0 0 0 3 4 (64536926252382) false).map Grid.toRows)
private def box11132_7_gram43_left : Option (Grid 12) := box11132_7_gram43_leftRows.map Grid.ofRows
private theorem box11132_7_gram43_left_eq : splitChild? row11132Orientation.signs box11132_7_gram43_run0 0 0 3 4 (64536926252382) false = box11132_7_gram43_left := by decide +kernel

private def box11132_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram43_run0 0 0 3 4 (64536926252382) true).map Grid.toRows)
private def box11132_7_gram43_right : Option (Grid 12) := box11132_7_gram43_rightRows.map Grid.ofRows
private theorem box11132_7_gram43_right_eq : splitChild? row11132Orientation.signs box11132_7_gram43_run0 0 0 3 4 (64536926252382) true = box11132_7_gram43_right := by decide +kernel

private def box11132_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram43_left.bind (run row11132Orientation.signs 11 0x81748173874381437430713084b998a7874370434031))).map Grid.toRows)
private def box11132_7_gram44_run0 : Option (Grid 12) := box11132_7_gram44_run0Rows.map Grid.ofRows
private theorem box11132_7_gram44_run0_eq : (box11132_7_gram43_left.bind (run row11132Orientation.signs 11 0x81748173874381437430713084b998a7874370434031)) = box11132_7_gram44_run0 := by decide +kernel

private theorem box11132_7_gram44_run : box11132_7_gram43_left.bind (run row11132Orientation.signs 11 0x81748173874381437430713084b998a7874370434031) = box11132_7_gram44_run0 :=
  box11132_7_gram44_run0_eq

def box11132_7_gram44 : Tree 12 := .close 11 0x81748173874381437430713084b998a7874370434031
private theorem box11132_7_gram44_checked : box11132_7_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram44_run (by decide +kernel)

private def box11132_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram43_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_7_gram45_run0 : Option (Grid 12) := box11132_7_gram45_run0Rows.map Grid.ofRows
private theorem box11132_7_gram45_run0_eq : (box11132_7_gram43_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_7_gram45_run0 := by decide +kernel

private theorem box11132_7_gram45_run : box11132_7_gram43_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_7_gram45_run0 :=
  box11132_7_gram45_run0_eq

def box11132_7_gram45 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_7_gram45_checked : box11132_7_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram45_run (by decide +kernel)

def box11132_7_gram43 : Tree 12 := .split 11 0x874082a57084804384b998a7a296a964a67497648740 3 4 (64536926252382) box11132_7_gram44 box11132_7_gram45
private theorem box11132_7_gram43_checked : box11132_7_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram43_run box11132_7_gram43_left_eq box11132_7_gram43_right_eq box11132_7_gram44_checked box11132_7_gram45_checked

private def box11132_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram42_right.bind (run row11132Orientation.signs 18 0x7241218072408210217682a572a46194918470849874a274917481748073874372438740))).map Grid.toRows)
private def box11132_7_gram46_run0 : Option (Grid 12) := box11132_7_gram46_run0Rows.map Grid.ofRows
private theorem box11132_7_gram46_run0_eq : (box11132_7_gram42_right.bind (run row11132Orientation.signs 18 0x7241218072408210217682a572a46194918470849874a274917481748073874372438740)) = box11132_7_gram46_run0 := by decide +kernel

private theorem box11132_7_gram46_run : box11132_7_gram42_right.bind (run row11132Orientation.signs 18 0x7241218072408210217682a572a46194918470849874a274917481748073874372438740) = box11132_7_gram46_run0 :=
  box11132_7_gram46_run0_eq

def box11132_7_gram46 : Tree 12 := .close 18 0x7241218072408210217682a572a46194918470849874a274917481748073874372438740
private theorem box11132_7_gram46_checked : box11132_7_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram46_run (by decide +kernel)

def box11132_7_gram42 : Tree 12 := .split 5 0x70843240824381434031 4 7 (-106288038649254) box11132_7_gram43 box11132_7_gram46
private theorem box11132_7_gram42_checked : box11132_7_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram42_run box11132_7_gram42_left_eq box11132_7_gram42_right_eq box11132_7_gram43_checked box11132_7_gram46_checked

def box11132_7_gram38 : Tree 12 := .split 1 0xa674 3 4 (50073484659181) box11132_7_gram39 box11132_7_gram42
private theorem box11132_7_gram38_checked : box11132_7_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram38_run box11132_7_gram38_left_eq box11132_7_gram38_right_eq box11132_7_gram39_checked box11132_7_gram42_checked

private def box11132_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram37_right.bind (run row11132Orientation.signs 18 0x724172312130421032104087219687a46194918470849874927491748174726487548743))).map Grid.toRows)
private def box11132_7_gram47_run0 : Option (Grid 12) := box11132_7_gram47_run0Rows.map Grid.ofRows
private theorem box11132_7_gram47_run0_eq : (box11132_7_gram37_right.bind (run row11132Orientation.signs 18 0x724172312130421032104087219687a46194918470849874927491748174726487548743)) = box11132_7_gram47_run0 := by decide +kernel

private theorem box11132_7_gram47_run : box11132_7_gram37_right.bind (run row11132Orientation.signs 18 0x724172312130421032104087219687a46194918470849874927491748174726487548743) = box11132_7_gram47_run0 :=
  box11132_7_gram47_run0_eq

def box11132_7_gram47 : Tree 12 := .close 18 0x724172312130421032104087219687a46194918470849874927491748174726487548743
private theorem box11132_7_gram47_checked : box11132_7_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram47_run (by decide +kernel)

def box11132_7_gram37 : Tree 12 := .split 2 0x32102140 4 7 (-86196972300309) box11132_7_gram38 box11132_7_gram47
private theorem box11132_7_gram37_checked : box11132_7_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram37_run box11132_7_gram37_left_eq box11132_7_gram37_right_eq box11132_7_gram38_checked box11132_7_gram47_checked

private def box11132_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram36_right.bind (run row11132Orientation.signs 10 0x8143804340314310403143104031431084314031))).map Grid.toRows)
private def box11132_7_gram48_run0 : Option (Grid 12) := box11132_7_gram48_run0Rows.map Grid.ofRows
private theorem box11132_7_gram48_run0_eq : (box11132_7_gram36_right.bind (run row11132Orientation.signs 10 0x8143804340314310403143104031431084314031)) = box11132_7_gram48_run0 := by decide +kernel

private theorem box11132_7_gram48_run : box11132_7_gram36_right.bind (run row11132Orientation.signs 10 0x8143804340314310403143104031431084314031) = box11132_7_gram48_run0 :=
  box11132_7_gram48_run0_eq

private def box11132_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram48_run0 0 0 4 7 (-89050392055152) false).map Grid.toRows)
private def box11132_7_gram48_left : Option (Grid 12) := box11132_7_gram48_leftRows.map Grid.ofRows
private theorem box11132_7_gram48_left_eq : splitChild? row11132Orientation.signs box11132_7_gram48_run0 0 0 4 7 (-89050392055152) false = box11132_7_gram48_left := by decide +kernel

private def box11132_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram48_run0 0 0 4 7 (-89050392055152) true).map Grid.toRows)
private def box11132_7_gram48_right : Option (Grid 12) := box11132_7_gram48_rightRows.map Grid.ofRows
private theorem box11132_7_gram48_right_eq : splitChild? row11132Orientation.signs box11132_7_gram48_run0 0 0 4 7 (-89050392055152) true = box11132_7_gram48_right := by decide +kernel

private def box11132_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram48_left.bind (run row11132Orientation.signs 17 0x2130431070847261904142314031874032402130431021438043a042403132404310))).map Grid.toRows)
private def box11132_7_gram49_run0 : Option (Grid 12) := box11132_7_gram49_run0Rows.map Grid.ofRows
private theorem box11132_7_gram49_run0_eq : (box11132_7_gram48_left.bind (run row11132Orientation.signs 17 0x2130431070847261904142314031874032402130431021438043a042403132404310)) = box11132_7_gram49_run0 := by decide +kernel

private theorem box11132_7_gram49_run : box11132_7_gram48_left.bind (run row11132Orientation.signs 17 0x2130431070847261904142314031874032402130431021438043a042403132404310) = box11132_7_gram49_run0 :=
  box11132_7_gram49_run0_eq

private def box11132_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram49_run0 0 0 4 7 (-107714748526675) false).map Grid.toRows)
private def box11132_7_gram49_left : Option (Grid 12) := box11132_7_gram49_leftRows.map Grid.ofRows
private theorem box11132_7_gram49_left_eq : splitChild? row11132Orientation.signs box11132_7_gram49_run0 0 0 4 7 (-107714748526675) false = box11132_7_gram49_left := by decide +kernel

private def box11132_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_7_gram49_run0 0 0 4 7 (-107714748526675) true).map Grid.toRows)
private def box11132_7_gram49_right : Option (Grid 12) := box11132_7_gram49_rightRows.map Grid.ofRows
private theorem box11132_7_gram49_right_eq : splitChild? row11132Orientation.signs box11132_7_gram49_run0 0 0 4 7 (-107714748526675) true = box11132_7_gram49_right := by decide +kernel

private def box11132_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram49_left.bind (run row11132Orientation.signs 11 0x84b9b482824084b998a782a5a964a264a67497648743))).map Grid.toRows)
private def box11132_7_gram50_run0 : Option (Grid 12) := box11132_7_gram50_run0Rows.map Grid.ofRows
private theorem box11132_7_gram50_run0_eq : (box11132_7_gram49_left.bind (run row11132Orientation.signs 11 0x84b9b482824084b998a782a5a964a264a67497648743)) = box11132_7_gram50_run0 := by decide +kernel

private theorem box11132_7_gram50_run : box11132_7_gram49_left.bind (run row11132Orientation.signs 11 0x84b9b482824084b998a782a5a964a264a67497648743) = box11132_7_gram50_run0 :=
  box11132_7_gram50_run0_eq

def box11132_7_gram50 : Tree 12 := .close 11 0x84b9b482824084b998a782a5a964a264a67497648743
private theorem box11132_7_gram50_checked : box11132_7_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box11132_7_gram50_run (by decide +kernel)

private def box11132_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram49_right.bind (run row11132Orientation.signs 32 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964a264b254814354a2936253629062a3426342a142604298719271934198408740324065a754a7a197a276427660a47084a6749174a07490749764726487407240))).map Grid.toRows)
private def box11132_7_gram51_run0 : Option (Grid 12) := box11132_7_gram51_run0Rows.map Grid.ofRows
private theorem box11132_7_gram51_run0_eq : (box11132_7_gram49_right.bind (run row11132Orientation.signs 32 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964a264b254814354a2936253629062a3426342a142604298719271934198408740324065a754a7a197a276427660a47084a6749174a07490749764726487407240)) = box11132_7_gram51_run0 := by decide +kernel

private def box11132_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram51_run0.bind (run row11132Orientation.signs 32 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964))).map Grid.toRows)
private def box11132_7_gram51_run32 : Option (Grid 12) := box11132_7_gram51_run32Rows.map Grid.ofRows
private theorem box11132_7_gram51_run32_eq : (box11132_7_gram51_run0.bind (run row11132Orientation.signs 32 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964)) = box11132_7_gram51_run32 := by decide +kernel

private def box11132_7_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram51_run32.bind (run row11132Orientation.signs 1 0x81b6))).map Grid.toRows)
private def box11132_7_gram51_run64 : Option (Grid 12) := box11132_7_gram51_run64Rows.map Grid.ofRows
private theorem box11132_7_gram51_run64_eq : (box11132_7_gram51_run32.bind (run row11132Orientation.signs 1 0x81b6)) = box11132_7_gram51_run64 := by decide +kernel

private theorem box11132_7_gram51_run : box11132_7_gram49_right.bind (run row11132Orientation.signs 65 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964a264b254814354a2936253629062a3426342a142604298719271934198408740324065a754a7a197a276427660a47084a6749174a07490749764726487407240) = box11132_7_gram51_run64 :=
  run_from_eq row11132Orientation.signs 32 33 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964a264b254814354a2936253629062a3426342a142604298719271934198408740324065a754a7a197a276427660a47084a6749174a07490749764726487407240 box11132_7_gram51_run0_eq (run_from_eq row11132Orientation.signs 32 1 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964 box11132_7_gram51_run32_eq (box11132_7_gram51_run64_eq))

def box11132_7_gram51 : Tree 12 := .close 65 0x81b6b18686b561a4b694b194a18485748174b19354a2b48265328671847187409340824085b984b995b8b498b39898a786a753a782b561a4918495748574a174a964a264b254814354a2936253629062a3426342a142604298719271934198408740324065a754a7a197a276427660a47084a6749174a07490749764726487407240
private theorem box11132_7_gram51_checked : box11132_7_gram51.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram51_run (by decide +kernel)

def box11132_7_gram49 : Tree 12 := .split 17 0x2130431070847261904142314031874032402130431021438043a042403132404310 4 7 (-107714748526675) box11132_7_gram50 box11132_7_gram51
private theorem box11132_7_gram49_checked : box11132_7_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box11132_7_gram49_run box11132_7_gram49_left_eq box11132_7_gram49_right_eq box11132_7_gram50_checked box11132_7_gram51_checked

private def box11132_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_7_gram48_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310))).map Grid.toRows)
private def box11132_7_gram52_run0 : Option (Grid 12) := box11132_7_gram52_run0Rows.map Grid.ofRows
private theorem box11132_7_gram52_run0_eq : (box11132_7_gram48_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310)) = box11132_7_gram52_run0 := by decide +kernel

private theorem box11132_7_gram52_run : box11132_7_gram48_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310) = box11132_7_gram52_run0 :=
  box11132_7_gram52_run0_eq

def box11132_7_gram52 : Tree 12 := .close 6 0x817481437481847187404310
private theorem box11132_7_gram52_checked : box11132_7_gram52.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box11132_7_gram52_run (by decide +kernel)

def box11132_7_gram48 : Tree 12 := .split 10 0x8143804340314310403143104031431084314031 4 7 (-89050392055152) box11132_7_gram49 box11132_7_gram52
private theorem box11132_7_gram48_checked : box11132_7_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram48_run box11132_7_gram48_left_eq box11132_7_gram48_right_eq box11132_7_gram49_checked box11132_7_gram52_checked

def box11132_7_gram36 : Tree 12 := .split 1 0x5476 3 4 (79000367845583) box11132_7_gram37 box11132_7_gram48
private theorem box11132_7_gram36_checked : box11132_7_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_7_gram36_run box11132_7_gram36_left_eq box11132_7_gram36_right_eq box11132_7_gram37_checked box11132_7_gram48_checked

def box11132_7_gram0 : Tree 12 := .split 2 0x74a982a4 4 7 (-126379104998198) box11132_7_gram1 box11132_7_gram36
private theorem box11132_7_gram0_checked : box11132_7_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_7_start = true :=
  Tree.checkToFrom_split_eq box11132_7_gram0_run box11132_7_gram0_left_eq box11132_7_gram0_right_eq box11132_7_gram1_checked box11132_7_gram36_checked

def box11132_7 : CoherenceTree 12 := .box box11132_7_gram0

theorem box11132_7_checked : box11132_7.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11132_7_gram0)
    box11132_7_start_eq box11132_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
