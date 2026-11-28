module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11132_6_start : Option (Grid 12) := box11132_6_startRows.map Grid.ofRows
private theorem box11132_6_start_eq : (some (angleStart row11132Pattern row11132Cuts (206004498580110, 206373934487043))) = box11132_6_start := by decide +kernel

private def box11132_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_start.bind (run row11132Orientation.signs 2 0x82a4b384))).map Grid.toRows)
private def box11132_6_gram0_run0 : Option (Grid 12) := box11132_6_gram0_run0Rows.map Grid.ofRows
private theorem box11132_6_gram0_run0_eq : (box11132_6_start.bind (run row11132Orientation.signs 2 0x82a4b384)) = box11132_6_gram0_run0 := by decide +kernel

private theorem box11132_6_gram0_run : box11132_6_start.bind (run row11132Orientation.signs 2 0x82a4b384) = box11132_6_gram0_run0 :=
  box11132_6_gram0_run0_eq

private def box11132_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram0_run0 0 0 4 7 (-125815610414991) false).map Grid.toRows)
private def box11132_6_gram0_left : Option (Grid 12) := box11132_6_gram0_leftRows.map Grid.ofRows
private theorem box11132_6_gram0_left_eq : splitChild? row11132Orientation.signs box11132_6_gram0_run0 0 0 4 7 (-125815610414991) false = box11132_6_gram0_left := by decide +kernel

private def box11132_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram0_run0 0 0 4 7 (-125815610414991) true).map Grid.toRows)
private def box11132_6_gram0_right : Option (Grid 12) := box11132_6_gram0_rightRows.map Grid.ofRows
private theorem box11132_6_gram0_right_eq : splitChild? row11132Orientation.signs box11132_6_gram0_run0 0 0 4 7 (-125815610414991) true = box11132_6_gram0_right := by decide +kernel

private theorem box11132_6_gram1_run : box11132_6_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram0_left

private def box11132_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram0_left 0 0 3 4 (72035296594929) false).map Grid.toRows)
private def box11132_6_gram1_left : Option (Grid 12) := box11132_6_gram1_leftRows.map Grid.ofRows
private theorem box11132_6_gram1_left_eq : splitChild? row11132Orientation.signs box11132_6_gram0_left 0 0 3 4 (72035296594929) false = box11132_6_gram1_left := by decide +kernel

private def box11132_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram0_left 0 0 3 4 (72035296594929) true).map Grid.toRows)
private def box11132_6_gram1_right : Option (Grid 12) := box11132_6_gram1_rightRows.map Grid.ofRows
private theorem box11132_6_gram1_right_eq : splitChild? row11132Orientation.signs box11132_6_gram0_left 0 0 3 4 (72035296594929) true = box11132_6_gram1_right := by decide +kernel

private theorem box11132_6_gram2_run : box11132_6_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram1_left

private def box11132_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram1_left 0 0 4 7 (-166094772451017) false).map Grid.toRows)
private def box11132_6_gram2_left : Option (Grid 12) := box11132_6_gram2_leftRows.map Grid.ofRows
private theorem box11132_6_gram2_left_eq : splitChild? row11132Orientation.signs box11132_6_gram1_left 0 0 4 7 (-166094772451017) false = box11132_6_gram2_left := by decide +kernel

private def box11132_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram1_left 0 0 4 7 (-166094772451017) true).map Grid.toRows)
private def box11132_6_gram2_right : Option (Grid 12) := box11132_6_gram2_rightRows.map Grid.ofRows
private theorem box11132_6_gram2_right_eq : splitChild? row11132Orientation.signs box11132_6_gram1_left 0 0 4 7 (-166094772451017) true = box11132_6_gram2_right := by decide +kernel

private theorem box11132_6_gram3_run : box11132_6_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram2_left

private def box11132_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram2_left 0 0 3 4 (44945046489998) false).map Grid.toRows)
private def box11132_6_gram3_left : Option (Grid 12) := box11132_6_gram3_leftRows.map Grid.ofRows
private theorem box11132_6_gram3_left_eq : splitChild? row11132Orientation.signs box11132_6_gram2_left 0 0 3 4 (44945046489998) false = box11132_6_gram3_left := by decide +kernel

private def box11132_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram2_left 0 0 3 4 (44945046489998) true).map Grid.toRows)
private def box11132_6_gram3_right : Option (Grid 12) := box11132_6_gram3_rightRows.map Grid.ofRows
private theorem box11132_6_gram3_right_eq : splitChild? row11132Orientation.signs box11132_6_gram2_left 0 0 3 4 (44945046489998) true = box11132_6_gram3_right := by decide +kernel

private theorem box11132_6_gram4_run : box11132_6_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram3_left

private def box11132_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram3_left 0 0 4 7 (-186234353469030) false).map Grid.toRows)
private def box11132_6_gram4_left : Option (Grid 12) := box11132_6_gram4_leftRows.map Grid.ofRows
private theorem box11132_6_gram4_left_eq : splitChild? row11132Orientation.signs box11132_6_gram3_left 0 0 4 7 (-186234353469030) false = box11132_6_gram4_left := by decide +kernel

private def box11132_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram3_left 0 0 4 7 (-186234353469030) true).map Grid.toRows)
private def box11132_6_gram4_right : Option (Grid 12) := box11132_6_gram4_rightRows.map Grid.ofRows
private theorem box11132_6_gram4_right_eq : splitChild? row11132Orientation.signs box11132_6_gram3_left 0 0 4 7 (-186234353469030) true = box11132_6_gram4_right := by decide +kernel

private def box11132_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_6_gram5_run0 : Option (Grid 12) := box11132_6_gram5_run0Rows.map Grid.ofRows
private theorem box11132_6_gram5_run0_eq : (box11132_6_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_6_gram5_run0 := by decide +kernel

private theorem box11132_6_gram5_run : box11132_6_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_6_gram5_run0 :=
  box11132_6_gram5_run0_eq

def box11132_6_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_6_gram5_checked : box11132_6_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram5_run (by decide +kernel)

private def box11132_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram4_right.bind (run row11132Orientation.signs 6 0xa964a164a697a674a1749764))).map Grid.toRows)
private def box11132_6_gram6_run0 : Option (Grid 12) := box11132_6_gram6_run0Rows.map Grid.ofRows
private theorem box11132_6_gram6_run0_eq : (box11132_6_gram4_right.bind (run row11132Orientation.signs 6 0xa964a164a697a674a1749764)) = box11132_6_gram6_run0 := by decide +kernel

private theorem box11132_6_gram6_run : box11132_6_gram4_right.bind (run row11132Orientation.signs 6 0xa964a164a697a674a1749764) = box11132_6_gram6_run0 :=
  box11132_6_gram6_run0_eq

private def box11132_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram6_run0 0 0 3 4 (32504577287988) false).map Grid.toRows)
private def box11132_6_gram6_left : Option (Grid 12) := box11132_6_gram6_leftRows.map Grid.ofRows
private theorem box11132_6_gram6_left_eq : splitChild? row11132Orientation.signs box11132_6_gram6_run0 0 0 3 4 (32504577287988) false = box11132_6_gram6_left := by decide +kernel

private def box11132_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram6_run0 0 0 3 4 (32504577287988) true).map Grid.toRows)
private def box11132_6_gram6_right : Option (Grid 12) := box11132_6_gram6_rightRows.map Grid.ofRows
private theorem box11132_6_gram6_right_eq : splitChild? row11132Orientation.signs box11132_6_gram6_run0 0 0 3 4 (32504577287988) true = box11132_6_gram6_right := by decide +kernel

private def box11132_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram6_left.bind (run row11132Orientation.signs 2 0x87437143))).map Grid.toRows)
private def box11132_6_gram7_run0 : Option (Grid 12) := box11132_6_gram7_run0Rows.map Grid.ofRows
private theorem box11132_6_gram7_run0_eq : (box11132_6_gram6_left.bind (run row11132Orientation.signs 2 0x87437143)) = box11132_6_gram7_run0 := by decide +kernel

private theorem box11132_6_gram7_run : box11132_6_gram6_left.bind (run row11132Orientation.signs 2 0x87437143) = box11132_6_gram7_run0 :=
  box11132_6_gram7_run0_eq

private def box11132_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram7_run0 0 0 4 7 (-176164562960024) false).map Grid.toRows)
private def box11132_6_gram7_left : Option (Grid 12) := box11132_6_gram7_leftRows.map Grid.ofRows
private theorem box11132_6_gram7_left_eq : splitChild? row11132Orientation.signs box11132_6_gram7_run0 0 0 4 7 (-176164562960024) false = box11132_6_gram7_left := by decide +kernel

private def box11132_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram7_run0 0 0 4 7 (-176164562960024) true).map Grid.toRows)
private def box11132_6_gram7_right : Option (Grid 12) := box11132_6_gram7_rightRows.map Grid.ofRows
private theorem box11132_6_gram7_right_eq : splitChild? row11132Orientation.signs box11132_6_gram7_run0 0 0 4 7 (-176164562960024) true = box11132_6_gram7_right := by decide +kernel

private def box11132_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram7_left.bind (run row11132Orientation.signs 1 0x7641))).map Grid.toRows)
private def box11132_6_gram8_run0 : Option (Grid 12) := box11132_6_gram8_run0Rows.map Grid.ofRows
private theorem box11132_6_gram8_run0_eq : (box11132_6_gram7_left.bind (run row11132Orientation.signs 1 0x7641)) = box11132_6_gram8_run0 := by decide +kernel

private theorem box11132_6_gram8_run : box11132_6_gram7_left.bind (run row11132Orientation.signs 1 0x7641) = box11132_6_gram8_run0 :=
  box11132_6_gram8_run0_eq

def box11132_6_gram8 : Tree 12 := .close 1 0x7641
private theorem box11132_6_gram8_checked : box11132_6_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram8_run (by decide +kernel)

private def box11132_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram7_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764))).map Grid.toRows)
private def box11132_6_gram9_run0 : Option (Grid 12) := box11132_6_gram9_run0Rows.map Grid.ofRows
private theorem box11132_6_gram9_run0_eq : (box11132_6_gram7_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764)) = box11132_6_gram9_run0 := by decide +kernel

private theorem box11132_6_gram9_run : box11132_6_gram7_right.bind (run row11132Orientation.signs 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764) = box11132_6_gram9_run0 :=
  box11132_6_gram9_run0_eq

def box11132_6_gram9 : Tree 12 := .close 13 0x43b993a7b384a384b49384b9b39898a7a9649341a67493749764
private theorem box11132_6_gram9_checked : box11132_6_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram9_run (by decide +kernel)

def box11132_6_gram7 : Tree 12 := .split 2 0x87437143 4 7 (-176164562960024) box11132_6_gram8 box11132_6_gram9
private theorem box11132_6_gram7_checked : box11132_6_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram7_run box11132_6_gram7_left_eq box11132_6_gram7_right_eq box11132_6_gram8_checked box11132_6_gram9_checked

private def box11132_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram6_right.bind (run row11132Orientation.signs 32 0x21a5a27472645172728172614280218082b58573b243536265326571b498b39851a45374936482438143214380435432324084b998a75397937463745374874371434031))).map Grid.toRows)
private def box11132_6_gram10_run0 : Option (Grid 12) := box11132_6_gram10_run0Rows.map Grid.ofRows
private theorem box11132_6_gram10_run0_eq : (box11132_6_gram6_right.bind (run row11132Orientation.signs 32 0x21a5a27472645172728172614280218082b58573b243536265326571b498b39851a45374936482438143214380435432324084b998a75397937463745374874371434031)) = box11132_6_gram10_run0 := by decide +kernel

private def box11132_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram10_run0.bind (run row11132Orientation.signs 2 0x21a5a274))).map Grid.toRows)
private def box11132_6_gram10_run32 : Option (Grid 12) := box11132_6_gram10_run32Rows.map Grid.ofRows
private theorem box11132_6_gram10_run32_eq : (box11132_6_gram10_run0.bind (run row11132Orientation.signs 2 0x21a5a274)) = box11132_6_gram10_run32 := by decide +kernel

private theorem box11132_6_gram10_run : box11132_6_gram6_right.bind (run row11132Orientation.signs 34 0x21a5a27472645172728172614280218082b58573b243536265326571b498b39851a45374936482438143214380435432324084b998a75397937463745374874371434031) = box11132_6_gram10_run32 :=
  run_from_eq row11132Orientation.signs 32 2 0x21a5a27472645172728172614280218082b58573b243536265326571b498b39851a45374936482438143214380435432324084b998a75397937463745374874371434031 box11132_6_gram10_run0_eq (box11132_6_gram10_run32_eq)

def box11132_6_gram10 : Tree 12 := .close 34 0x21a5a27472645172728172614280218082b58573b243536265326571b498b39851a45374936482438143214380435432324084b998a75397937463745374874371434031
private theorem box11132_6_gram10_checked : box11132_6_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram10_run (by decide +kernel)

def box11132_6_gram6 : Tree 12 := .split 6 0xa964a164a697a674a1749764 3 4 (32504577287988) box11132_6_gram7 box11132_6_gram10
private theorem box11132_6_gram6_checked : box11132_6_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram6_run box11132_6_gram6_left_eq box11132_6_gram6_right_eq box11132_6_gram7_checked box11132_6_gram10_checked

def box11132_6_gram4 : Tree 12 := .split 0 0x0 4 7 (-186234353469030) box11132_6_gram5 box11132_6_gram6
private theorem box11132_6_gram4_checked : box11132_6_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram4_run box11132_6_gram4_left_eq box11132_6_gram4_right_eq box11132_6_gram5_checked box11132_6_gram6_checked

private def box11132_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_6_gram11_run0 : Option (Grid 12) := box11132_6_gram11_run0Rows.map Grid.ofRows
private theorem box11132_6_gram11_run0_eq : (box11132_6_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_6_gram11_run0 := by decide +kernel

private theorem box11132_6_gram11_run : box11132_6_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_6_gram11_run0 :=
  box11132_6_gram11_run0_eq

def box11132_6_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_6_gram11_checked : box11132_6_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram11_run (by decide +kernel)

def box11132_6_gram3 : Tree 12 := .split 0 0x0 3 4 (44945046489998) box11132_6_gram4 box11132_6_gram11
private theorem box11132_6_gram3_checked : box11132_6_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram3_run box11132_6_gram3_left_eq box11132_6_gram3_right_eq box11132_6_gram4_checked box11132_6_gram11_checked

private theorem box11132_6_gram12_run : box11132_6_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram2_right

private def box11132_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram2_right 0 0 3 4 (46049702340453) false).map Grid.toRows)
private def box11132_6_gram12_left : Option (Grid 12) := box11132_6_gram12_leftRows.map Grid.ofRows
private theorem box11132_6_gram12_left_eq : splitChild? row11132Orientation.signs box11132_6_gram2_right 0 0 3 4 (46049702340453) false = box11132_6_gram12_left := by decide +kernel

private def box11132_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram2_right 0 0 3 4 (46049702340453) true).map Grid.toRows)
private def box11132_6_gram12_right : Option (Grid 12) := box11132_6_gram12_rightRows.map Grid.ofRows
private theorem box11132_6_gram12_right_eq : splitChild? row11132Orientation.signs box11132_6_gram2_right 0 0 3 4 (46049702340453) true = box11132_6_gram12_right := by decide +kernel

private theorem box11132_6_gram13_run : box11132_6_gram12_left.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram12_left :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram12_left

private def box11132_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram12_left 0 0 4 7 (-145955191433004) false).map Grid.toRows)
private def box11132_6_gram13_left : Option (Grid 12) := box11132_6_gram13_leftRows.map Grid.ofRows
private theorem box11132_6_gram13_left_eq : splitChild? row11132Orientation.signs box11132_6_gram12_left 0 0 4 7 (-145955191433004) false = box11132_6_gram13_left := by decide +kernel

private def box11132_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram12_left 0 0 4 7 (-145955191433004) true).map Grid.toRows)
private def box11132_6_gram13_right : Option (Grid 12) := box11132_6_gram13_rightRows.map Grid.ofRows
private theorem box11132_6_gram13_right_eq : splitChild? row11132Orientation.signs box11132_6_gram12_left 0 0 4 7 (-145955191433004) true = box11132_6_gram13_right := by decide +kernel

private def box11132_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram13_left.bind (run row11132Orientation.signs 4 0xa964a67493749764))).map Grid.toRows)
private def box11132_6_gram14_run0 : Option (Grid 12) := box11132_6_gram14_run0Rows.map Grid.ofRows
private theorem box11132_6_gram14_run0_eq : (box11132_6_gram13_left.bind (run row11132Orientation.signs 4 0xa964a67493749764)) = box11132_6_gram14_run0 := by decide +kernel

private theorem box11132_6_gram14_run : box11132_6_gram13_left.bind (run row11132Orientation.signs 4 0xa964a67493749764) = box11132_6_gram14_run0 :=
  box11132_6_gram14_run0_eq

private def box11132_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram14_run0 0 0 3 4 (33056905213215) false).map Grid.toRows)
private def box11132_6_gram14_left : Option (Grid 12) := box11132_6_gram14_leftRows.map Grid.ofRows
private theorem box11132_6_gram14_left_eq : splitChild? row11132Orientation.signs box11132_6_gram14_run0 0 0 3 4 (33056905213215) false = box11132_6_gram14_left := by decide +kernel

private def box11132_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram14_run0 0 0 3 4 (33056905213215) true).map Grid.toRows)
private def box11132_6_gram14_right : Option (Grid 12) := box11132_6_gram14_rightRows.map Grid.ofRows
private theorem box11132_6_gram14_right_eq : splitChild? row11132Orientation.signs box11132_6_gram14_run0 0 0 3 4 (33056905213215) true = box11132_6_gram14_right := by decide +kernel

private def box11132_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram14_left.bind (run row11132Orientation.signs 4 0x84b998a787439341))).map Grid.toRows)
private def box11132_6_gram15_run0 : Option (Grid 12) := box11132_6_gram15_run0Rows.map Grid.ofRows
private theorem box11132_6_gram15_run0_eq : (box11132_6_gram14_left.bind (run row11132Orientation.signs 4 0x84b998a787439341)) = box11132_6_gram15_run0 := by decide +kernel

private theorem box11132_6_gram15_run : box11132_6_gram14_left.bind (run row11132Orientation.signs 4 0x84b998a787439341) = box11132_6_gram15_run0 :=
  box11132_6_gram15_run0_eq

private def box11132_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram15_run0 0 0 4 7 (-156024981942011) false).map Grid.toRows)
private def box11132_6_gram15_left : Option (Grid 12) := box11132_6_gram15_leftRows.map Grid.ofRows
private theorem box11132_6_gram15_left_eq : splitChild? row11132Orientation.signs box11132_6_gram15_run0 0 0 4 7 (-156024981942011) false = box11132_6_gram15_left := by decide +kernel

private def box11132_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram15_run0 0 0 4 7 (-156024981942011) true).map Grid.toRows)
private def box11132_6_gram15_right : Option (Grid 12) := box11132_6_gram15_rightRows.map Grid.ofRows
private theorem box11132_6_gram15_right_eq : splitChild? row11132Orientation.signs box11132_6_gram15_run0 0 0 4 7 (-156024981942011) true = box11132_6_gram15_right := by decide +kernel

private def box11132_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram15_left.bind (run row11132Orientation.signs 9 0x43b9b39893a7a38484b998a7a964a6749764))).map Grid.toRows)
private def box11132_6_gram16_run0 : Option (Grid 12) := box11132_6_gram16_run0Rows.map Grid.ofRows
private theorem box11132_6_gram16_run0_eq : (box11132_6_gram15_left.bind (run row11132Orientation.signs 9 0x43b9b39893a7a38484b998a7a964a6749764)) = box11132_6_gram16_run0 := by decide +kernel

private theorem box11132_6_gram16_run : box11132_6_gram15_left.bind (run row11132Orientation.signs 9 0x43b9b39893a7a38484b998a7a964a6749764) = box11132_6_gram16_run0 :=
  box11132_6_gram16_run0_eq

def box11132_6_gram16 : Tree 12 := .close 9 0x43b9b39893a7a38484b998a7a964a6749764
private theorem box11132_6_gram16_checked : box11132_6_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram16_run (by decide +kernel)

private def box11132_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram15_right.bind (run row11132Orientation.signs 27 0x61b8b197819791a698b4b694b194b184a18461848674b493b78387439143814384b9b7a9b39898a786a793a7a387a974a67497648743))).map Grid.toRows)
private def box11132_6_gram17_run0 : Option (Grid 12) := box11132_6_gram17_run0Rows.map Grid.ofRows
private theorem box11132_6_gram17_run0_eq : (box11132_6_gram15_right.bind (run row11132Orientation.signs 27 0x61b8b197819791a698b4b694b194b184a18461848674b493b78387439143814384b9b7a9b39898a786a793a7a387a974a67497648743)) = box11132_6_gram17_run0 := by decide +kernel

private theorem box11132_6_gram17_run : box11132_6_gram15_right.bind (run row11132Orientation.signs 27 0x61b8b197819791a698b4b694b194b184a18461848674b493b78387439143814384b9b7a9b39898a786a793a7a387a974a67497648743) = box11132_6_gram17_run0 :=
  box11132_6_gram17_run0_eq

def box11132_6_gram17 : Tree 12 := .close 27 0x61b8b197819791a698b4b694b194b184a18461848674b493b78387439143814384b9b7a9b39898a786a793a7a387a974a67497648743
private theorem box11132_6_gram17_checked : box11132_6_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram17_run (by decide +kernel)

def box11132_6_gram15 : Tree 12 := .split 4 0x84b998a787439341 4 7 (-156024981942011) box11132_6_gram16 box11132_6_gram17
private theorem box11132_6_gram15_checked : box11132_6_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram15_run box11132_6_gram15_left_eq box11132_6_gram15_right_eq box11132_6_gram16_checked box11132_6_gram17_checked

private def box11132_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram14_right.bind (run row11132Orientation.signs 8 0xa3849243324084b998a7936487434031))).map Grid.toRows)
private def box11132_6_gram18_run0 : Option (Grid 12) := box11132_6_gram18_run0Rows.map Grid.ofRows
private theorem box11132_6_gram18_run0_eq : (box11132_6_gram14_right.bind (run row11132Orientation.signs 8 0xa3849243324084b998a7936487434031)) = box11132_6_gram18_run0 := by decide +kernel

private theorem box11132_6_gram18_run : box11132_6_gram14_right.bind (run row11132Orientation.signs 8 0xa3849243324084b998a7936487434031) = box11132_6_gram18_run0 :=
  box11132_6_gram18_run0_eq

private def box11132_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram18_run0 0 0 4 7 (-156024981942011) false).map Grid.toRows)
private def box11132_6_gram18_left : Option (Grid 12) := box11132_6_gram18_leftRows.map Grid.ofRows
private theorem box11132_6_gram18_left_eq : splitChild? row11132Orientation.signs box11132_6_gram18_run0 0 0 4 7 (-156024981942011) false = box11132_6_gram18_left := by decide +kernel

private def box11132_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram18_run0 0 0 4 7 (-156024981942011) true).map Grid.toRows)
private def box11132_6_gram18_right : Option (Grid 12) := box11132_6_gram18_rightRows.map Grid.ofRows
private theorem box11132_6_gram18_right_eq : splitChild? row11132Orientation.signs box11132_6_gram18_run0 0 0 4 7 (-156024981942011) true = box11132_6_gram18_right := by decide +kernel

private def box11132_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram18_left.bind (run row11132Orientation.signs 17 0x82b992b898a782b5a964b243824384b985a9b498b39898a7a974a674937497648743))).map Grid.toRows)
private def box11132_6_gram19_run0 : Option (Grid 12) := box11132_6_gram19_run0Rows.map Grid.ofRows
private theorem box11132_6_gram19_run0_eq : (box11132_6_gram18_left.bind (run row11132Orientation.signs 17 0x82b992b898a782b5a964b243824384b985a9b498b39898a7a974a674937497648743)) = box11132_6_gram19_run0 := by decide +kernel

private theorem box11132_6_gram19_run : box11132_6_gram18_left.bind (run row11132Orientation.signs 17 0x82b992b898a782b5a964b243824384b985a9b498b39898a7a974a674937497648743) = box11132_6_gram19_run0 :=
  box11132_6_gram19_run0_eq

def box11132_6_gram19 : Tree 12 := .close 17 0x82b992b898a782b5a964b243824384b985a9b498b39898a7a974a674937497648743
private theorem box11132_6_gram19_checked : box11132_6_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram19_run (by decide +kernel)

private def box11132_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram18_right.bind (run row11132Orientation.signs 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764))).map Grid.toRows)
private def box11132_6_gram20_run0 : Option (Grid 12) := box11132_6_gram20_run0Rows.map Grid.ofRows
private theorem box11132_6_gram20_run0_eq : (box11132_6_gram18_right.bind (run row11132Orientation.signs 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764)) = box11132_6_gram20_run0 := by decide +kernel

private theorem box11132_6_gram20_run : box11132_6_gram18_right.bind (run row11132Orientation.signs 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764) = box11132_6_gram20_run0 :=
  box11132_6_gram20_run0_eq

def box11132_6_gram20 : Tree 12 := .close 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764
private theorem box11132_6_gram20_checked : box11132_6_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram20_run (by decide +kernel)

def box11132_6_gram18 : Tree 12 := .split 8 0xa3849243324084b998a7936487434031 4 7 (-156024981942011) box11132_6_gram19 box11132_6_gram20
private theorem box11132_6_gram18_checked : box11132_6_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram18_run box11132_6_gram18_left_eq box11132_6_gram18_right_eq box11132_6_gram19_checked box11132_6_gram20_checked

def box11132_6_gram14 : Tree 12 := .split 4 0xa964a67493749764 3 4 (33056905213215) box11132_6_gram15 box11132_6_gram18
private theorem box11132_6_gram14_checked : box11132_6_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram14_run box11132_6_gram14_left_eq box11132_6_gram14_right_eq box11132_6_gram15_checked box11132_6_gram18_checked

private def box11132_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram13_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764))).map Grid.toRows)
private def box11132_6_gram21_run0 : Option (Grid 12) := box11132_6_gram21_run0Rows.map Grid.ofRows
private theorem box11132_6_gram21_run0_eq : (box11132_6_gram13_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764)) = box11132_6_gram21_run0 := by decide +kernel

private theorem box11132_6_gram21_run : box11132_6_gram13_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764) = box11132_6_gram21_run0 :=
  box11132_6_gram21_run0_eq

private def box11132_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram21_run0 0 0 3 4 (33056905213215) false).map Grid.toRows)
private def box11132_6_gram21_left : Option (Grid 12) := box11132_6_gram21_leftRows.map Grid.ofRows
private theorem box11132_6_gram21_left_eq : splitChild? row11132Orientation.signs box11132_6_gram21_run0 0 0 3 4 (33056905213215) false = box11132_6_gram21_left := by decide +kernel

private def box11132_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram21_run0 0 0 3 4 (33056905213215) true).map Grid.toRows)
private def box11132_6_gram21_right : Option (Grid 12) := box11132_6_gram21_rightRows.map Grid.ofRows
private theorem box11132_6_gram21_right_eq : splitChild? row11132Orientation.signs box11132_6_gram21_run0 0 0 3 4 (33056905213215) true = box11132_6_gram21_right := by decide +kernel

private def box11132_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram21_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341))).map Grid.toRows)
private def box11132_6_gram22_run0 : Option (Grid 12) := box11132_6_gram22_run0Rows.map Grid.ofRows
private theorem box11132_6_gram22_run0_eq : (box11132_6_gram21_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341)) = box11132_6_gram22_run0 := by decide +kernel

private theorem box11132_6_gram22_run : box11132_6_gram21_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341) = box11132_6_gram22_run0 :=
  box11132_6_gram22_run0_eq

def box11132_6_gram22 : Tree 12 := .close 6 0x4376637463a7a38787436341
private theorem box11132_6_gram22_checked : box11132_6_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram22_run (by decide +kernel)

private def box11132_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram21_right.bind (run row11132Orientation.signs 23 0x43b993b8b398b3949864b48284b9b49898a786a793a7a387a384936487438243324084b993b898a7874386434031))).map Grid.toRows)
private def box11132_6_gram23_run0 : Option (Grid 12) := box11132_6_gram23_run0Rows.map Grid.ofRows
private theorem box11132_6_gram23_run0_eq : (box11132_6_gram21_right.bind (run row11132Orientation.signs 23 0x43b993b8b398b3949864b48284b9b49898a786a793a7a387a384936487438243324084b993b898a7874386434031)) = box11132_6_gram23_run0 := by decide +kernel

private theorem box11132_6_gram23_run : box11132_6_gram21_right.bind (run row11132Orientation.signs 23 0x43b993b8b398b3949864b48284b9b49898a786a793a7a387a384936487438243324084b993b898a7874386434031) = box11132_6_gram23_run0 :=
  box11132_6_gram23_run0_eq

def box11132_6_gram23 : Tree 12 := .close 23 0x43b993b8b398b3949864b48284b9b49898a786a793a7a387a384936487438243324084b993b898a7874386434031
private theorem box11132_6_gram23_checked : box11132_6_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram23_run (by decide +kernel)

def box11132_6_gram21 : Tree 12 := .split 5 0x82a5a296a964a6749764 3 4 (33056905213215) box11132_6_gram22 box11132_6_gram23
private theorem box11132_6_gram21_checked : box11132_6_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram21_run box11132_6_gram21_left_eq box11132_6_gram21_right_eq box11132_6_gram22_checked box11132_6_gram23_checked

def box11132_6_gram13 : Tree 12 := .split 0 0x0 4 7 (-145955191433004) box11132_6_gram14 box11132_6_gram21
private theorem box11132_6_gram13_checked : box11132_6_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram13_run box11132_6_gram13_left_eq box11132_6_gram13_right_eq box11132_6_gram14_checked box11132_6_gram21_checked

private def box11132_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram12_right.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_6_gram24_run0 : Option (Grid 12) := box11132_6_gram24_run0Rows.map Grid.ofRows
private theorem box11132_6_gram24_run0_eq : (box11132_6_gram12_right.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_6_gram24_run0 := by decide +kernel

private theorem box11132_6_gram24_run : box11132_6_gram12_right.bind (run row11132Orientation.signs 2 0x87434031) = box11132_6_gram24_run0 :=
  box11132_6_gram24_run0_eq

private def box11132_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram24_run0 0 0 4 7 (-145955191433004) false).map Grid.toRows)
private def box11132_6_gram24_left : Option (Grid 12) := box11132_6_gram24_leftRows.map Grid.ofRows
private theorem box11132_6_gram24_left_eq : splitChild? row11132Orientation.signs box11132_6_gram24_run0 0 0 4 7 (-145955191433004) false = box11132_6_gram24_left := by decide +kernel

private def box11132_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram24_run0 0 0 4 7 (-145955191433004) true).map Grid.toRows)
private def box11132_6_gram24_right : Option (Grid 12) := box11132_6_gram24_rightRows.map Grid.ofRows
private theorem box11132_6_gram24_right_eq : splitChild? row11132Orientation.signs box11132_6_gram24_run0 0 0 4 7 (-145955191433004) true = box11132_6_gram24_right := by decide +kernel

private def box11132_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram24_left.bind (run row11132Orientation.signs 7 0x84b998a7a964a674937497648743))).map Grid.toRows)
private def box11132_6_gram25_run0 : Option (Grid 12) := box11132_6_gram25_run0Rows.map Grid.ofRows
private theorem box11132_6_gram25_run0_eq : (box11132_6_gram24_left.bind (run row11132Orientation.signs 7 0x84b998a7a964a674937497648743)) = box11132_6_gram25_run0 := by decide +kernel

private theorem box11132_6_gram25_run : box11132_6_gram24_left.bind (run row11132Orientation.signs 7 0x84b998a7a964a674937497648743) = box11132_6_gram25_run0 :=
  box11132_6_gram25_run0_eq

private def box11132_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram25_run0 0 0 3 4 (59042499467691) false).map Grid.toRows)
private def box11132_6_gram25_left : Option (Grid 12) := box11132_6_gram25_leftRows.map Grid.ofRows
private theorem box11132_6_gram25_left_eq : splitChild? row11132Orientation.signs box11132_6_gram25_run0 0 0 3 4 (59042499467691) false = box11132_6_gram25_left := by decide +kernel

private def box11132_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram25_run0 0 0 3 4 (59042499467691) true).map Grid.toRows)
private def box11132_6_gram25_right : Option (Grid 12) := box11132_6_gram25_rightRows.map Grid.ofRows
private theorem box11132_6_gram25_right_eq : splitChild? row11132Orientation.signs box11132_6_gram25_run0 0 0 3 4 (59042499467691) true = box11132_6_gram25_right := by decide +kernel

private def box11132_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram25_left.bind (run row11132Orientation.signs 12 0x84b9b482824082b5b2438043324085a9b498b39893644031))).map Grid.toRows)
private def box11132_6_gram26_run0 : Option (Grid 12) := box11132_6_gram26_run0Rows.map Grid.ofRows
private theorem box11132_6_gram26_run0_eq : (box11132_6_gram25_left.bind (run row11132Orientation.signs 12 0x84b9b482824082b5b2438043324085a9b498b39893644031)) = box11132_6_gram26_run0 := by decide +kernel

private theorem box11132_6_gram26_run : box11132_6_gram25_left.bind (run row11132Orientation.signs 12 0x84b9b482824082b5b2438043324085a9b498b39893644031) = box11132_6_gram26_run0 :=
  box11132_6_gram26_run0_eq

def box11132_6_gram26 : Tree 12 := .close 12 0x84b9b482824082b5b2438043324085a9b498b39893644031
private theorem box11132_6_gram26_checked : box11132_6_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram26_run (by decide +kernel)

private def box11132_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram25_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_6_gram27_run0 : Option (Grid 12) := box11132_6_gram27_run0Rows.map Grid.ofRows
private theorem box11132_6_gram27_run0_eq : (box11132_6_gram25_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_6_gram27_run0 := by decide +kernel

private theorem box11132_6_gram27_run : box11132_6_gram25_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_6_gram27_run0 :=
  box11132_6_gram27_run0_eq

def box11132_6_gram27 : Tree 12 := .close 1 0x7043
private theorem box11132_6_gram27_checked : box11132_6_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram27_run (by decide +kernel)

def box11132_6_gram25 : Tree 12 := .split 7 0x84b998a7a964a674937497648743 3 4 (59042499467691) box11132_6_gram26 box11132_6_gram27
private theorem box11132_6_gram25_checked : box11132_6_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram25_run box11132_6_gram25_left_eq box11132_6_gram25_right_eq box11132_6_gram26_checked box11132_6_gram27_checked

private def box11132_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram24_right.bind (run row11132Orientation.signs 13 0x53a882a5a38484b985a998a7a296a964a364b25465a7a6749764))).map Grid.toRows)
private def box11132_6_gram28_run0 : Option (Grid 12) := box11132_6_gram28_run0Rows.map Grid.ofRows
private theorem box11132_6_gram28_run0_eq : (box11132_6_gram24_right.bind (run row11132Orientation.signs 13 0x53a882a5a38484b985a998a7a296a964a364b25465a7a6749764)) = box11132_6_gram28_run0 := by decide +kernel

private theorem box11132_6_gram28_run : box11132_6_gram24_right.bind (run row11132Orientation.signs 13 0x53a882a5a38484b985a998a7a296a964a364b25465a7a6749764) = box11132_6_gram28_run0 :=
  box11132_6_gram28_run0_eq

private def box11132_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram28_run0 0 0 3 4 (59042499467691) false).map Grid.toRows)
private def box11132_6_gram28_left : Option (Grid 12) := box11132_6_gram28_leftRows.map Grid.ofRows
private theorem box11132_6_gram28_left_eq : splitChild? row11132Orientation.signs box11132_6_gram28_run0 0 0 3 4 (59042499467691) false = box11132_6_gram28_left := by decide +kernel

private def box11132_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram28_run0 0 0 3 4 (59042499467691) true).map Grid.toRows)
private def box11132_6_gram28_right : Option (Grid 12) := box11132_6_gram28_rightRows.map Grid.ofRows
private theorem box11132_6_gram28_right_eq : splitChild? row11132Orientation.signs box11132_6_gram28_run0 0 0 3 4 (59042499467691) true = box11132_6_gram28_right := by decide +kernel

private def box11132_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram28_left.bind (run row11132Orientation.signs 4 0x84b9b48282408043))).map Grid.toRows)
private def box11132_6_gram29_run0 : Option (Grid 12) := box11132_6_gram29_run0Rows.map Grid.ofRows
private theorem box11132_6_gram29_run0_eq : (box11132_6_gram28_left.bind (run row11132Orientation.signs 4 0x84b9b48282408043)) = box11132_6_gram29_run0 := by decide +kernel

private theorem box11132_6_gram29_run : box11132_6_gram28_left.bind (run row11132Orientation.signs 4 0x84b9b48282408043) = box11132_6_gram29_run0 :=
  box11132_6_gram29_run0_eq

def box11132_6_gram29 : Tree 12 := .close 4 0x84b9b48282408043
private theorem box11132_6_gram29_checked : box11132_6_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram29_run (by decide +kernel)

private def box11132_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram28_right.bind (run row11132Orientation.signs 24 0x82b58573b243b48253628240324084b953a8b498b39898a763a7b384a3849384a3649364857387438043536240313240))).map Grid.toRows)
private def box11132_6_gram30_run0 : Option (Grid 12) := box11132_6_gram30_run0Rows.map Grid.ofRows
private theorem box11132_6_gram30_run0_eq : (box11132_6_gram28_right.bind (run row11132Orientation.signs 24 0x82b58573b243b48253628240324084b953a8b498b39898a763a7b384a3849384a3649364857387438043536240313240)) = box11132_6_gram30_run0 := by decide +kernel

private theorem box11132_6_gram30_run : box11132_6_gram28_right.bind (run row11132Orientation.signs 24 0x82b58573b243b48253628240324084b953a8b498b39898a763a7b384a3849384a3649364857387438043536240313240) = box11132_6_gram30_run0 :=
  box11132_6_gram30_run0_eq

def box11132_6_gram30 : Tree 12 := .close 24 0x82b58573b243b48253628240324084b953a8b498b39898a763a7b384a3849384a3649364857387438043536240313240
private theorem box11132_6_gram30_checked : box11132_6_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram30_run (by decide +kernel)

def box11132_6_gram28 : Tree 12 := .split 13 0x53a882a5a38484b985a998a7a296a964a364b25465a7a6749764 3 4 (59042499467691) box11132_6_gram29 box11132_6_gram30
private theorem box11132_6_gram28_checked : box11132_6_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram28_run box11132_6_gram28_left_eq box11132_6_gram28_right_eq box11132_6_gram29_checked box11132_6_gram30_checked

def box11132_6_gram24 : Tree 12 := .split 2 0x87434031 4 7 (-145955191433004) box11132_6_gram25 box11132_6_gram28
private theorem box11132_6_gram24_checked : box11132_6_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram24_run box11132_6_gram24_left_eq box11132_6_gram24_right_eq box11132_6_gram25_checked box11132_6_gram28_checked

def box11132_6_gram12 : Tree 12 := .split 0 0x0 3 4 (46049702340453) box11132_6_gram13 box11132_6_gram24
private theorem box11132_6_gram12_checked : box11132_6_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram12_run box11132_6_gram12_left_eq box11132_6_gram12_right_eq box11132_6_gram13_checked box11132_6_gram24_checked

def box11132_6_gram2 : Tree 12 := .split 0 0x0 4 7 (-166094772451017) box11132_6_gram3 box11132_6_gram12
private theorem box11132_6_gram2_checked : box11132_6_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram2_run box11132_6_gram2_left_eq box11132_6_gram2_right_eq box11132_6_gram3_checked box11132_6_gram12_checked

private def box11132_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram1_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_6_gram31_run0 : Option (Grid 12) := box11132_6_gram31_run0Rows.map Grid.ofRows
private theorem box11132_6_gram31_run0_eq : (box11132_6_gram1_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_6_gram31_run0 := by decide +kernel

private theorem box11132_6_gram31_run : box11132_6_gram1_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_6_gram31_run0 :=
  box11132_6_gram31_run0_eq

private def box11132_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram31_run0 0 0 3 4 (92577683125427) false).map Grid.toRows)
private def box11132_6_gram31_left : Option (Grid 12) := box11132_6_gram31_leftRows.map Grid.ofRows
private theorem box11132_6_gram31_left_eq : splitChild? row11132Orientation.signs box11132_6_gram31_run0 0 0 3 4 (92577683125427) false = box11132_6_gram31_left := by decide +kernel

private def box11132_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram31_run0 0 0 3 4 (92577683125427) true).map Grid.toRows)
private def box11132_6_gram31_right : Option (Grid 12) := box11132_6_gram31_rightRows.map Grid.ofRows
private theorem box11132_6_gram31_right_eq : splitChild? row11132Orientation.signs box11132_6_gram31_run0 0 0 3 4 (92577683125427) true = box11132_6_gram31_right := by decide +kernel

private theorem box11132_6_gram32_run : box11132_6_gram31_left.bind (run row11132Orientation.signs 0 0x0) = box11132_6_gram31_left :=
  run_from_zero row11132Orientation.signs 0 box11132_6_gram31_left

private def box11132_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram31_left 0 0 4 7 (-140500587666645) false).map Grid.toRows)
private def box11132_6_gram32_left : Option (Grid 12) := box11132_6_gram32_leftRows.map Grid.ofRows
private theorem box11132_6_gram32_left_eq : splitChild? row11132Orientation.signs box11132_6_gram31_left 0 0 4 7 (-140500587666645) false = box11132_6_gram32_left := by decide +kernel

private def box11132_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram31_left 0 0 4 7 (-140500587666645) true).map Grid.toRows)
private def box11132_6_gram32_right : Option (Grid 12) := box11132_6_gram32_rightRows.map Grid.ofRows
private theorem box11132_6_gram32_right_eq : splitChild? row11132Orientation.signs box11132_6_gram31_left 0 0 4 7 (-140500587666645) true = box11132_6_gram32_right := by decide +kernel

private def box11132_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram32_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_6_gram33_run0 : Option (Grid 12) := box11132_6_gram33_run0Rows.map Grid.ofRows
private theorem box11132_6_gram33_run0_eq : (box11132_6_gram32_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_6_gram33_run0 := by decide +kernel

private theorem box11132_6_gram33_run : box11132_6_gram32_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_6_gram33_run0 :=
  box11132_6_gram33_run0_eq

def box11132_6_gram33 : Tree 12 := .close 1 0x7043
private theorem box11132_6_gram33_checked : box11132_6_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram33_run (by decide +kernel)

private def box11132_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram32_right.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a974a6749764))).map Grid.toRows)
private def box11132_6_gram34_run0 : Option (Grid 12) := box11132_6_gram34_run0Rows.map Grid.ofRows
private theorem box11132_6_gram34_run0_eq : (box11132_6_gram32_right.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a974a6749764)) = box11132_6_gram34_run0 := by decide +kernel

private theorem box11132_6_gram34_run : box11132_6_gram32_right.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a974a6749764) = box11132_6_gram34_run0 :=
  box11132_6_gram34_run0_eq

def box11132_6_gram34 : Tree 12 := .close 8 0x84b9986484b998a786a7a974a6749764
private theorem box11132_6_gram34_checked : box11132_6_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram34_run (by decide +kernel)

def box11132_6_gram32 : Tree 12 := .split 0 0x0 4 7 (-140500587666645) box11132_6_gram33 box11132_6_gram34
private theorem box11132_6_gram32_checked : box11132_6_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram32_run box11132_6_gram32_left_eq box11132_6_gram32_right_eq box11132_6_gram33_checked box11132_6_gram34_checked

private def box11132_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram31_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_6_gram35_run0 : Option (Grid 12) := box11132_6_gram35_run0Rows.map Grid.ofRows
private theorem box11132_6_gram35_run0_eq : (box11132_6_gram31_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_6_gram35_run0 := by decide +kernel

private theorem box11132_6_gram35_run : box11132_6_gram31_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_6_gram35_run0 :=
  box11132_6_gram35_run0_eq

def box11132_6_gram35 : Tree 12 := .close 1 0x7043
private theorem box11132_6_gram35_checked : box11132_6_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram35_run (by decide +kernel)

def box11132_6_gram31 : Tree 12 := .split 1 0x8743 3 4 (92577683125427) box11132_6_gram32 box11132_6_gram35
private theorem box11132_6_gram31_checked : box11132_6_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram31_run box11132_6_gram31_left_eq box11132_6_gram31_right_eq box11132_6_gram32_checked box11132_6_gram35_checked

def box11132_6_gram1 : Tree 12 := .split 0 0x0 3 4 (72035296594929) box11132_6_gram2 box11132_6_gram31
private theorem box11132_6_gram1_checked : box11132_6_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram1_run box11132_6_gram1_left_eq box11132_6_gram1_right_eq box11132_6_gram2_checked box11132_6_gram31_checked

private def box11132_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_6_gram36_run0 : Option (Grid 12) := box11132_6_gram36_run0Rows.map Grid.ofRows
private theorem box11132_6_gram36_run0_eq : (box11132_6_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_6_gram36_run0 := by decide +kernel

private theorem box11132_6_gram36_run : box11132_6_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_6_gram36_run0 :=
  box11132_6_gram36_run0_eq

private def box11132_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram36_run0 0 0 3 4 (78566518680005) false).map Grid.toRows)
private def box11132_6_gram36_left : Option (Grid 12) := box11132_6_gram36_leftRows.map Grid.ofRows
private theorem box11132_6_gram36_left_eq : splitChild? row11132Orientation.signs box11132_6_gram36_run0 0 0 3 4 (78566518680005) false = box11132_6_gram36_left := by decide +kernel

private def box11132_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram36_run0 0 0 3 4 (78566518680005) true).map Grid.toRows)
private def box11132_6_gram36_right : Option (Grid 12) := box11132_6_gram36_rightRows.map Grid.ofRows
private theorem box11132_6_gram36_right_eq : splitChild? row11132Orientation.signs box11132_6_gram36_run0 0 0 3 4 (78566518680005) true = box11132_6_gram36_right := by decide +kernel

private def box11132_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram36_left.bind (run row11132Orientation.signs 2 0x32104031))).map Grid.toRows)
private def box11132_6_gram37_run0 : Option (Grid 12) := box11132_6_gram37_run0Rows.map Grid.ofRows
private theorem box11132_6_gram37_run0_eq : (box11132_6_gram36_left.bind (run row11132Orientation.signs 2 0x32104031)) = box11132_6_gram37_run0 := by decide +kernel

private theorem box11132_6_gram37_run : box11132_6_gram36_left.bind (run row11132Orientation.signs 2 0x32104031) = box11132_6_gram37_run0 :=
  box11132_6_gram37_run0_eq

private def box11132_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram37_run0 0 0 4 7 (-85536448378965) false).map Grid.toRows)
private def box11132_6_gram37_left : Option (Grid 12) := box11132_6_gram37_leftRows.map Grid.ofRows
private theorem box11132_6_gram37_left_eq : splitChild? row11132Orientation.signs box11132_6_gram37_run0 0 0 4 7 (-85536448378965) false = box11132_6_gram37_left := by decide +kernel

private def box11132_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram37_run0 0 0 4 7 (-85536448378965) true).map Grid.toRows)
private def box11132_6_gram37_right : Option (Grid 12) := box11132_6_gram37_rightRows.map Grid.ofRows
private theorem box11132_6_gram37_right_eq : splitChild? row11132Orientation.signs box11132_6_gram37_run0 0 0 4 7 (-85536448378965) true = box11132_6_gram37_right := by decide +kernel

private def box11132_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram37_left.bind (run row11132Orientation.signs 3 0xb25454a7a674))).map Grid.toRows)
private def box11132_6_gram38_run0 : Option (Grid 12) := box11132_6_gram38_run0Rows.map Grid.ofRows
private theorem box11132_6_gram38_run0_eq : (box11132_6_gram37_left.bind (run row11132Orientation.signs 3 0xb25454a7a674)) = box11132_6_gram38_run0 := by decide +kernel

private theorem box11132_6_gram38_run : box11132_6_gram37_left.bind (run row11132Orientation.signs 3 0xb25454a7a674) = box11132_6_gram38_run0 :=
  box11132_6_gram38_run0_eq

private def box11132_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram38_run0 0 0 3 4 (49315313382991) false).map Grid.toRows)
private def box11132_6_gram38_left : Option (Grid 12) := box11132_6_gram38_leftRows.map Grid.ofRows
private theorem box11132_6_gram38_left_eq : splitChild? row11132Orientation.signs box11132_6_gram38_run0 0 0 3 4 (49315313382991) false = box11132_6_gram38_left := by decide +kernel

private def box11132_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram38_run0 0 0 3 4 (49315313382991) true).map Grid.toRows)
private def box11132_6_gram38_right : Option (Grid 12) := box11132_6_gram38_rightRows.map Grid.ofRows
private theorem box11132_6_gram38_right_eq : splitChild? row11132Orientation.signs box11132_6_gram38_run0 0 0 3 4 (49315313382991) true = box11132_6_gram38_right := by decide +kernel

private def box11132_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram38_left.bind (run row11132Orientation.signs 32 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b2548073724354a2874272612180213032105487a276217682b585747243804387423240214082b57284b25440737043548782b57084857482748173874381434031))).map Grid.toRows)
private def box11132_6_gram39_run0 : Option (Grid 12) := box11132_6_gram39_run0Rows.map Grid.ofRows
private theorem box11132_6_gram39_run0_eq : (box11132_6_gram38_left.bind (run row11132Orientation.signs 32 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b2548073724354a2874272612180213032105487a276217682b585747243804387423240214082b57284b25440737043548782b57084857482748173874381434031)) = box11132_6_gram39_run0 := by decide +kernel

private def box11132_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram39_run0.bind (run row11132Orientation.signs 32 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b254))).map Grid.toRows)
private def box11132_6_gram39_run32 : Option (Grid 12) := box11132_6_gram39_run32Rows.map Grid.ofRows
private theorem box11132_6_gram39_run32_eq : (box11132_6_gram39_run0.bind (run row11132Orientation.signs 32 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b254)) = box11132_6_gram39_run32 := by decide +kernel

private def box11132_6_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram39_run32.bind (run row11132Orientation.signs 9 0x842121808120821084b998a7a96497647483))).map Grid.toRows)
private def box11132_6_gram39_run64 : Option (Grid 12) := box11132_6_gram39_run64Rows.map Grid.ofRows
private theorem box11132_6_gram39_run64_eq : (box11132_6_gram39_run32.bind (run row11132Orientation.signs 9 0x842121808120821084b998a7a96497647483)) = box11132_6_gram39_run64 := by decide +kernel

private theorem box11132_6_gram39_run : box11132_6_gram38_left.bind (run row11132Orientation.signs 73 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b2548073724354a2874272612180213032105487a276217682b585747243804387423240214082b57284b25440737043548782b57084857482748173874381434031) = box11132_6_gram39_run64 :=
  run_from_eq row11132Orientation.signs 32 41 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b2548073724354a2874272612180213032105487a276217682b585747243804387423240214082b57284b25440737043548782b57084857482748173874381434031 box11132_6_gram39_run0_eq (run_from_eq row11132Orientation.signs 32 9 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b254 box11132_6_gram39_run32_eq (box11132_6_gram39_run64_eq))

def box11132_6_gram39 : Tree 12 := .close 73 0x842121808120821084b998a7a9649764748342738073a643a382873272612180321063a7a387217682b58574b25480738243724354a28742a342813272612180821032105487a2764276217682b58574b2548073724354a2874272612180213032105487a276217682b585747243804387423240214082b57284b25440737043548782b57084857482748173874381434031
private theorem box11132_6_gram39_checked : box11132_6_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram39_run (by decide +kernel)

private def box11132_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram38_right.bind (run row11132Orientation.signs 6 0x708482403240214081434031))).map Grid.toRows)
private def box11132_6_gram40_run0 : Option (Grid 12) := box11132_6_gram40_run0Rows.map Grid.ofRows
private theorem box11132_6_gram40_run0_eq : (box11132_6_gram38_right.bind (run row11132Orientation.signs 6 0x708482403240214081434031)) = box11132_6_gram40_run0 := by decide +kernel

private theorem box11132_6_gram40_run : box11132_6_gram38_right.bind (run row11132Orientation.signs 6 0x708482403240214081434031) = box11132_6_gram40_run0 :=
  box11132_6_gram40_run0_eq

private def box11132_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram40_run0 0 0 4 7 (-105676029396978) false).map Grid.toRows)
private def box11132_6_gram40_left : Option (Grid 12) := box11132_6_gram40_leftRows.map Grid.ofRows
private theorem box11132_6_gram40_left_eq : splitChild? row11132Orientation.signs box11132_6_gram40_run0 0 0 4 7 (-105676029396978) false = box11132_6_gram40_left := by decide +kernel

private def box11132_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram40_run0 0 0 4 7 (-105676029396978) true).map Grid.toRows)
private def box11132_6_gram40_right : Option (Grid 12) := box11132_6_gram40_rightRows.map Grid.ofRows
private theorem box11132_6_gram40_right_eq : splitChild? row11132Orientation.signs box11132_6_gram40_run0 0 0 4 7 (-105676029396978) true = box11132_6_gram40_right := by decide +kernel

private def box11132_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram40_left.bind (run row11132Orientation.signs 9 0x708484b998a7a96482a5a674a27497648740))).map Grid.toRows)
private def box11132_6_gram41_run0 : Option (Grid 12) := box11132_6_gram41_run0Rows.map Grid.ofRows
private theorem box11132_6_gram41_run0_eq : (box11132_6_gram40_left.bind (run row11132Orientation.signs 9 0x708484b998a7a96482a5a674a27497648740)) = box11132_6_gram41_run0 := by decide +kernel

private theorem box11132_6_gram41_run : box11132_6_gram40_left.bind (run row11132Orientation.signs 9 0x708484b998a7a96482a5a674a27497648740) = box11132_6_gram41_run0 :=
  box11132_6_gram41_run0_eq

private def box11132_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram41_run0 0 0 3 4 (63940916031498) false).map Grid.toRows)
private def box11132_6_gram41_left : Option (Grid 12) := box11132_6_gram41_leftRows.map Grid.ofRows
private theorem box11132_6_gram41_left_eq : splitChild? row11132Orientation.signs box11132_6_gram41_run0 0 0 3 4 (63940916031498) false = box11132_6_gram41_left := by decide +kernel

private def box11132_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram41_run0 0 0 3 4 (63940916031498) true).map Grid.toRows)
private def box11132_6_gram41_right : Option (Grid 12) := box11132_6_gram41_rightRows.map Grid.ofRows
private theorem box11132_6_gram41_right_eq : splitChild? row11132Orientation.signs box11132_6_gram41_run0 0 0 3 4 (63940916031498) true = box11132_6_gram41_right := by decide +kernel

private def box11132_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram41_left.bind (run row11132Orientation.signs 6 0x714343717430713070434031))).map Grid.toRows)
private def box11132_6_gram42_run0 : Option (Grid 12) := box11132_6_gram42_run0Rows.map Grid.ofRows
private theorem box11132_6_gram42_run0_eq : (box11132_6_gram41_left.bind (run row11132Orientation.signs 6 0x714343717430713070434031)) = box11132_6_gram42_run0 := by decide +kernel

private theorem box11132_6_gram42_run : box11132_6_gram41_left.bind (run row11132Orientation.signs 6 0x714343717430713070434031) = box11132_6_gram42_run0 :=
  box11132_6_gram42_run0_eq

def box11132_6_gram42 : Tree 12 := .close 6 0x714343717430713070434031
private theorem box11132_6_gram42_checked : box11132_6_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram42_run (by decide +kernel)

private def box11132_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram41_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_6_gram43_run0 : Option (Grid 12) := box11132_6_gram43_run0Rows.map Grid.ofRows
private theorem box11132_6_gram43_run0_eq : (box11132_6_gram41_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_6_gram43_run0 := by decide +kernel

private theorem box11132_6_gram43_run : box11132_6_gram41_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_6_gram43_run0 :=
  box11132_6_gram43_run0_eq

def box11132_6_gram43 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_6_gram43_checked : box11132_6_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram43_run (by decide +kernel)

def box11132_6_gram41 : Tree 12 := .split 9 0x708484b998a7a96482a5a674a27497648740 3 4 (63940916031498) box11132_6_gram42 box11132_6_gram43
private theorem box11132_6_gram41_checked : box11132_6_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram41_run box11132_6_gram41_left_eq box11132_6_gram41_right_eq box11132_6_gram42_checked box11132_6_gram43_checked

private def box11132_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram40_right.bind (run row11132Orientation.signs 14 0x8120217682a5619491849874a2749174817497648073874372438740))).map Grid.toRows)
private def box11132_6_gram44_run0 : Option (Grid 12) := box11132_6_gram44_run0Rows.map Grid.ofRows
private theorem box11132_6_gram44_run0_eq : (box11132_6_gram40_right.bind (run row11132Orientation.signs 14 0x8120217682a5619491849874a2749174817497648073874372438740)) = box11132_6_gram44_run0 := by decide +kernel

private theorem box11132_6_gram44_run : box11132_6_gram40_right.bind (run row11132Orientation.signs 14 0x8120217682a5619491849874a2749174817497648073874372438740) = box11132_6_gram44_run0 :=
  box11132_6_gram44_run0_eq

def box11132_6_gram44 : Tree 12 := .close 14 0x8120217682a5619491849874a2749174817497648073874372438740
private theorem box11132_6_gram44_checked : box11132_6_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram44_run (by decide +kernel)

def box11132_6_gram40 : Tree 12 := .split 6 0x708482403240214081434031 4 7 (-105676029396978) box11132_6_gram41 box11132_6_gram44
private theorem box11132_6_gram40_checked : box11132_6_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram40_run box11132_6_gram40_left_eq box11132_6_gram40_right_eq box11132_6_gram41_checked box11132_6_gram44_checked

def box11132_6_gram38 : Tree 12 := .split 3 0xb25454a7a674 3 4 (49315313382991) box11132_6_gram39 box11132_6_gram40
private theorem box11132_6_gram38_checked : box11132_6_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram38_run box11132_6_gram38_left_eq box11132_6_gram38_right_eq box11132_6_gram39_checked box11132_6_gram40_checked

private def box11132_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram37_right.bind (run row11132Orientation.signs 15 0x421040872196427687a472a4619491847084987492749174817487548743))).map Grid.toRows)
private def box11132_6_gram45_run0 : Option (Grid 12) := box11132_6_gram45_run0Rows.map Grid.ofRows
private theorem box11132_6_gram45_run0_eq : (box11132_6_gram37_right.bind (run row11132Orientation.signs 15 0x421040872196427687a472a4619491847084987492749174817487548743)) = box11132_6_gram45_run0 := by decide +kernel

private theorem box11132_6_gram45_run : box11132_6_gram37_right.bind (run row11132Orientation.signs 15 0x421040872196427687a472a4619491847084987492749174817487548743) = box11132_6_gram45_run0 :=
  box11132_6_gram45_run0_eq

def box11132_6_gram45 : Tree 12 := .close 15 0x421040872196427687a472a4619491847084987492749174817487548743
private theorem box11132_6_gram45_checked : box11132_6_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram45_run (by decide +kernel)

def box11132_6_gram37 : Tree 12 := .split 2 0x32104031 4 7 (-85536448378965) box11132_6_gram38 box11132_6_gram45
private theorem box11132_6_gram37_checked : box11132_6_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram37_run box11132_6_gram37_left_eq box11132_6_gram37_right_eq box11132_6_gram38_checked box11132_6_gram45_checked

private def box11132_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram36_right.bind (run row11132Orientation.signs 24 0x904140313240431070849364748142314031874021304310403132404310726481434031431040314310b38484314031))).map Grid.toRows)
private def box11132_6_gram46_run0 : Option (Grid 12) := box11132_6_gram46_run0Rows.map Grid.ofRows
private theorem box11132_6_gram46_run0_eq : (box11132_6_gram36_right.bind (run row11132Orientation.signs 24 0x904140313240431070849364748142314031874021304310403132404310726481434031431040314310b38484314031)) = box11132_6_gram46_run0 := by decide +kernel

private theorem box11132_6_gram46_run : box11132_6_gram36_right.bind (run row11132Orientation.signs 24 0x904140313240431070849364748142314031874021304310403132404310726481434031431040314310b38484314031) = box11132_6_gram46_run0 :=
  box11132_6_gram46_run0_eq

private def box11132_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram46_run0 0 0 4 7 (-89709607786764) false).map Grid.toRows)
private def box11132_6_gram46_left : Option (Grid 12) := box11132_6_gram46_leftRows.map Grid.ofRows
private theorem box11132_6_gram46_left_eq : splitChild? row11132Orientation.signs box11132_6_gram46_run0 0 0 4 7 (-89709607786764) false = box11132_6_gram46_left := by decide +kernel

private def box11132_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram46_run0 0 0 4 7 (-89709607786764) true).map Grid.toRows)
private def box11132_6_gram46_right : Option (Grid 12) := box11132_6_gram46_rightRows.map Grid.ofRows
private theorem box11132_6_gram46_right_eq : splitChild? row11132Orientation.signs box11132_6_gram46_run0 0 0 4 7 (-89709607786764) true = box11132_6_gram46_right := by decide +kernel

private def box11132_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram46_left.bind (run row11132Orientation.signs 7 0xa96486438143804342312130a674))).map Grid.toRows)
private def box11132_6_gram47_run0 : Option (Grid 12) := box11132_6_gram47_run0Rows.map Grid.ofRows
private theorem box11132_6_gram47_run0_eq : (box11132_6_gram46_left.bind (run row11132Orientation.signs 7 0xa96486438143804342312130a674)) = box11132_6_gram47_run0 := by decide +kernel

private theorem box11132_6_gram47_run : box11132_6_gram46_left.bind (run row11132Orientation.signs 7 0xa96486438143804342312130a674) = box11132_6_gram47_run0 :=
  box11132_6_gram47_run0_eq

private def box11132_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram47_run0 0 0 4 7 (-107762609100878) false).map Grid.toRows)
private def box11132_6_gram47_left : Option (Grid 12) := box11132_6_gram47_leftRows.map Grid.ofRows
private theorem box11132_6_gram47_left_eq : splitChild? row11132Orientation.signs box11132_6_gram47_run0 0 0 4 7 (-107762609100878) false = box11132_6_gram47_left := by decide +kernel

private def box11132_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_6_gram47_run0 0 0 4 7 (-107762609100878) true).map Grid.toRows)
private def box11132_6_gram47_right : Option (Grid 12) := box11132_6_gram47_rightRows.map Grid.ofRows
private theorem box11132_6_gram47_right_eq : splitChild? row11132Orientation.signs box11132_6_gram47_run0 0 0 4 7 (-107762609100878) true = box11132_6_gram47_right := by decide +kernel

private def box11132_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram47_left.bind (run row11132Orientation.signs 32 0xb197b796b186b694b194b18491849864b7838143b482824084b9b498b39898a782a5a964a264b254984084b993b898a786a754a7a974a6749174907497648743))).map Grid.toRows)
private def box11132_6_gram48_run0 : Option (Grid 12) := box11132_6_gram48_run0Rows.map Grid.ofRows
private theorem box11132_6_gram48_run0_eq : (box11132_6_gram47_left.bind (run row11132Orientation.signs 32 0xb197b796b186b694b194b18491849864b7838143b482824084b9b498b39898a782a5a964a264b254984084b993b898a786a754a7a974a6749174907497648743)) = box11132_6_gram48_run0 := by decide +kernel

private theorem box11132_6_gram48_run : box11132_6_gram47_left.bind (run row11132Orientation.signs 32 0xb197b796b186b694b194b18491849864b7838143b482824084b9b498b39898a782a5a964a264b254984084b993b898a786a754a7a974a6749174907497648743) = box11132_6_gram48_run0 :=
  box11132_6_gram48_run0_eq

def box11132_6_gram48 : Tree 12 := .close 32 0xb197b796b186b694b194b18491849864b7838143b482824084b9b498b39898a782a5a964a264b254984084b993b898a786a754a7a974a6749174907497648743
private theorem box11132_6_gram48_checked : box11132_6_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box11132_6_gram48_run (by decide +kernel)

private def box11132_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram47_right.bind (run row11132Orientation.signs 13 0x84b9b48284718740824084b998a782a57084a274976472648740))).map Grid.toRows)
private def box11132_6_gram49_run0 : Option (Grid 12) := box11132_6_gram49_run0Rows.map Grid.ofRows
private theorem box11132_6_gram49_run0_eq : (box11132_6_gram47_right.bind (run row11132Orientation.signs 13 0x84b9b48284718740824084b998a782a57084a274976472648740)) = box11132_6_gram49_run0 := by decide +kernel

private theorem box11132_6_gram49_run : box11132_6_gram47_right.bind (run row11132Orientation.signs 13 0x84b9b48284718740824084b998a782a57084a274976472648740) = box11132_6_gram49_run0 :=
  box11132_6_gram49_run0_eq

def box11132_6_gram49 : Tree 12 := .close 13 0x84b9b48284718740824084b998a782a57084a274976472648740
private theorem box11132_6_gram49_checked : box11132_6_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram49_run (by decide +kernel)

def box11132_6_gram47 : Tree 12 := .split 7 0xa96486438143804342312130a674 4 7 (-107762609100878) box11132_6_gram48 box11132_6_gram49
private theorem box11132_6_gram47_checked : box11132_6_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box11132_6_gram47_run box11132_6_gram47_left_eq box11132_6_gram47_right_eq box11132_6_gram48_checked box11132_6_gram49_checked

private def box11132_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_6_gram46_right.bind (run row11132Orientation.signs 8 0x72644273746242717241724021304310))).map Grid.toRows)
private def box11132_6_gram50_run0 : Option (Grid 12) := box11132_6_gram50_run0Rows.map Grid.ofRows
private theorem box11132_6_gram50_run0_eq : (box11132_6_gram46_right.bind (run row11132Orientation.signs 8 0x72644273746242717241724021304310)) = box11132_6_gram50_run0 := by decide +kernel

private theorem box11132_6_gram50_run : box11132_6_gram46_right.bind (run row11132Orientation.signs 8 0x72644273746242717241724021304310) = box11132_6_gram50_run0 :=
  box11132_6_gram50_run0_eq

def box11132_6_gram50 : Tree 12 := .close 8 0x72644273746242717241724021304310
private theorem box11132_6_gram50_checked : box11132_6_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box11132_6_gram50_run (by decide +kernel)

def box11132_6_gram46 : Tree 12 := .split 24 0x904140313240431070849364748142314031874021304310403132404310726481434031431040314310b38484314031 4 7 (-89709607786764) box11132_6_gram47 box11132_6_gram50
private theorem box11132_6_gram46_checked : box11132_6_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram46_run box11132_6_gram46_left_eq box11132_6_gram46_right_eq box11132_6_gram47_checked box11132_6_gram50_checked

def box11132_6_gram36 : Tree 12 := .split 2 0x547672a4 3 4 (78566518680005) box11132_6_gram37 box11132_6_gram46
private theorem box11132_6_gram36_checked : box11132_6_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_6_gram36_run box11132_6_gram36_left_eq box11132_6_gram36_right_eq box11132_6_gram37_checked box11132_6_gram46_checked

def box11132_6_gram0 : Tree 12 := .split 2 0x82a4b384 4 7 (-125815610414991) box11132_6_gram1 box11132_6_gram36
private theorem box11132_6_gram0_checked : box11132_6_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_6_start = true :=
  Tree.checkToFrom_split_eq box11132_6_gram0_run box11132_6_gram0_left_eq box11132_6_gram0_right_eq box11132_6_gram1_checked box11132_6_gram36_checked

def box11132_6 : CoherenceTree 12 := .box box11132_6_gram0

theorem box11132_6_checked : box11132_6.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11132_6_gram0)
    box11132_6_start_eq box11132_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
