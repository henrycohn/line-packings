module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11132_3_start : Option (Grid 12) := box11132_3_startRows.map Grid.ofRows
private theorem box11132_3_start_eq : (some (angleStart row11132Pattern row11132Cuts (204896190859312, 205265626766245))) = box11132_3_start := by decide +kernel

private def box11132_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_start.bind (run row11132Orientation.signs 4 0x321074a982a4a342))).map Grid.toRows)
private def box11132_3_gram0_run0 : Option (Grid 12) := box11132_3_gram0_run0Rows.map Grid.ofRows
private theorem box11132_3_gram0_run0_eq : (box11132_3_start.bind (run row11132Orientation.signs 4 0x321074a982a4a342)) = box11132_3_gram0_run0 := by decide +kernel

private theorem box11132_3_gram0_run : box11132_3_start.bind (run row11132Orientation.signs 4 0x321074a982a4a342) = box11132_3_gram0_run0 :=
  box11132_3_gram0_run0_eq

private def box11132_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram0_run0 0 0 4 7 (-124132867808171) false).map Grid.toRows)
private def box11132_3_gram0_left : Option (Grid 12) := box11132_3_gram0_leftRows.map Grid.ofRows
private theorem box11132_3_gram0_left_eq : splitChild? row11132Orientation.signs box11132_3_gram0_run0 0 0 4 7 (-124132867808171) false = box11132_3_gram0_left := by decide +kernel

private def box11132_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram0_run0 0 0 4 7 (-124132867808171) true).map Grid.toRows)
private def box11132_3_gram0_right : Option (Grid 12) := box11132_3_gram0_rightRows.map Grid.ofRows
private theorem box11132_3_gram0_right_eq : splitChild? row11132Orientation.signs box11132_3_gram0_run0 0 0 4 7 (-124132867808171) true = box11132_3_gram0_right := by decide +kernel

private theorem box11132_3_gram1_run : box11132_3_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram0_left

private def box11132_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram0_left 0 0 3 4 (71781734487930) false).map Grid.toRows)
private def box11132_3_gram1_left : Option (Grid 12) := box11132_3_gram1_leftRows.map Grid.ofRows
private theorem box11132_3_gram1_left_eq : splitChild? row11132Orientation.signs box11132_3_gram0_left 0 0 3 4 (71781734487930) false = box11132_3_gram1_left := by decide +kernel

private def box11132_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram0_left 0 0 3 4 (71781734487930) true).map Grid.toRows)
private def box11132_3_gram1_right : Option (Grid 12) := box11132_3_gram1_rightRows.map Grid.ofRows
private theorem box11132_3_gram1_right_eq : splitChild? row11132Orientation.signs box11132_3_gram0_left 0 0 3 4 (71781734487930) true = box11132_3_gram1_right := by decide +kernel

private theorem box11132_3_gram2_run : box11132_3_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram1_left

private def box11132_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram1_left 0 0 4 7 (-164699247287208) false).map Grid.toRows)
private def box11132_3_gram2_left : Option (Grid 12) := box11132_3_gram2_leftRows.map Grid.ofRows
private theorem box11132_3_gram2_left_eq : splitChild? row11132Orientation.signs box11132_3_gram1_left 0 0 4 7 (-164699247287208) false = box11132_3_gram2_left := by decide +kernel

private def box11132_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram1_left 0 0 4 7 (-164699247287208) true).map Grid.toRows)
private def box11132_3_gram2_right : Option (Grid 12) := box11132_3_gram2_rightRows.map Grid.ofRows
private theorem box11132_3_gram2_right_eq : splitChild? row11132Orientation.signs box11132_3_gram1_left 0 0 4 7 (-164699247287208) true = box11132_3_gram2_right := by decide +kernel

private theorem box11132_3_gram3_run : box11132_3_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram2_left

private def box11132_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram2_left 0 0 3 4 (44304999822286) false).map Grid.toRows)
private def box11132_3_gram3_left : Option (Grid 12) := box11132_3_gram3_leftRows.map Grid.ofRows
private theorem box11132_3_gram3_left_eq : splitChild? row11132Orientation.signs box11132_3_gram2_left 0 0 3 4 (44304999822286) false = box11132_3_gram3_left := by decide +kernel

private def box11132_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram2_left 0 0 3 4 (44304999822286) true).map Grid.toRows)
private def box11132_3_gram3_right : Option (Grid 12) := box11132_3_gram3_rightRows.map Grid.ofRows
private theorem box11132_3_gram3_right_eq : splitChild? row11132Orientation.signs box11132_3_gram2_left 0 0 3 4 (44304999822286) true = box11132_3_gram3_right := by decide +kernel

private theorem box11132_3_gram4_run : box11132_3_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram3_left

private def box11132_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram3_left 0 0 4 7 (-184982437026727) false).map Grid.toRows)
private def box11132_3_gram4_left : Option (Grid 12) := box11132_3_gram4_leftRows.map Grid.ofRows
private theorem box11132_3_gram4_left_eq : splitChild? row11132Orientation.signs box11132_3_gram3_left 0 0 4 7 (-184982437026727) false = box11132_3_gram4_left := by decide +kernel

private def box11132_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram3_left 0 0 4 7 (-184982437026727) true).map Grid.toRows)
private def box11132_3_gram4_right : Option (Grid 12) := box11132_3_gram4_rightRows.map Grid.ofRows
private theorem box11132_3_gram4_right_eq : splitChild? row11132Orientation.signs box11132_3_gram3_left 0 0 4 7 (-184982437026727) true = box11132_3_gram4_right := by decide +kernel

private def box11132_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_3_gram5_run0 : Option (Grid 12) := box11132_3_gram5_run0Rows.map Grid.ofRows
private theorem box11132_3_gram5_run0_eq : (box11132_3_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_3_gram5_run0 := by decide +kernel

private theorem box11132_3_gram5_run : box11132_3_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_3_gram5_run0 :=
  box11132_3_gram5_run0_eq

def box11132_3_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_3_gram5_checked : box11132_3_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram5_run (by decide +kernel)

private def box11132_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram4_right.bind (run row11132Orientation.signs 4 0xa964a697a6749764))).map Grid.toRows)
private def box11132_3_gram6_run0 : Option (Grid 12) := box11132_3_gram6_run0Rows.map Grid.ofRows
private theorem box11132_3_gram6_run0_eq : (box11132_3_gram4_right.bind (run row11132Orientation.signs 4 0xa964a697a6749764)) = box11132_3_gram6_run0 := by decide +kernel

private theorem box11132_3_gram6_run : box11132_3_gram4_right.bind (run row11132Orientation.signs 4 0xa964a697a6749764) = box11132_3_gram6_run0 :=
  box11132_3_gram6_run0_eq

private def box11132_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram6_run0 0 0 3 4 (30566632489464) false).map Grid.toRows)
private def box11132_3_gram6_left : Option (Grid 12) := box11132_3_gram6_leftRows.map Grid.ofRows
private theorem box11132_3_gram6_left_eq : splitChild? row11132Orientation.signs box11132_3_gram6_run0 0 0 3 4 (30566632489464) false = box11132_3_gram6_left := by decide +kernel

private def box11132_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram6_run0 0 0 3 4 (30566632489464) true).map Grid.toRows)
private def box11132_3_gram6_right : Option (Grid 12) := box11132_3_gram6_rightRows.map Grid.ofRows
private theorem box11132_3_gram6_right_eq : splitChild? row11132Orientation.signs box11132_3_gram6_run0 0 0 3 4 (30566632489464) true = box11132_3_gram6_right := by decide +kernel

private def box11132_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram6_left.bind (run row11132Orientation.signs 6 0x324084b998a7874393414031))).map Grid.toRows)
private def box11132_3_gram7_run0 : Option (Grid 12) := box11132_3_gram7_run0Rows.map Grid.ofRows
private theorem box11132_3_gram7_run0_eq : (box11132_3_gram6_left.bind (run row11132Orientation.signs 6 0x324084b998a7874393414031)) = box11132_3_gram7_run0 := by decide +kernel

private theorem box11132_3_gram7_run : box11132_3_gram6_left.bind (run row11132Orientation.signs 6 0x324084b998a7874393414031) = box11132_3_gram7_run0 :=
  box11132_3_gram7_run0_eq

private def box11132_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram7_run0 0 0 4 7 (-174840842156968) false).map Grid.toRows)
private def box11132_3_gram7_left : Option (Grid 12) := box11132_3_gram7_leftRows.map Grid.ofRows
private theorem box11132_3_gram7_left_eq : splitChild? row11132Orientation.signs box11132_3_gram7_run0 0 0 4 7 (-174840842156968) false = box11132_3_gram7_left := by decide +kernel

private def box11132_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram7_run0 0 0 4 7 (-174840842156968) true).map Grid.toRows)
private def box11132_3_gram7_right : Option (Grid 12) := box11132_3_gram7_rightRows.map Grid.ofRows
private theorem box11132_3_gram7_right_eq : splitChild? row11132Orientation.signs box11132_3_gram7_run0 0 0 4 7 (-174840842156968) true = box11132_3_gram7_right := by decide +kernel

private def box11132_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram7_left.bind (run row11132Orientation.signs 21 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7b394a974a6749374917497648743))).map Grid.toRows)
private def box11132_3_gram8_run0 : Option (Grid 12) := box11132_3_gram8_run0Rows.map Grid.ofRows
private theorem box11132_3_gram8_run0_eq : (box11132_3_gram7_left.bind (run row11132Orientation.signs 21 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7b394a974a6749374917497648743)) = box11132_3_gram8_run0 := by decide +kernel

private theorem box11132_3_gram8_run : box11132_3_gram7_left.bind (run row11132Orientation.signs 21 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7b394a974a6749374917497648743) = box11132_3_gram8_run0 :=
  box11132_3_gram8_run0_eq

def box11132_3_gram8 : Tree 12 := .close 21 0xb394b384b493b48384b998a7b394b384a964b493934184b9b39898a7b394a974a6749374917497648743
private theorem box11132_3_gram8_checked : box11132_3_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram8_run (by decide +kernel)

private def box11132_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram7_right.bind (run row11132Orientation.signs 22 0xb394b384b493b48284b998a793a782b587a4a384a964b243824384b985a9b498b39898a7a974a67493749764))).map Grid.toRows)
private def box11132_3_gram9_run0 : Option (Grid 12) := box11132_3_gram9_run0Rows.map Grid.ofRows
private theorem box11132_3_gram9_run0_eq : (box11132_3_gram7_right.bind (run row11132Orientation.signs 22 0xb394b384b493b48284b998a793a782b587a4a384a964b243824384b985a9b498b39898a7a974a67493749764)) = box11132_3_gram9_run0 := by decide +kernel

private theorem box11132_3_gram9_run : box11132_3_gram7_right.bind (run row11132Orientation.signs 22 0xb394b384b493b48284b998a793a782b587a4a384a964b243824384b985a9b498b39898a7a974a67493749764) = box11132_3_gram9_run0 :=
  box11132_3_gram9_run0_eq

def box11132_3_gram9 : Tree 12 := .close 22 0xb394b384b493b48284b998a793a782b587a4a384a964b243824384b985a9b498b39898a7a974a67493749764
private theorem box11132_3_gram9_checked : box11132_3_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram9_run (by decide +kernel)

def box11132_3_gram7 : Tree 12 := .split 6 0x324084b998a7874393414031 4 7 (-174840842156968) box11132_3_gram8 box11132_3_gram9
private theorem box11132_3_gram7_checked : box11132_3_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram7_run box11132_3_gram7_left_eq box11132_3_gram7_right_eq box11132_3_gram8_checked box11132_3_gram9_checked

private def box11132_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram6_right.bind (run row11132Orientation.signs 3 0x324087434031))).map Grid.toRows)
private def box11132_3_gram10_run0 : Option (Grid 12) := box11132_3_gram10_run0Rows.map Grid.ofRows
private theorem box11132_3_gram10_run0_eq : (box11132_3_gram6_right.bind (run row11132Orientation.signs 3 0x324087434031)) = box11132_3_gram10_run0 := by decide +kernel

private theorem box11132_3_gram10_run : box11132_3_gram6_right.bind (run row11132Orientation.signs 3 0x324087434031) = box11132_3_gram10_run0 :=
  box11132_3_gram10_run0_eq

private def box11132_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram10_run0 0 0 4 7 (-174840842156968) false).map Grid.toRows)
private def box11132_3_gram10_left : Option (Grid 12) := box11132_3_gram10_leftRows.map Grid.ofRows
private theorem box11132_3_gram10_left_eq : splitChild? row11132Orientation.signs box11132_3_gram10_run0 0 0 4 7 (-174840842156968) false = box11132_3_gram10_left := by decide +kernel

private def box11132_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram10_run0 0 0 4 7 (-174840842156968) true).map Grid.toRows)
private def box11132_3_gram10_right : Option (Grid 12) := box11132_3_gram10_rightRows.map Grid.ofRows
private theorem box11132_3_gram10_right_eq : splitChild? row11132Orientation.signs box11132_3_gram10_run0 0 0 4 7 (-174840842156968) true = box11132_3_gram10_right := by decide +kernel

private def box11132_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram10_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_3_gram11_run0 : Option (Grid 12) := box11132_3_gram11_run0Rows.map Grid.ofRows
private theorem box11132_3_gram11_run0_eq : (box11132_3_gram10_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_3_gram11_run0 := by decide +kernel

private theorem box11132_3_gram11_run : box11132_3_gram10_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_3_gram11_run0 :=
  box11132_3_gram11_run0_eq

def box11132_3_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_3_gram11_checked : box11132_3_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram11_run (by decide +kernel)

private def box11132_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram10_right.bind (run row11132Orientation.signs 10 0x82a5824384b985a998a7a2969276a67497647243))).map Grid.toRows)
private def box11132_3_gram12_run0 : Option (Grid 12) := box11132_3_gram12_run0Rows.map Grid.ofRows
private theorem box11132_3_gram12_run0_eq : (box11132_3_gram10_right.bind (run row11132Orientation.signs 10 0x82a5824384b985a998a7a2969276a67497647243)) = box11132_3_gram12_run0 := by decide +kernel

private theorem box11132_3_gram12_run : box11132_3_gram10_right.bind (run row11132Orientation.signs 10 0x82a5824384b985a998a7a2969276a67497647243) = box11132_3_gram12_run0 :=
  box11132_3_gram12_run0_eq

def box11132_3_gram12 : Tree 12 := .close 10 0x82a5824384b985a998a7a2969276a67497647243
private theorem box11132_3_gram12_checked : box11132_3_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram12_run (by decide +kernel)

def box11132_3_gram10 : Tree 12 := .split 3 0x324087434031 4 7 (-174840842156968) box11132_3_gram11 box11132_3_gram12
private theorem box11132_3_gram10_checked : box11132_3_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram10_run box11132_3_gram10_left_eq box11132_3_gram10_right_eq box11132_3_gram11_checked box11132_3_gram12_checked

def box11132_3_gram6 : Tree 12 := .split 4 0xa964a697a6749764 3 4 (30566632489464) box11132_3_gram7 box11132_3_gram10
private theorem box11132_3_gram6_checked : box11132_3_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram6_run box11132_3_gram6_left_eq box11132_3_gram6_right_eq box11132_3_gram7_checked box11132_3_gram10_checked

def box11132_3_gram4 : Tree 12 := .split 0 0x0 4 7 (-184982437026727) box11132_3_gram5 box11132_3_gram6
private theorem box11132_3_gram4_checked : box11132_3_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram4_run box11132_3_gram4_left_eq box11132_3_gram4_right_eq box11132_3_gram5_checked box11132_3_gram6_checked

private def box11132_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_3_gram13_run0 : Option (Grid 12) := box11132_3_gram13_run0Rows.map Grid.ofRows
private theorem box11132_3_gram13_run0_eq : (box11132_3_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_3_gram13_run0 := by decide +kernel

private theorem box11132_3_gram13_run : box11132_3_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_3_gram13_run0 :=
  box11132_3_gram13_run0_eq

def box11132_3_gram13 : Tree 12 := .close 1 0x7043
private theorem box11132_3_gram13_checked : box11132_3_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram13_run (by decide +kernel)

def box11132_3_gram3 : Tree 12 := .split 0 0x0 3 4 (44304999822286) box11132_3_gram4 box11132_3_gram13
private theorem box11132_3_gram3_checked : box11132_3_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram3_run box11132_3_gram3_left_eq box11132_3_gram3_right_eq box11132_3_gram4_checked box11132_3_gram13_checked

private theorem box11132_3_gram14_run : box11132_3_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram2_right

private def box11132_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram2_right 0 0 3 4 (44304999822286) false).map Grid.toRows)
private def box11132_3_gram14_left : Option (Grid 12) := box11132_3_gram14_leftRows.map Grid.ofRows
private theorem box11132_3_gram14_left_eq : splitChild? row11132Orientation.signs box11132_3_gram2_right 0 0 3 4 (44304999822286) false = box11132_3_gram14_left := by decide +kernel

private def box11132_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram2_right 0 0 3 4 (44304999822286) true).map Grid.toRows)
private def box11132_3_gram14_right : Option (Grid 12) := box11132_3_gram14_rightRows.map Grid.ofRows
private theorem box11132_3_gram14_right_eq : splitChild? row11132Orientation.signs box11132_3_gram2_right 0 0 3 4 (44304999822286) true = box11132_3_gram14_right := by decide +kernel

private theorem box11132_3_gram15_run : box11132_3_gram14_left.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram14_left :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram14_left

private def box11132_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram14_left 0 0 4 7 (-144416057547690) false).map Grid.toRows)
private def box11132_3_gram15_left : Option (Grid 12) := box11132_3_gram15_leftRows.map Grid.ofRows
private theorem box11132_3_gram15_left_eq : splitChild? row11132Orientation.signs box11132_3_gram14_left 0 0 4 7 (-144416057547690) false = box11132_3_gram15_left := by decide +kernel

private def box11132_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram14_left 0 0 4 7 (-144416057547690) true).map Grid.toRows)
private def box11132_3_gram15_right : Option (Grid 12) := box11132_3_gram15_rightRows.map Grid.ofRows
private theorem box11132_3_gram15_right_eq : splitChild? row11132Orientation.signs box11132_3_gram14_left 0 0 4 7 (-144416057547690) true = box11132_3_gram15_right := by decide +kernel

private def box11132_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram15_left.bind (run row11132Orientation.signs 5 0xa296a964a67493749764))).map Grid.toRows)
private def box11132_3_gram16_run0 : Option (Grid 12) := box11132_3_gram16_run0Rows.map Grid.ofRows
private theorem box11132_3_gram16_run0_eq : (box11132_3_gram15_left.bind (run row11132Orientation.signs 5 0xa296a964a67493749764)) = box11132_3_gram16_run0 := by decide +kernel

private theorem box11132_3_gram16_run : box11132_3_gram15_left.bind (run row11132Orientation.signs 5 0xa296a964a67493749764) = box11132_3_gram16_run0 :=
  box11132_3_gram16_run0_eq

private def box11132_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram16_run0 0 0 3 4 (30566632489464) false).map Grid.toRows)
private def box11132_3_gram16_left : Option (Grid 12) := box11132_3_gram16_leftRows.map Grid.ofRows
private theorem box11132_3_gram16_left_eq : splitChild? row11132Orientation.signs box11132_3_gram16_run0 0 0 3 4 (30566632489464) false = box11132_3_gram16_left := by decide +kernel

private def box11132_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram16_run0 0 0 3 4 (30566632489464) true).map Grid.toRows)
private def box11132_3_gram16_right : Option (Grid 12) := box11132_3_gram16_rightRows.map Grid.ofRows
private theorem box11132_3_gram16_right_eq : splitChild? row11132Orientation.signs box11132_3_gram16_run0 0 0 3 4 (30566632489464) true = box11132_3_gram16_right := by decide +kernel

private def box11132_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram16_left.bind (run row11132Orientation.signs 4 0x84b998a787439341))).map Grid.toRows)
private def box11132_3_gram17_run0 : Option (Grid 12) := box11132_3_gram17_run0Rows.map Grid.ofRows
private theorem box11132_3_gram17_run0_eq : (box11132_3_gram16_left.bind (run row11132Orientation.signs 4 0x84b998a787439341)) = box11132_3_gram17_run0 := by decide +kernel

private theorem box11132_3_gram17_run : box11132_3_gram16_left.bind (run row11132Orientation.signs 4 0x84b998a787439341) = box11132_3_gram17_run0 :=
  box11132_3_gram17_run0_eq

private def box11132_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram17_run0 0 0 4 7 (-154557652417449) false).map Grid.toRows)
private def box11132_3_gram17_left : Option (Grid 12) := box11132_3_gram17_leftRows.map Grid.ofRows
private theorem box11132_3_gram17_left_eq : splitChild? row11132Orientation.signs box11132_3_gram17_run0 0 0 4 7 (-154557652417449) false = box11132_3_gram17_left := by decide +kernel

private def box11132_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram17_run0 0 0 4 7 (-154557652417449) true).map Grid.toRows)
private def box11132_3_gram17_right : Option (Grid 12) := box11132_3_gram17_rightRows.map Grid.ofRows
private theorem box11132_3_gram17_right_eq : splitChild? row11132Orientation.signs box11132_3_gram17_run0 0 0 4 7 (-154557652417449) true = box11132_3_gram17_right := by decide +kernel

private def box11132_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram17_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743))).map Grid.toRows)
private def box11132_3_gram18_run0 : Option (Grid 12) := box11132_3_gram18_run0Rows.map Grid.ofRows
private theorem box11132_3_gram18_run0_eq : (box11132_3_gram17_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743)) = box11132_3_gram18_run0 := by decide +kernel

private theorem box11132_3_gram18_run : box11132_3_gram17_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743) = box11132_3_gram18_run0 :=
  box11132_3_gram18_run0_eq

def box11132_3_gram18 : Tree 12 := .close 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743
private theorem box11132_3_gram18_checked : box11132_3_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram18_run (by decide +kernel)

private def box11132_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram17_right.bind (run row11132Orientation.signs 8 0x43b9b39898a793a7a387a97497648743))).map Grid.toRows)
private def box11132_3_gram19_run0 : Option (Grid 12) := box11132_3_gram19_run0Rows.map Grid.ofRows
private theorem box11132_3_gram19_run0_eq : (box11132_3_gram17_right.bind (run row11132Orientation.signs 8 0x43b9b39898a793a7a387a97497648743)) = box11132_3_gram19_run0 := by decide +kernel

private theorem box11132_3_gram19_run : box11132_3_gram17_right.bind (run row11132Orientation.signs 8 0x43b9b39898a793a7a387a97497648743) = box11132_3_gram19_run0 :=
  box11132_3_gram19_run0_eq

def box11132_3_gram19 : Tree 12 := .close 8 0x43b9b39898a793a7a387a97497648743
private theorem box11132_3_gram19_checked : box11132_3_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram19_run (by decide +kernel)

def box11132_3_gram17 : Tree 12 := .split 4 0x84b998a787439341 4 7 (-154557652417449) box11132_3_gram18 box11132_3_gram19
private theorem box11132_3_gram17_checked : box11132_3_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram17_run box11132_3_gram17_left_eq box11132_3_gram17_right_eq box11132_3_gram18_checked box11132_3_gram19_checked

private def box11132_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram16_right.bind (run row11132Orientation.signs 18 0x84b9b48284b9b482b254543253a882a5a38482435362324084b985a998a7a36487434031))).map Grid.toRows)
private def box11132_3_gram20_run0 : Option (Grid 12) := box11132_3_gram20_run0Rows.map Grid.ofRows
private theorem box11132_3_gram20_run0_eq : (box11132_3_gram16_right.bind (run row11132Orientation.signs 18 0x84b9b48284b9b482b254543253a882a5a38482435362324084b985a998a7a36487434031)) = box11132_3_gram20_run0 := by decide +kernel

private theorem box11132_3_gram20_run : box11132_3_gram16_right.bind (run row11132Orientation.signs 18 0x84b9b48284b9b482b254543253a882a5a38482435362324084b985a998a7a36487434031) = box11132_3_gram20_run0 :=
  box11132_3_gram20_run0_eq

def box11132_3_gram20 : Tree 12 := .close 18 0x84b9b48284b9b482b254543253a882a5a38482435362324084b985a998a7a36487434031
private theorem box11132_3_gram20_checked : box11132_3_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram20_run (by decide +kernel)

def box11132_3_gram16 : Tree 12 := .split 5 0xa296a964a67493749764 3 4 (30566632489464) box11132_3_gram17 box11132_3_gram20
private theorem box11132_3_gram16_checked : box11132_3_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram16_run box11132_3_gram16_left_eq box11132_3_gram16_right_eq box11132_3_gram17_checked box11132_3_gram20_checked

private def box11132_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram15_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764))).map Grid.toRows)
private def box11132_3_gram21_run0 : Option (Grid 12) := box11132_3_gram21_run0Rows.map Grid.ofRows
private theorem box11132_3_gram21_run0_eq : (box11132_3_gram15_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764)) = box11132_3_gram21_run0 := by decide +kernel

private theorem box11132_3_gram21_run : box11132_3_gram15_right.bind (run row11132Orientation.signs 5 0x82a5a296a964a6749764) = box11132_3_gram21_run0 :=
  box11132_3_gram21_run0_eq

private def box11132_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram21_run0 0 0 3 4 (30566632489464) false).map Grid.toRows)
private def box11132_3_gram21_left : Option (Grid 12) := box11132_3_gram21_leftRows.map Grid.ofRows
private theorem box11132_3_gram21_left_eq : splitChild? row11132Orientation.signs box11132_3_gram21_run0 0 0 3 4 (30566632489464) false = box11132_3_gram21_left := by decide +kernel

private def box11132_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram21_run0 0 0 3 4 (30566632489464) true).map Grid.toRows)
private def box11132_3_gram21_right : Option (Grid 12) := box11132_3_gram21_rightRows.map Grid.ofRows
private theorem box11132_3_gram21_right_eq : splitChild? row11132Orientation.signs box11132_3_gram21_run0 0 0 3 4 (30566632489464) true = box11132_3_gram21_right := by decide +kernel

private def box11132_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram21_left.bind (run row11132Orientation.signs 5 0x647363a7a38787436341))).map Grid.toRows)
private def box11132_3_gram22_run0 : Option (Grid 12) := box11132_3_gram22_run0Rows.map Grid.ofRows
private theorem box11132_3_gram22_run0_eq : (box11132_3_gram21_left.bind (run row11132Orientation.signs 5 0x647363a7a38787436341)) = box11132_3_gram22_run0 := by decide +kernel

private theorem box11132_3_gram22_run : box11132_3_gram21_left.bind (run row11132Orientation.signs 5 0x647363a7a38787436341) = box11132_3_gram22_run0 :=
  box11132_3_gram22_run0_eq

def box11132_3_gram22 : Tree 12 := .close 5 0x647363a7a38787436341
private theorem box11132_3_gram22_checked : box11132_3_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram22_run (by decide +kernel)

private def box11132_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_3_gram23_run0 : Option (Grid 12) := box11132_3_gram23_run0Rows.map Grid.ofRows
private theorem box11132_3_gram23_run0_eq : (box11132_3_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_3_gram23_run0 := by decide +kernel

private theorem box11132_3_gram23_run : box11132_3_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_3_gram23_run0 :=
  box11132_3_gram23_run0_eq

def box11132_3_gram23 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_3_gram23_checked : box11132_3_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram23_run (by decide +kernel)

def box11132_3_gram21 : Tree 12 := .split 5 0x82a5a296a964a6749764 3 4 (30566632489464) box11132_3_gram22 box11132_3_gram23
private theorem box11132_3_gram21_checked : box11132_3_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram21_run box11132_3_gram21_left_eq box11132_3_gram21_right_eq box11132_3_gram22_checked box11132_3_gram23_checked

def box11132_3_gram15 : Tree 12 := .split 0 0x0 4 7 (-144416057547690) box11132_3_gram16 box11132_3_gram21
private theorem box11132_3_gram15_checked : box11132_3_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram15_run box11132_3_gram15_left_eq box11132_3_gram15_right_eq box11132_3_gram16_checked box11132_3_gram21_checked

private def box11132_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram14_right.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_3_gram24_run0 : Option (Grid 12) := box11132_3_gram24_run0Rows.map Grid.ofRows
private theorem box11132_3_gram24_run0_eq : (box11132_3_gram14_right.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_3_gram24_run0 := by decide +kernel

private theorem box11132_3_gram24_run : box11132_3_gram14_right.bind (run row11132Orientation.signs 2 0x87434031) = box11132_3_gram24_run0 :=
  box11132_3_gram24_run0_eq

private def box11132_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram24_run0 0 0 4 7 (-144416057547690) false).map Grid.toRows)
private def box11132_3_gram24_left : Option (Grid 12) := box11132_3_gram24_leftRows.map Grid.ofRows
private theorem box11132_3_gram24_left_eq : splitChild? row11132Orientation.signs box11132_3_gram24_run0 0 0 4 7 (-144416057547690) false = box11132_3_gram24_left := by decide +kernel

private def box11132_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram24_run0 0 0 4 7 (-144416057547690) true).map Grid.toRows)
private def box11132_3_gram24_right : Option (Grid 12) := box11132_3_gram24_rightRows.map Grid.ofRows
private theorem box11132_3_gram24_right_eq : splitChild? row11132Orientation.signs box11132_3_gram24_run0 0 0 4 7 (-144416057547690) true = box11132_3_gram24_right := by decide +kernel

private def box11132_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram24_left.bind (run row11132Orientation.signs 10 0x84b985a998a782a5a96465a7a296a67497648743))).map Grid.toRows)
private def box11132_3_gram25_run0 : Option (Grid 12) := box11132_3_gram25_run0Rows.map Grid.ofRows
private theorem box11132_3_gram25_run0_eq : (box11132_3_gram24_left.bind (run row11132Orientation.signs 10 0x84b985a998a782a5a96465a7a296a67497648743)) = box11132_3_gram25_run0 := by decide +kernel

private theorem box11132_3_gram25_run : box11132_3_gram24_left.bind (run row11132Orientation.signs 10 0x84b985a998a782a5a96465a7a296a67497648743) = box11132_3_gram25_run0 :=
  box11132_3_gram25_run0_eq

private def box11132_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram25_run0 0 0 3 4 (58043367155108) false).map Grid.toRows)
private def box11132_3_gram25_left : Option (Grid 12) := box11132_3_gram25_leftRows.map Grid.ofRows
private theorem box11132_3_gram25_left_eq : splitChild? row11132Orientation.signs box11132_3_gram25_run0 0 0 3 4 (58043367155108) false = box11132_3_gram25_left := by decide +kernel

private def box11132_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram25_run0 0 0 3 4 (58043367155108) true).map Grid.toRows)
private def box11132_3_gram25_right : Option (Grid 12) := box11132_3_gram25_rightRows.map Grid.ofRows
private theorem box11132_3_gram25_right_eq : splitChild? row11132Orientation.signs box11132_3_gram25_run0 0 0 3 4 (58043367155108) true = box11132_3_gram25_right := by decide +kernel

private def box11132_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram25_left.bind (run row11132Orientation.signs 5 0x84b9b482824080434031))).map Grid.toRows)
private def box11132_3_gram26_run0 : Option (Grid 12) := box11132_3_gram26_run0Rows.map Grid.ofRows
private theorem box11132_3_gram26_run0_eq : (box11132_3_gram25_left.bind (run row11132Orientation.signs 5 0x84b9b482824080434031)) = box11132_3_gram26_run0 := by decide +kernel

private theorem box11132_3_gram26_run : box11132_3_gram25_left.bind (run row11132Orientation.signs 5 0x84b9b482824080434031) = box11132_3_gram26_run0 :=
  box11132_3_gram26_run0_eq

def box11132_3_gram26 : Tree 12 := .close 5 0x84b9b482824080434031
private theorem box11132_3_gram26_checked : box11132_3_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram26_run (by decide +kernel)

private def box11132_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram25_right.bind (run row11132Orientation.signs 19 0x82b58573b2435362b34265328240324053a8b49898a7a384a374874380435362634240313240))).map Grid.toRows)
private def box11132_3_gram27_run0 : Option (Grid 12) := box11132_3_gram27_run0Rows.map Grid.ofRows
private theorem box11132_3_gram27_run0_eq : (box11132_3_gram25_right.bind (run row11132Orientation.signs 19 0x82b58573b2435362b34265328240324053a8b49898a7a384a374874380435362634240313240)) = box11132_3_gram27_run0 := by decide +kernel

private theorem box11132_3_gram27_run : box11132_3_gram25_right.bind (run row11132Orientation.signs 19 0x82b58573b2435362b34265328240324053a8b49898a7a384a374874380435362634240313240) = box11132_3_gram27_run0 :=
  box11132_3_gram27_run0_eq

def box11132_3_gram27 : Tree 12 := .close 19 0x82b58573b2435362b34265328240324053a8b49898a7a384a374874380435362634240313240
private theorem box11132_3_gram27_checked : box11132_3_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram27_run (by decide +kernel)

def box11132_3_gram25 : Tree 12 := .split 10 0x84b985a998a782a5a96465a7a296a67497648743 3 4 (58043367155108) box11132_3_gram26 box11132_3_gram27
private theorem box11132_3_gram25_checked : box11132_3_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram25_run box11132_3_gram25_left_eq box11132_3_gram25_right_eq box11132_3_gram26_checked box11132_3_gram27_checked

private def box11132_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram24_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764))).map Grid.toRows)
private def box11132_3_gram28_run0 : Option (Grid 12) := box11132_3_gram28_run0Rows.map Grid.ofRows
private theorem box11132_3_gram28_run0_eq : (box11132_3_gram24_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764)) = box11132_3_gram28_run0 := by decide +kernel

private theorem box11132_3_gram28_run : box11132_3_gram24_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764) = box11132_3_gram28_run0 :=
  box11132_3_gram28_run0_eq

def box11132_3_gram28 : Tree 12 := .close 10 0x84b9b482824084b998a782a5a964a296a6749764
private theorem box11132_3_gram28_checked : box11132_3_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram28_run (by decide +kernel)

def box11132_3_gram24 : Tree 12 := .split 2 0x87434031 4 7 (-144416057547690) box11132_3_gram25 box11132_3_gram28
private theorem box11132_3_gram24_checked : box11132_3_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram24_run box11132_3_gram24_left_eq box11132_3_gram24_right_eq box11132_3_gram25_checked box11132_3_gram28_checked

def box11132_3_gram14 : Tree 12 := .split 0 0x0 3 4 (44304999822286) box11132_3_gram15 box11132_3_gram24
private theorem box11132_3_gram14_checked : box11132_3_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram14_run box11132_3_gram14_left_eq box11132_3_gram14_right_eq box11132_3_gram15_checked box11132_3_gram24_checked

def box11132_3_gram2 : Tree 12 := .split 0 0x0 4 7 (-164699247287208) box11132_3_gram3 box11132_3_gram14
private theorem box11132_3_gram2_checked : box11132_3_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram2_run box11132_3_gram2_left_eq box11132_3_gram2_right_eq box11132_3_gram3_checked box11132_3_gram14_checked

private def box11132_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram1_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_3_gram29_run0 : Option (Grid 12) := box11132_3_gram29_run0Rows.map Grid.ofRows
private theorem box11132_3_gram29_run0_eq : (box11132_3_gram1_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_3_gram29_run0 := by decide +kernel

private theorem box11132_3_gram29_run : box11132_3_gram1_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_3_gram29_run0 :=
  box11132_3_gram29_run0_eq

private def box11132_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram29_run0 0 0 3 4 (90593809379758) false).map Grid.toRows)
private def box11132_3_gram29_left : Option (Grid 12) := box11132_3_gram29_leftRows.map Grid.ofRows
private theorem box11132_3_gram29_left_eq : splitChild? row11132Orientation.signs box11132_3_gram29_run0 0 0 3 4 (90593809379758) false = box11132_3_gram29_left := by decide +kernel

private def box11132_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram29_run0 0 0 3 4 (90593809379758) true).map Grid.toRows)
private def box11132_3_gram29_right : Option (Grid 12) := box11132_3_gram29_rightRows.map Grid.ofRows
private theorem box11132_3_gram29_right_eq : splitChild? row11132Orientation.signs box11132_3_gram29_run0 0 0 3 4 (90593809379758) true = box11132_3_gram29_right := by decide +kernel

private def box11132_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram29_left.bind (run row11132Orientation.signs 3 0x214332404031))).map Grid.toRows)
private def box11132_3_gram30_run0 : Option (Grid 12) := box11132_3_gram30_run0Rows.map Grid.ofRows
private theorem box11132_3_gram30_run0_eq : (box11132_3_gram29_left.bind (run row11132Orientation.signs 3 0x214332404031)) = box11132_3_gram30_run0 := by decide +kernel

private theorem box11132_3_gram30_run : box11132_3_gram29_left.bind (run row11132Orientation.signs 3 0x214332404031) = box11132_3_gram30_run0 :=
  box11132_3_gram30_run0_eq

private def box11132_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram30_run0 0 0 4 7 (-140231403991811) false).map Grid.toRows)
private def box11132_3_gram30_left : Option (Grid 12) := box11132_3_gram30_leftRows.map Grid.ofRows
private theorem box11132_3_gram30_left_eq : splitChild? row11132Orientation.signs box11132_3_gram30_run0 0 0 4 7 (-140231403991811) false = box11132_3_gram30_left := by decide +kernel

private def box11132_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram30_run0 0 0 4 7 (-140231403991811) true).map Grid.toRows)
private def box11132_3_gram30_right : Option (Grid 12) := box11132_3_gram30_rightRows.map Grid.ofRows
private theorem box11132_3_gram30_right_eq : splitChild? row11132Orientation.signs box11132_3_gram30_run0 0 0 4 7 (-140231403991811) true = box11132_3_gram30_right := by decide +kernel

private def box11132_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram30_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_3_gram31_run0 : Option (Grid 12) := box11132_3_gram31_run0Rows.map Grid.ofRows
private theorem box11132_3_gram31_run0_eq : (box11132_3_gram30_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_3_gram31_run0 := by decide +kernel

private theorem box11132_3_gram31_run : box11132_3_gram30_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_3_gram31_run0 :=
  box11132_3_gram31_run0_eq

def box11132_3_gram31 : Tree 12 := .close 1 0x7043
private theorem box11132_3_gram31_checked : box11132_3_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram31_run (by decide +kernel)

private def box11132_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram30_right.bind (run row11132Orientation.signs 26 0x81b991b8b186b694b194b1849184618486438143b482824084b9b49898a786a763a782a5a974a674a374a2749764726142312130))).map Grid.toRows)
private def box11132_3_gram32_run0 : Option (Grid 12) := box11132_3_gram32_run0Rows.map Grid.ofRows
private theorem box11132_3_gram32_run0_eq : (box11132_3_gram30_right.bind (run row11132Orientation.signs 26 0x81b991b8b186b694b194b1849184618486438143b482824084b9b49898a786a763a782a5a974a674a374a2749764726142312130)) = box11132_3_gram32_run0 := by decide +kernel

private theorem box11132_3_gram32_run : box11132_3_gram30_right.bind (run row11132Orientation.signs 26 0x81b991b8b186b694b194b1849184618486438143b482824084b9b49898a786a763a782a5a974a674a374a2749764726142312130) = box11132_3_gram32_run0 :=
  box11132_3_gram32_run0_eq

def box11132_3_gram32 : Tree 12 := .close 26 0x81b991b8b186b694b194b1849184618486438143b482824084b9b49898a786a763a782a5a974a674a374a2749764726142312130
private theorem box11132_3_gram32_checked : box11132_3_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram32_run (by decide +kernel)

def box11132_3_gram30 : Tree 12 := .split 3 0x214332404031 4 7 (-140231403991811) box11132_3_gram31 box11132_3_gram32
private theorem box11132_3_gram30_checked : box11132_3_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram30_run box11132_3_gram30_left_eq box11132_3_gram30_right_eq box11132_3_gram31_checked box11132_3_gram32_checked

private def box11132_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram29_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_3_gram33_run0 : Option (Grid 12) := box11132_3_gram33_run0Rows.map Grid.ofRows
private theorem box11132_3_gram33_run0_eq : (box11132_3_gram29_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_3_gram33_run0 := by decide +kernel

private theorem box11132_3_gram33_run : box11132_3_gram29_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_3_gram33_run0 :=
  box11132_3_gram33_run0_eq

def box11132_3_gram33 : Tree 12 := .close 1 0x7043
private theorem box11132_3_gram33_checked : box11132_3_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram33_run (by decide +kernel)

def box11132_3_gram29 : Tree 12 := .split 1 0x8743 3 4 (90593809379758) box11132_3_gram30 box11132_3_gram33
private theorem box11132_3_gram29_checked : box11132_3_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram29_run box11132_3_gram29_left_eq box11132_3_gram29_right_eq box11132_3_gram30_checked box11132_3_gram33_checked

def box11132_3_gram1 : Tree 12 := .split 0 0x0 3 4 (71781734487930) box11132_3_gram2 box11132_3_gram29
private theorem box11132_3_gram1_checked : box11132_3_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram1_run box11132_3_gram1_left_eq box11132_3_gram1_right_eq box11132_3_gram2_checked box11132_3_gram29_checked

private def box11132_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_3_gram34_run0 : Option (Grid 12) := box11132_3_gram34_run0Rows.map Grid.ofRows
private theorem box11132_3_gram34_run0_eq : (box11132_3_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_3_gram34_run0 := by decide +kernel

private theorem box11132_3_gram34_run : box11132_3_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_3_gram34_run0 :=
  box11132_3_gram34_run0_eq

private def box11132_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram34_run0 0 0 3 4 (77246138822671) false).map Grid.toRows)
private def box11132_3_gram34_left : Option (Grid 12) := box11132_3_gram34_leftRows.map Grid.ofRows
private theorem box11132_3_gram34_left_eq : splitChild? row11132Orientation.signs box11132_3_gram34_run0 0 0 3 4 (77246138822671) false = box11132_3_gram34_left := by decide +kernel

private def box11132_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram34_run0 0 0 3 4 (77246138822671) true).map Grid.toRows)
private def box11132_3_gram34_right : Option (Grid 12) := box11132_3_gram34_rightRows.map Grid.ofRows
private theorem box11132_3_gram34_right_eq : splitChild? row11132Orientation.signs box11132_3_gram34_run0 0 0 3 4 (77246138822671) true = box11132_3_gram34_right := by decide +kernel

private theorem box11132_3_gram35_run : box11132_3_gram34_left.bind (run row11132Orientation.signs 0 0x0) = box11132_3_gram34_left :=
  run_from_zero row11132Orientation.signs 0 box11132_3_gram34_left

private def box11132_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram34_left 0 0 4 7 (-83566488329134) false).map Grid.toRows)
private def box11132_3_gram35_left : Option (Grid 12) := box11132_3_gram35_leftRows.map Grid.ofRows
private theorem box11132_3_gram35_left_eq : splitChild? row11132Orientation.signs box11132_3_gram34_left 0 0 4 7 (-83566488329134) false = box11132_3_gram35_left := by decide +kernel

private def box11132_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram34_left 0 0 4 7 (-83566488329134) true).map Grid.toRows)
private def box11132_3_gram35_right : Option (Grid 12) := box11132_3_gram35_rightRows.map Grid.ofRows
private theorem box11132_3_gram35_right_eq : splitChild? row11132Orientation.signs box11132_3_gram34_left 0 0 4 7 (-83566488329134) true = box11132_3_gram35_right := by decide +kernel

private def box11132_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram35_left.bind (run row11132Orientation.signs 3 0x82a5a2749764))).map Grid.toRows)
private def box11132_3_gram36_run0 : Option (Grid 12) := box11132_3_gram36_run0Rows.map Grid.ofRows
private theorem box11132_3_gram36_run0_eq : (box11132_3_gram35_left.bind (run row11132Orientation.signs 3 0x82a5a2749764)) = box11132_3_gram36_run0 := by decide +kernel

private theorem box11132_3_gram36_run : box11132_3_gram35_left.bind (run row11132Orientation.signs 3 0x82a5a2749764) = box11132_3_gram36_run0 :=
  box11132_3_gram36_run0_eq

private def box11132_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram36_run0 0 0 3 4 (47037201989656) false).map Grid.toRows)
private def box11132_3_gram36_left : Option (Grid 12) := box11132_3_gram36_leftRows.map Grid.ofRows
private theorem box11132_3_gram36_left_eq : splitChild? row11132Orientation.signs box11132_3_gram36_run0 0 0 3 4 (47037201989656) false = box11132_3_gram36_left := by decide +kernel

private def box11132_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram36_run0 0 0 3 4 (47037201989656) true).map Grid.toRows)
private def box11132_3_gram36_right : Option (Grid 12) := box11132_3_gram36_rightRows.map Grid.ofRows
private theorem box11132_3_gram36_right_eq : splitChild? row11132Orientation.signs box11132_3_gram36_run0 0 0 3 4 (47037201989656) true = box11132_3_gram36_right := by decide +kernel

private def box11132_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram36_left.bind (run row11132Orientation.signs 32 0x7642743242717261724121802130821042103210217682b5719485748274b2544073724391433240214093a75487a387938472847084817387438143804393414031))).map Grid.toRows)
private def box11132_3_gram37_run0 : Option (Grid 12) := box11132_3_gram37_run0Rows.map Grid.ofRows
private theorem box11132_3_gram37_run0_eq : (box11132_3_gram36_left.bind (run row11132Orientation.signs 32 0x7642743242717261724121802130821042103210217682b5719485748274b2544073724391433240214093a75487a387938472847084817387438143804393414031)) = box11132_3_gram37_run0 := by decide +kernel

private def box11132_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram37_run0.bind (run row11132Orientation.signs 1 0x7642))).map Grid.toRows)
private def box11132_3_gram37_run32 : Option (Grid 12) := box11132_3_gram37_run32Rows.map Grid.ofRows
private theorem box11132_3_gram37_run32_eq : (box11132_3_gram37_run0.bind (run row11132Orientation.signs 1 0x7642)) = box11132_3_gram37_run32 := by decide +kernel

private theorem box11132_3_gram37_run : box11132_3_gram36_left.bind (run row11132Orientation.signs 33 0x7642743242717261724121802130821042103210217682b5719485748274b2544073724391433240214093a75487a387938472847084817387438143804393414031) = box11132_3_gram37_run32 :=
  run_from_eq row11132Orientation.signs 32 1 0x7642743242717261724121802130821042103210217682b5719485748274b2544073724391433240214093a75487a387938472847084817387438143804393414031 box11132_3_gram37_run0_eq (box11132_3_gram37_run32_eq)

def box11132_3_gram37 : Tree 12 := .close 33 0x7642743242717261724121802130821042103210217682b5719485748274b2544073724391433240214093a75487a387938472847084817387438143804393414031
private theorem box11132_3_gram37_checked : box11132_3_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram37_run (by decide +kernel)

private def box11132_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram36_right.bind (run row11132Orientation.signs 9 0x427672407261213070842143874032404031))).map Grid.toRows)
private def box11132_3_gram38_run0 : Option (Grid 12) := box11132_3_gram38_run0Rows.map Grid.ofRows
private theorem box11132_3_gram38_run0_eq : (box11132_3_gram36_right.bind (run row11132Orientation.signs 9 0x427672407261213070842143874032404031)) = box11132_3_gram38_run0 := by decide +kernel

private theorem box11132_3_gram38_run : box11132_3_gram36_right.bind (run row11132Orientation.signs 9 0x427672407261213070842143874032404031) = box11132_3_gram38_run0 :=
  box11132_3_gram38_run0_eq

private def box11132_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram38_run0 0 0 4 7 (-103849678068653) false).map Grid.toRows)
private def box11132_3_gram38_left : Option (Grid 12) := box11132_3_gram38_leftRows.map Grid.ofRows
private theorem box11132_3_gram38_left_eq : splitChild? row11132Orientation.signs box11132_3_gram38_run0 0 0 4 7 (-103849678068653) false = box11132_3_gram38_left := by decide +kernel

private def box11132_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram38_run0 0 0 4 7 (-103849678068653) true).map Grid.toRows)
private def box11132_3_gram38_right : Option (Grid 12) := box11132_3_gram38_rightRows.map Grid.ofRows
private theorem box11132_3_gram38_right_eq : splitChild? row11132Orientation.signs box11132_3_gram38_run0 0 0 4 7 (-103849678068653) true = box11132_3_gram38_right := by decide +kernel

private def box11132_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram38_left.bind (run row11132Orientation.signs 27 0x43b993b8b39898a7b394b4829372874292617261824084b998a782a561a4a964b2549271934154a7a197a296a974a674917497647264))).map Grid.toRows)
private def box11132_3_gram39_run0 : Option (Grid 12) := box11132_3_gram39_run0Rows.map Grid.ofRows
private theorem box11132_3_gram39_run0_eq : (box11132_3_gram38_left.bind (run row11132Orientation.signs 27 0x43b993b8b39898a7b394b4829372874292617261824084b998a782a561a4a964b2549271934154a7a197a296a974a674917497647264)) = box11132_3_gram39_run0 := by decide +kernel

private theorem box11132_3_gram39_run : box11132_3_gram38_left.bind (run row11132Orientation.signs 27 0x43b993b8b39898a7b394b4829372874292617261824084b998a782a561a4a964b2549271934154a7a197a296a974a674917497647264) = box11132_3_gram39_run0 :=
  box11132_3_gram39_run0_eq

def box11132_3_gram39 : Tree 12 := .close 27 0x43b993b8b39898a7b394b4829372874292617261824084b998a782a561a4a964b2549271934154a7a197a296a974a674917497647264
private theorem box11132_3_gram39_checked : box11132_3_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram39_run (by decide +kernel)

private def box11132_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram38_right.bind (run row11132Orientation.signs 4 0x7043437272417240))).map Grid.toRows)
private def box11132_3_gram40_run0 : Option (Grid 12) := box11132_3_gram40_run0Rows.map Grid.ofRows
private theorem box11132_3_gram40_run0_eq : (box11132_3_gram38_right.bind (run row11132Orientation.signs 4 0x7043437272417240)) = box11132_3_gram40_run0 := by decide +kernel

private theorem box11132_3_gram40_run : box11132_3_gram38_right.bind (run row11132Orientation.signs 4 0x7043437272417240) = box11132_3_gram40_run0 :=
  box11132_3_gram40_run0_eq

def box11132_3_gram40 : Tree 12 := .close 4 0x7043437272417240
private theorem box11132_3_gram40_checked : box11132_3_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram40_run (by decide +kernel)

def box11132_3_gram38 : Tree 12 := .split 9 0x427672407261213070842143874032404031 4 7 (-103849678068653) box11132_3_gram39 box11132_3_gram40
private theorem box11132_3_gram38_checked : box11132_3_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram38_run box11132_3_gram38_left_eq box11132_3_gram38_right_eq box11132_3_gram39_checked box11132_3_gram40_checked

def box11132_3_gram36 : Tree 12 := .split 3 0x82a5a2749764 3 4 (47037201989656) box11132_3_gram37 box11132_3_gram38
private theorem box11132_3_gram36_checked : box11132_3_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram36_run box11132_3_gram36_left_eq box11132_3_gram36_right_eq box11132_3_gram37_checked box11132_3_gram38_checked

private def box11132_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram35_right.bind (run row11132Orientation.signs 10 0x81a7a19771949184a97498749174817487548743))).map Grid.toRows)
private def box11132_3_gram41_run0 : Option (Grid 12) := box11132_3_gram41_run0Rows.map Grid.ofRows
private theorem box11132_3_gram41_run0_eq : (box11132_3_gram35_right.bind (run row11132Orientation.signs 10 0x81a7a19771949184a97498749174817487548743)) = box11132_3_gram41_run0 := by decide +kernel

private theorem box11132_3_gram41_run : box11132_3_gram35_right.bind (run row11132Orientation.signs 10 0x81a7a19771949184a97498749174817487548743) = box11132_3_gram41_run0 :=
  box11132_3_gram41_run0_eq

def box11132_3_gram41 : Tree 12 := .close 10 0x81a7a19771949184a97498749174817487548743
private theorem box11132_3_gram41_checked : box11132_3_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram41_run (by decide +kernel)

def box11132_3_gram35 : Tree 12 := .split 0 0x0 4 7 (-83566488329134) box11132_3_gram36 box11132_3_gram41
private theorem box11132_3_gram35_checked : box11132_3_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_3_gram35_run box11132_3_gram35_left_eq box11132_3_gram35_right_eq box11132_3_gram36_checked box11132_3_gram41_checked

private def box11132_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram34_right.bind (run row11132Orientation.signs 30 0x748187407083814380437481423140318740213043108143804340313240431040314310403143107084804340318740431070844031431084314031))).map Grid.toRows)
private def box11132_3_gram42_run0 : Option (Grid 12) := box11132_3_gram42_run0Rows.map Grid.ofRows
private theorem box11132_3_gram42_run0_eq : (box11132_3_gram34_right.bind (run row11132Orientation.signs 30 0x748187407083814380437481423140318740213043108143804340313240431040314310403143107084804340318740431070844031431084314031)) = box11132_3_gram42_run0 := by decide +kernel

private theorem box11132_3_gram42_run : box11132_3_gram34_right.bind (run row11132Orientation.signs 30 0x748187407083814380437481423140318740213043108143804340313240431040314310403143107084804340318740431070844031431084314031) = box11132_3_gram42_run0 :=
  box11132_3_gram42_run0_eq

private def box11132_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram42_run0 0 0 4 7 (-91449357086993) false).map Grid.toRows)
private def box11132_3_gram42_left : Option (Grid 12) := box11132_3_gram42_leftRows.map Grid.ofRows
private theorem box11132_3_gram42_left_eq : splitChild? row11132Orientation.signs box11132_3_gram42_run0 0 0 4 7 (-91449357086993) false = box11132_3_gram42_left := by decide +kernel

private def box11132_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_3_gram42_run0 0 0 4 7 (-91449357086993) true).map Grid.toRows)
private def box11132_3_gram42_right : Option (Grid 12) := box11132_3_gram42_rightRows.map Grid.ofRows
private theorem box11132_3_gram42_right_eq : splitChild? row11132Orientation.signs box11132_3_gram42_run0 0 0 4 7 (-91449357086993) true = box11132_3_gram42_right := by decide +kernel

private def box11132_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram42_left.bind (run row11132Orientation.signs 16 0x84b9b482824084b998a782a5a964a264b25442318740213054a7a67497643240))).map Grid.toRows)
private def box11132_3_gram43_run0 : Option (Grid 12) := box11132_3_gram43_run0Rows.map Grid.ofRows
private theorem box11132_3_gram43_run0_eq : (box11132_3_gram42_left.bind (run row11132Orientation.signs 16 0x84b9b482824084b998a782a5a964a264b25442318740213054a7a67497643240)) = box11132_3_gram43_run0 := by decide +kernel

private theorem box11132_3_gram43_run : box11132_3_gram42_left.bind (run row11132Orientation.signs 16 0x84b9b482824084b998a782a5a964a264b25442318740213054a7a67497643240) = box11132_3_gram43_run0 :=
  box11132_3_gram43_run0_eq

def box11132_3_gram43 : Tree 12 := .close 16 0x84b9b482824084b998a782a5a964a264b25442318740213054a7a67497643240
private theorem box11132_3_gram43_checked : box11132_3_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box11132_3_gram43_run (by decide +kernel)

private def box11132_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_3_gram42_right.bind (run row11132Orientation.signs 2 0x84718740))).map Grid.toRows)
private def box11132_3_gram44_run0 : Option (Grid 12) := box11132_3_gram44_run0Rows.map Grid.ofRows
private theorem box11132_3_gram44_run0_eq : (box11132_3_gram42_right.bind (run row11132Orientation.signs 2 0x84718740)) = box11132_3_gram44_run0 := by decide +kernel

private theorem box11132_3_gram44_run : box11132_3_gram42_right.bind (run row11132Orientation.signs 2 0x84718740) = box11132_3_gram44_run0 :=
  box11132_3_gram44_run0_eq

def box11132_3_gram44 : Tree 12 := .close 2 0x84718740
private theorem box11132_3_gram44_checked : box11132_3_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box11132_3_gram44_run (by decide +kernel)

def box11132_3_gram42 : Tree 12 := .split 30 0x748187407083814380437481423140318740213043108143804340313240431040314310403143107084804340318740431070844031431084314031 4 7 (-91449357086993) box11132_3_gram43 box11132_3_gram44
private theorem box11132_3_gram42_checked : box11132_3_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram42_run box11132_3_gram42_left_eq box11132_3_gram42_right_eq box11132_3_gram43_checked box11132_3_gram44_checked

def box11132_3_gram34 : Tree 12 := .split 2 0x547672a4 3 4 (77246138822671) box11132_3_gram35 box11132_3_gram42
private theorem box11132_3_gram34_checked : box11132_3_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_3_gram34_run box11132_3_gram34_left_eq box11132_3_gram34_right_eq box11132_3_gram35_checked box11132_3_gram42_checked

def box11132_3_gram0 : Tree 12 := .split 4 0x321074a982a4a342 4 7 (-124132867808171) box11132_3_gram1 box11132_3_gram34
private theorem box11132_3_gram0_checked : box11132_3_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_3_start = true :=
  Tree.checkToFrom_split_eq box11132_3_gram0_run box11132_3_gram0_left_eq box11132_3_gram0_right_eq box11132_3_gram1_checked box11132_3_gram34_checked

def box11132_3 : CoherenceTree 12 := .box box11132_3_gram0

theorem box11132_3_checked : box11132_3.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11132_3_gram0)
    box11132_3_start_eq box11132_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
