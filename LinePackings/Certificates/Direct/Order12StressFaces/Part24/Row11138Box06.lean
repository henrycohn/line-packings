module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11138_6_start : Option (Grid 12) := box11138_6_startRows.map Grid.ofRows
private theorem box11138_6_start_eq : (some (angleStart row11138Pattern row11138Cuts (206004498580110, 206373934487043))) = box11138_6_start := by decide +kernel

private def box11138_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_start.bind (run row11138Orientation.signs 2 0x74a9a042))).map Grid.toRows)
private def box11138_6_gram0_run0 : Option (Grid 12) := box11138_6_gram0_run0Rows.map Grid.ofRows
private theorem box11138_6_gram0_run0_eq : (box11138_6_start.bind (run row11138Orientation.signs 2 0x74a9a042)) = box11138_6_gram0_run0 := by decide +kernel

private theorem box11138_6_gram0_run : box11138_6_start.bind (run row11138Orientation.signs 2 0x74a9a042) = box11138_6_gram0_run0 :=
  box11138_6_gram0_run0_eq

private def box11138_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram0_run0 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11138_6_gram0_left : Option (Grid 12) := box11138_6_gram0_leftRows.map Grid.ofRows
private theorem box11138_6_gram0_left_eq : splitChild? row11138Orientation.signs box11138_6_gram0_run0 0 0 3 4 (101688156262597) false = box11138_6_gram0_left := by decide +kernel

private def box11138_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram0_run0 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11138_6_gram0_right : Option (Grid 12) := box11138_6_gram0_rightRows.map Grid.ofRows
private theorem box11138_6_gram0_right_eq : splitChild? row11138Orientation.signs box11138_6_gram0_run0 0 0 3 4 (101688156262597) true = box11138_6_gram0_right := by decide +kernel

private def box11138_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_6_gram1_run0 : Option (Grid 12) := box11138_6_gram1_run0Rows.map Grid.ofRows
private theorem box11138_6_gram1_run0_eq : (box11138_6_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_6_gram1_run0 := by decide +kernel

private theorem box11138_6_gram1_run : box11138_6_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_6_gram1_run0 :=
  box11138_6_gram1_run0_eq

private def box11138_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram1_run0 0 0 4 7 (-125815610414991) false).map Grid.toRows)
private def box11138_6_gram1_left : Option (Grid 12) := box11138_6_gram1_leftRows.map Grid.ofRows
private theorem box11138_6_gram1_left_eq : splitChild? row11138Orientation.signs box11138_6_gram1_run0 0 0 4 7 (-125815610414991) false = box11138_6_gram1_left := by decide +kernel

private def box11138_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram1_run0 0 0 4 7 (-125815610414991) true).map Grid.toRows)
private def box11138_6_gram1_right : Option (Grid 12) := box11138_6_gram1_rightRows.map Grid.ofRows
private theorem box11138_6_gram1_right_eq : splitChild? row11138Orientation.signs box11138_6_gram1_run0 0 0 4 7 (-125815610414991) true = box11138_6_gram1_right := by decide +kernel

private theorem box11138_6_gram2_run : box11138_6_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_6_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_6_gram1_left

private def box11138_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram1_left 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11138_6_gram2_left : Option (Grid 12) := box11138_6_gram2_leftRows.map Grid.ofRows
private theorem box11138_6_gram2_left_eq : splitChild? row11138Orientation.signs box11138_6_gram1_left 0 0 3 4 (60876132174287) false = box11138_6_gram2_left := by decide +kernel

private def box11138_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram1_left 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11138_6_gram2_right : Option (Grid 12) := box11138_6_gram2_rightRows.map Grid.ofRows
private theorem box11138_6_gram2_right_eq : splitChild? row11138Orientation.signs box11138_6_gram1_left 0 0 3 4 (60876132174287) true = box11138_6_gram2_right := by decide +kernel

private theorem box11138_6_gram3_run : box11138_6_gram2_left.bind (run row11138Orientation.signs 0 0x0) = box11138_6_gram2_left :=
  run_from_zero row11138Orientation.signs 0 box11138_6_gram2_left

private def box11138_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram2_left 0 0 4 7 (-166094772451017) false).map Grid.toRows)
private def box11138_6_gram3_left : Option (Grid 12) := box11138_6_gram3_leftRows.map Grid.ofRows
private theorem box11138_6_gram3_left_eq : splitChild? row11138Orientation.signs box11138_6_gram2_left 0 0 4 7 (-166094772451017) false = box11138_6_gram3_left := by decide +kernel

private def box11138_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram2_left 0 0 4 7 (-166094772451017) true).map Grid.toRows)
private def box11138_6_gram3_right : Option (Grid 12) := box11138_6_gram3_rightRows.map Grid.ofRows
private theorem box11138_6_gram3_right_eq : splitChild? row11138Orientation.signs box11138_6_gram2_left 0 0 4 7 (-166094772451017) true = box11138_6_gram3_right := by decide +kernel

private def box11138_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374))).map Grid.toRows)
private def box11138_6_gram4_run0 : Option (Grid 12) := box11138_6_gram4_run0Rows.map Grid.ofRows
private theorem box11138_6_gram4_run0_eq : (box11138_6_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374)) = box11138_6_gram4_run0 := by decide +kernel

private theorem box11138_6_gram4_run : box11138_6_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374) = box11138_6_gram4_run0 :=
  box11138_6_gram4_run0_eq

private def box11138_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram4_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11138_6_gram4_left : Option (Grid 12) := box11138_6_gram4_leftRows.map Grid.ofRows
private theorem box11138_6_gram4_left_eq : splitChild? row11138Orientation.signs box11138_6_gram4_run0 0 0 3 4 (40470120130132) false = box11138_6_gram4_left := by decide +kernel

private def box11138_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram4_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11138_6_gram4_right : Option (Grid 12) := box11138_6_gram4_rightRows.map Grid.ofRows
private theorem box11138_6_gram4_right_eq : splitChild? row11138Orientation.signs box11138_6_gram4_run0 0 0 3 4 (40470120130132) true = box11138_6_gram4_right := by decide +kernel

private def box11138_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram4_left.bind (run row11138Orientation.signs 4 0xa863814363948473))).map Grid.toRows)
private def box11138_6_gram5_run0 : Option (Grid 12) := box11138_6_gram5_run0Rows.map Grid.ofRows
private theorem box11138_6_gram5_run0_eq : (box11138_6_gram4_left.bind (run row11138Orientation.signs 4 0xa863814363948473)) = box11138_6_gram5_run0 := by decide +kernel

private theorem box11138_6_gram5_run : box11138_6_gram4_left.bind (run row11138Orientation.signs 4 0xa863814363948473) = box11138_6_gram5_run0 :=
  box11138_6_gram5_run0_eq

private def box11138_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram5_run0 0 0 4 7 (-186234353469030) false).map Grid.toRows)
private def box11138_6_gram5_left : Option (Grid 12) := box11138_6_gram5_leftRows.map Grid.ofRows
private theorem box11138_6_gram5_left_eq : splitChild? row11138Orientation.signs box11138_6_gram5_run0 0 0 4 7 (-186234353469030) false = box11138_6_gram5_left := by decide +kernel

private def box11138_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram5_run0 0 0 4 7 (-186234353469030) true).map Grid.toRows)
private def box11138_6_gram5_right : Option (Grid 12) := box11138_6_gram5_rightRows.map Grid.ofRows
private theorem box11138_6_gram5_right_eq : splitChild? row11138Orientation.signs box11138_6_gram5_run0 0 0 4 7 (-186234353469030) true = box11138_6_gram5_right := by decide +kernel

private def box11138_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_6_gram6_run0 : Option (Grid 12) := box11138_6_gram6_run0Rows.map Grid.ofRows
private theorem box11138_6_gram6_run0_eq : (box11138_6_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_6_gram6_run0 := by decide +kernel

private theorem box11138_6_gram6_run : box11138_6_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_6_gram6_run0 :=
  box11138_6_gram6_run0_eq

def box11138_6_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_6_gram6_checked : box11138_6_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram6_run (by decide +kernel)

private def box11138_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram5_right.bind (run row11138Orientation.signs 16 0xb49384b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764))).map Grid.toRows)
private def box11138_6_gram7_run0 : Option (Grid 12) := box11138_6_gram7_run0Rows.map Grid.ofRows
private theorem box11138_6_gram7_run0_eq : (box11138_6_gram5_right.bind (run row11138Orientation.signs 16 0xb49384b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764)) = box11138_6_gram7_run0 := by decide +kernel

private theorem box11138_6_gram7_run : box11138_6_gram5_right.bind (run row11138Orientation.signs 16 0xb49384b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764) = box11138_6_gram7_run0 :=
  box11138_6_gram7_run0_eq

private def box11138_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram7_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11138_6_gram7_left : Option (Grid 12) := box11138_6_gram7_leftRows.map Grid.ofRows
private theorem box11138_6_gram7_left_eq : splitChild? row11138Orientation.signs box11138_6_gram7_run0 0 0 3 4 (30267114108055) false = box11138_6_gram7_left := by decide +kernel

private def box11138_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram7_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11138_6_gram7_right : Option (Grid 12) := box11138_6_gram7_rightRows.map Grid.ofRows
private theorem box11138_6_gram7_right_eq : splitChild? row11138Orientation.signs box11138_6_gram7_run0 0 0 3 4 (30267114108055) true = box11138_6_gram7_right := by decide +kernel

private def box11138_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram7_left.bind (run row11138Orientation.signs 15 0xb394b384b493b483b342b2a5b384ba93b493b243a2433240b39893644031))).map Grid.toRows)
private def box11138_6_gram8_run0 : Option (Grid 12) := box11138_6_gram8_run0Rows.map Grid.ofRows
private theorem box11138_6_gram8_run0_eq : (box11138_6_gram7_left.bind (run row11138Orientation.signs 15 0xb394b384b493b483b342b2a5b384ba93b493b243a2433240b39893644031)) = box11138_6_gram8_run0 := by decide +kernel

private theorem box11138_6_gram8_run : box11138_6_gram7_left.bind (run row11138Orientation.signs 15 0xb394b384b493b483b342b2a5b384ba93b493b243a2433240b39893644031) = box11138_6_gram8_run0 :=
  box11138_6_gram8_run0_eq

def box11138_6_gram8 : Tree 12 := .close 15 0xb394b384b493b483b342b2a5b384ba93b493b243a2433240b39893644031
private theorem box11138_6_gram8_checked : box11138_6_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram8_run (by decide +kernel)

private def box11138_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram7_right.bind (run row11138Orientation.signs 16 0x43b2b4323240b39898a7a9749374986497649364b49374838473b24393414031))).map Grid.toRows)
private def box11138_6_gram9_run0 : Option (Grid 12) := box11138_6_gram9_run0Rows.map Grid.ofRows
private theorem box11138_6_gram9_run0_eq : (box11138_6_gram7_right.bind (run row11138Orientation.signs 16 0x43b2b4323240b39898a7a9749374986497649364b49374838473b24393414031)) = box11138_6_gram9_run0 := by decide +kernel

private theorem box11138_6_gram9_run : box11138_6_gram7_right.bind (run row11138Orientation.signs 16 0x43b2b4323240b39898a7a9749374986497649364b49374838473b24393414031) = box11138_6_gram9_run0 :=
  box11138_6_gram9_run0_eq

def box11138_6_gram9 : Tree 12 := .close 16 0x43b2b4323240b39898a7a9749374986497649364b49374838473b24393414031
private theorem box11138_6_gram9_checked : box11138_6_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram9_run (by decide +kernel)

def box11138_6_gram7 : Tree 12 := .split 16 0xb49384b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764 3 4 (30267114108055) box11138_6_gram8 box11138_6_gram9
private theorem box11138_6_gram7_checked : box11138_6_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram7_run box11138_6_gram7_left_eq box11138_6_gram7_right_eq box11138_6_gram8_checked box11138_6_gram9_checked

def box11138_6_gram5 : Tree 12 := .split 4 0xa863814363948473 4 7 (-186234353469030) box11138_6_gram6 box11138_6_gram7
private theorem box11138_6_gram5_checked : box11138_6_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram5_run box11138_6_gram5_left_eq box11138_6_gram5_right_eq box11138_6_gram6_checked box11138_6_gram7_checked

private def box11138_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram4_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_6_gram10_run0 : Option (Grid 12) := box11138_6_gram10_run0Rows.map Grid.ofRows
private theorem box11138_6_gram10_run0_eq : (box11138_6_gram4_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_6_gram10_run0 := by decide +kernel

private theorem box11138_6_gram10_run : box11138_6_gram4_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_6_gram10_run0 :=
  box11138_6_gram10_run0_eq

def box11138_6_gram10 : Tree 12 := .close 1 0x7043
private theorem box11138_6_gram10_checked : box11138_6_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram10_run (by decide +kernel)

def box11138_6_gram4 : Tree 12 := .split 2 0xa6749374 3 4 (40470120130132) box11138_6_gram5 box11138_6_gram10
private theorem box11138_6_gram4_checked : box11138_6_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram4_run box11138_6_gram4_left_eq box11138_6_gram4_right_eq box11138_6_gram5_checked box11138_6_gram10_checked

private def box11138_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram3_right.bind (run row11138Orientation.signs 1 0xa674))).map Grid.toRows)
private def box11138_6_gram11_run0 : Option (Grid 12) := box11138_6_gram11_run0Rows.map Grid.ofRows
private theorem box11138_6_gram11_run0_eq : (box11138_6_gram3_right.bind (run row11138Orientation.signs 1 0xa674)) = box11138_6_gram11_run0 := by decide +kernel

private theorem box11138_6_gram11_run : box11138_6_gram3_right.bind (run row11138Orientation.signs 1 0xa674) = box11138_6_gram11_run0 :=
  box11138_6_gram11_run0_eq

private def box11138_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram11_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11138_6_gram11_left : Option (Grid 12) := box11138_6_gram11_leftRows.map Grid.ofRows
private theorem box11138_6_gram11_left_eq : splitChild? row11138Orientation.signs box11138_6_gram11_run0 0 0 3 4 (40470120130132) false = box11138_6_gram11_left := by decide +kernel

private def box11138_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram11_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11138_6_gram11_right : Option (Grid 12) := box11138_6_gram11_rightRows.map Grid.ofRows
private theorem box11138_6_gram11_right_eq : splitChild? row11138Orientation.signs box11138_6_gram11_run0 0 0 3 4 (40470120130132) true = box11138_6_gram11_right := by decide +kernel

private def box11138_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram11_left.bind (run row11138Orientation.signs 4 0x827372a332404031))).map Grid.toRows)
private def box11138_6_gram12_run0 : Option (Grid 12) := box11138_6_gram12_run0Rows.map Grid.ofRows
private theorem box11138_6_gram12_run0_eq : (box11138_6_gram11_left.bind (run row11138Orientation.signs 4 0x827372a332404031)) = box11138_6_gram12_run0 := by decide +kernel

private theorem box11138_6_gram12_run : box11138_6_gram11_left.bind (run row11138Orientation.signs 4 0x827372a332404031) = box11138_6_gram12_run0 :=
  box11138_6_gram12_run0_eq

private def box11138_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram12_run0 0 0 4 7 (-145955191433004) false).map Grid.toRows)
private def box11138_6_gram12_left : Option (Grid 12) := box11138_6_gram12_leftRows.map Grid.ofRows
private theorem box11138_6_gram12_left_eq : splitChild? row11138Orientation.signs box11138_6_gram12_run0 0 0 4 7 (-145955191433004) false = box11138_6_gram12_left := by decide +kernel

private def box11138_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram12_run0 0 0 4 7 (-145955191433004) true).map Grid.toRows)
private def box11138_6_gram12_right : Option (Grid 12) := box11138_6_gram12_rightRows.map Grid.ofRows
private theorem box11138_6_gram12_right_eq : splitChild? row11138Orientation.signs box11138_6_gram12_run0 0 0 4 7 (-145955191433004) true = box11138_6_gram12_right := by decide +kernel

private def box11138_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram12_left.bind (run row11138Orientation.signs 9 0x84a7a296a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_6_gram13_run0 : Option (Grid 12) := box11138_6_gram13_run0Rows.map Grid.ofRows
private theorem box11138_6_gram13_run0_eq : (box11138_6_gram12_left.bind (run row11138Orientation.signs 9 0x84a7a296a964a86363a763a4a67497648473)) = box11138_6_gram13_run0 := by decide +kernel

private theorem box11138_6_gram13_run : box11138_6_gram12_left.bind (run row11138Orientation.signs 9 0x84a7a296a964a86363a763a4a67497648473) = box11138_6_gram13_run0 :=
  box11138_6_gram13_run0_eq

private def box11138_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram13_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11138_6_gram13_left : Option (Grid 12) := box11138_6_gram13_leftRows.map Grid.ofRows
private theorem box11138_6_gram13_left_eq : splitChild? row11138Orientation.signs box11138_6_gram13_run0 0 0 3 4 (30267114108055) false = box11138_6_gram13_left := by decide +kernel

private def box11138_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram13_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11138_6_gram13_right : Option (Grid 12) := box11138_6_gram13_rightRows.map Grid.ofRows
private theorem box11138_6_gram13_right_eq : splitChild? row11138Orientation.signs box11138_6_gram13_run0 0 0 3 4 (30267114108055) true = box11138_6_gram13_right := by decide +kernel

private def box11138_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram13_left.bind (run row11138Orientation.signs 12 0x9364638484b998a7a8438473a243324084b998a7a8434031))).map Grid.toRows)
private def box11138_6_gram14_run0 : Option (Grid 12) := box11138_6_gram14_run0Rows.map Grid.ofRows
private theorem box11138_6_gram14_run0_eq : (box11138_6_gram13_left.bind (run row11138Orientation.signs 12 0x9364638484b998a7a8438473a243324084b998a7a8434031)) = box11138_6_gram14_run0 := by decide +kernel

private theorem box11138_6_gram14_run : box11138_6_gram13_left.bind (run row11138Orientation.signs 12 0x9364638484b998a7a8438473a243324084b998a7a8434031) = box11138_6_gram14_run0 :=
  box11138_6_gram14_run0_eq

private def box11138_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram14_run0 0 0 4 7 (-156024981942011) false).map Grid.toRows)
private def box11138_6_gram14_left : Option (Grid 12) := box11138_6_gram14_leftRows.map Grid.ofRows
private theorem box11138_6_gram14_left_eq : splitChild? row11138Orientation.signs box11138_6_gram14_run0 0 0 4 7 (-156024981942011) false = box11138_6_gram14_left := by decide +kernel

private def box11138_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram14_run0 0 0 4 7 (-156024981942011) true).map Grid.toRows)
private def box11138_6_gram14_right : Option (Grid 12) := box11138_6_gram14_rightRows.map Grid.ofRows
private theorem box11138_6_gram14_right_eq : splitChild? row11138Orientation.signs box11138_6_gram14_run0 0 0 4 7 (-156024981942011) true = box11138_6_gram14_right := by decide +kernel

private def box11138_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram14_left.bind (run row11138Orientation.signs 24 0xb29898a792a69286a2b5b2a582b4b284a964a8648264ba93b493a843b243824384b9b39898a7a974a674937497648473))).map Grid.toRows)
private def box11138_6_gram15_run0 : Option (Grid 12) := box11138_6_gram15_run0Rows.map Grid.ofRows
private theorem box11138_6_gram15_run0_eq : (box11138_6_gram14_left.bind (run row11138Orientation.signs 24 0xb29898a792a69286a2b5b2a582b4b284a964a8648264ba93b493a843b243824384b9b39898a7a974a674937497648473)) = box11138_6_gram15_run0 := by decide +kernel

private theorem box11138_6_gram15_run : box11138_6_gram14_left.bind (run row11138Orientation.signs 24 0xb29898a792a69286a2b5b2a582b4b284a964a8648264ba93b493a843b243824384b9b39898a7a974a674937497648473) = box11138_6_gram15_run0 :=
  box11138_6_gram15_run0_eq

def box11138_6_gram15 : Tree 12 := .close 24 0xb29898a792a69286a2b5b2a582b4b284a964a8648264ba93b493a843b243824384b9b39898a7a974a674937497648473
private theorem box11138_6_gram15_checked : box11138_6_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram15_run (by decide +kernel)

private def box11138_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram14_right.bind (run row11138Orientation.signs 14 0x32b4b384b284b493b2438243b39898a7937693746374a86497648473))).map Grid.toRows)
private def box11138_6_gram16_run0 : Option (Grid 12) := box11138_6_gram16_run0Rows.map Grid.ofRows
private theorem box11138_6_gram16_run0_eq : (box11138_6_gram14_right.bind (run row11138Orientation.signs 14 0x32b4b384b284b493b2438243b39898a7937693746374a86497648473)) = box11138_6_gram16_run0 := by decide +kernel

private theorem box11138_6_gram16_run : box11138_6_gram14_right.bind (run row11138Orientation.signs 14 0x32b4b384b284b493b2438243b39898a7937693746374a86497648473) = box11138_6_gram16_run0 :=
  box11138_6_gram16_run0_eq

def box11138_6_gram16 : Tree 12 := .close 14 0x32b4b384b284b493b2438243b39898a7937693746374a86497648473
private theorem box11138_6_gram16_checked : box11138_6_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram16_run (by decide +kernel)

def box11138_6_gram14 : Tree 12 := .split 12 0x9364638484b998a7a8438473a243324084b998a7a8434031 4 7 (-156024981942011) box11138_6_gram15 box11138_6_gram16
private theorem box11138_6_gram14_checked : box11138_6_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram14_run box11138_6_gram14_left_eq box11138_6_gram14_right_eq box11138_6_gram15_checked box11138_6_gram16_checked

private def box11138_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram13_right.bind (run row11138Orientation.signs 29 0x82b5b2a5ba93b2438243854084b9b39898a7b493a843804354a250a29372b39898a784a772a3a843a243924332409374a86493648473a0434031))).map Grid.toRows)
private def box11138_6_gram17_run0 : Option (Grid 12) := box11138_6_gram17_run0Rows.map Grid.ofRows
private theorem box11138_6_gram17_run0_eq : (box11138_6_gram13_right.bind (run row11138Orientation.signs 29 0x82b5b2a5ba93b2438243854084b9b39898a7b493a843804354a250a29372b39898a784a772a3a843a243924332409374a86493648473a0434031)) = box11138_6_gram17_run0 := by decide +kernel

private theorem box11138_6_gram17_run : box11138_6_gram13_right.bind (run row11138Orientation.signs 29 0x82b5b2a5ba93b2438243854084b9b39898a7b493a843804354a250a29372b39898a784a772a3a843a243924332409374a86493648473a0434031) = box11138_6_gram17_run0 :=
  box11138_6_gram17_run0_eq

def box11138_6_gram17 : Tree 12 := .close 29 0x82b5b2a5ba93b2438243854084b9b39898a7b493a843804354a250a29372b39898a784a772a3a843a243924332409374a86493648473a0434031
private theorem box11138_6_gram17_checked : box11138_6_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram17_run (by decide +kernel)

def box11138_6_gram13 : Tree 12 := .split 9 0x84a7a296a964a86363a763a4a67497648473 3 4 (30267114108055) box11138_6_gram14 box11138_6_gram17
private theorem box11138_6_gram13_checked : box11138_6_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram13_run box11138_6_gram13_left_eq box11138_6_gram13_right_eq box11138_6_gram14_checked box11138_6_gram17_checked

private def box11138_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram12_right.bind (run row11138Orientation.signs 9 0x84a7a863b4a963749274a96463a4a6749764))).map Grid.toRows)
private def box11138_6_gram18_run0 : Option (Grid 12) := box11138_6_gram18_run0Rows.map Grid.ofRows
private theorem box11138_6_gram18_run0_eq : (box11138_6_gram12_right.bind (run row11138Orientation.signs 9 0x84a7a863b4a963749274a96463a4a6749764)) = box11138_6_gram18_run0 := by decide +kernel

private theorem box11138_6_gram18_run : box11138_6_gram12_right.bind (run row11138Orientation.signs 9 0x84a7a863b4a963749274a96463a4a6749764) = box11138_6_gram18_run0 :=
  box11138_6_gram18_run0_eq

private def box11138_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram18_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11138_6_gram18_left : Option (Grid 12) := box11138_6_gram18_leftRows.map Grid.ofRows
private theorem box11138_6_gram18_left_eq : splitChild? row11138Orientation.signs box11138_6_gram18_run0 0 0 3 4 (30267114108055) false = box11138_6_gram18_left := by decide +kernel

private def box11138_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram18_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11138_6_gram18_right : Option (Grid 12) := box11138_6_gram18_rightRows.map Grid.ofRows
private theorem box11138_6_gram18_right_eq : splitChild? row11138Orientation.signs box11138_6_gram18_run0 0 0 3 4 (30267114108055) true = box11138_6_gram18_right := by decide +kernel

private def box11138_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram18_left.bind (run row11138Orientation.signs 16 0x82b4b284b493427382439372726132402130b384328493749364826484734031))).map Grid.toRows)
private def box11138_6_gram19_run0 : Option (Grid 12) := box11138_6_gram19_run0Rows.map Grid.ofRows
private theorem box11138_6_gram19_run0_eq : (box11138_6_gram18_left.bind (run row11138Orientation.signs 16 0x82b4b284b493427382439372726132402130b384328493749364826484734031)) = box11138_6_gram19_run0 := by decide +kernel

private theorem box11138_6_gram19_run : box11138_6_gram18_left.bind (run row11138Orientation.signs 16 0x82b4b284b493427382439372726132402130b384328493749364826484734031) = box11138_6_gram19_run0 :=
  box11138_6_gram19_run0_eq

def box11138_6_gram19 : Tree 12 := .close 16 0x82b4b284b493427382439372726132402130b384328493749364826484734031
private theorem box11138_6_gram19_checked : box11138_6_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram19_run (by decide +kernel)

private def box11138_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram18_right.bind (run row11138Orientation.signs 6 0x726372436342324032644031))).map Grid.toRows)
private def box11138_6_gram20_run0 : Option (Grid 12) := box11138_6_gram20_run0Rows.map Grid.ofRows
private theorem box11138_6_gram20_run0_eq : (box11138_6_gram18_right.bind (run row11138Orientation.signs 6 0x726372436342324032644031)) = box11138_6_gram20_run0 := by decide +kernel

private theorem box11138_6_gram20_run : box11138_6_gram18_right.bind (run row11138Orientation.signs 6 0x726372436342324032644031) = box11138_6_gram20_run0 :=
  box11138_6_gram20_run0_eq

def box11138_6_gram20 : Tree 12 := .close 6 0x726372436342324032644031
private theorem box11138_6_gram20_checked : box11138_6_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram20_run (by decide +kernel)

def box11138_6_gram18 : Tree 12 := .split 9 0x84a7a863b4a963749274a96463a4a6749764 3 4 (30267114108055) box11138_6_gram19 box11138_6_gram20
private theorem box11138_6_gram18_checked : box11138_6_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram18_run box11138_6_gram18_left_eq box11138_6_gram18_right_eq box11138_6_gram19_checked box11138_6_gram20_checked

def box11138_6_gram12 : Tree 12 := .split 4 0x827372a332404031 4 7 (-145955191433004) box11138_6_gram13 box11138_6_gram18
private theorem box11138_6_gram12_checked : box11138_6_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram12_run box11138_6_gram12_left_eq box11138_6_gram12_right_eq box11138_6_gram13_checked box11138_6_gram18_checked

private def box11138_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram11_right.bind (run row11138Orientation.signs 12 0x8043726184a772a38273a863a243634232408473a0434031))).map Grid.toRows)
private def box11138_6_gram21_run0 : Option (Grid 12) := box11138_6_gram21_run0Rows.map Grid.ofRows
private theorem box11138_6_gram21_run0_eq : (box11138_6_gram11_right.bind (run row11138Orientation.signs 12 0x8043726184a772a38273a863a243634232408473a0434031)) = box11138_6_gram21_run0 := by decide +kernel

private theorem box11138_6_gram21_run : box11138_6_gram11_right.bind (run row11138Orientation.signs 12 0x8043726184a772a38273a863a243634232408473a0434031) = box11138_6_gram21_run0 :=
  box11138_6_gram21_run0_eq

private def box11138_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram21_run0 0 0 4 7 (-145955191433004) false).map Grid.toRows)
private def box11138_6_gram21_left : Option (Grid 12) := box11138_6_gram21_leftRows.map Grid.ofRows
private theorem box11138_6_gram21_left_eq : splitChild? row11138Orientation.signs box11138_6_gram21_run0 0 0 4 7 (-145955191433004) false = box11138_6_gram21_left := by decide +kernel

private def box11138_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram21_run0 0 0 4 7 (-145955191433004) true).map Grid.toRows)
private def box11138_6_gram21_right : Option (Grid 12) := box11138_6_gram21_rightRows.map Grid.ofRows
private theorem box11138_6_gram21_right_eq : splitChild? row11138Orientation.signs box11138_6_gram21_run0 0 0 4 7 (-145955191433004) true = box11138_6_gram21_right := by decide +kernel

private def box11138_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram21_left.bind (run row11138Orientation.signs 28 0x82b992b898a7b2a5ba93a863b243b482b3426342928642868264b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473))).map Grid.toRows)
private def box11138_6_gram22_run0 : Option (Grid 12) := box11138_6_gram22_run0Rows.map Grid.ofRows
private theorem box11138_6_gram22_run0_eq : (box11138_6_gram21_left.bind (run row11138Orientation.signs 28 0x82b992b898a7b2a5ba93a863b243b482b3426342928642868264b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473)) = box11138_6_gram22_run0 := by decide +kernel

private theorem box11138_6_gram22_run : box11138_6_gram21_left.bind (run row11138Orientation.signs 28 0x82b992b898a7b2a5ba93a863b243b482b3426342928642868264b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473) = box11138_6_gram22_run0 :=
  box11138_6_gram22_run0_eq

def box11138_6_gram22 : Tree 12 := .close 28 0x82b992b898a7b2a5ba93a863b243b482b3426342928642868264b493b243824384b9b4a9b39898a7a9649364a86363a7a674937497648473
private theorem box11138_6_gram22_checked : box11138_6_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram22_run (by decide +kernel)

private def box11138_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram21_right.bind (run row11138Orientation.signs 32 0x842084b982b992b882b5b24382438043b48284628540824084b9b4a9b39898a793a7a964b2548273a863804354a250a2937284629362634250428240324084a7a2969276427663a4a974a6749764))).map Grid.toRows)
private def box11138_6_gram23_run0 : Option (Grid 12) := box11138_6_gram23_run0Rows.map Grid.ofRows
private theorem box11138_6_gram23_run0_eq : (box11138_6_gram21_right.bind (run row11138Orientation.signs 32 0x842084b982b992b882b5b24382438043b48284628540824084b9b4a9b39898a793a7a964b2548273a863804354a250a2937284629362634250428240324084a7a2969276427663a4a974a6749764)) = box11138_6_gram23_run0 := by decide +kernel

private def box11138_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram23_run0.bind (run row11138Orientation.signs 7 0x842084b982b992b882b5b2438243))).map Grid.toRows)
private def box11138_6_gram23_run32 : Option (Grid 12) := box11138_6_gram23_run32Rows.map Grid.ofRows
private theorem box11138_6_gram23_run32_eq : (box11138_6_gram23_run0.bind (run row11138Orientation.signs 7 0x842084b982b992b882b5b2438243)) = box11138_6_gram23_run32 := by decide +kernel

private theorem box11138_6_gram23_run : box11138_6_gram21_right.bind (run row11138Orientation.signs 39 0x842084b982b992b882b5b24382438043b48284628540824084b9b4a9b39898a793a7a964b2548273a863804354a250a2937284629362634250428240324084a7a2969276427663a4a974a6749764) = box11138_6_gram23_run32 :=
  run_from_eq row11138Orientation.signs 32 7 0x842084b982b992b882b5b24382438043b48284628540824084b9b4a9b39898a793a7a964b2548273a863804354a250a2937284629362634250428240324084a7a2969276427663a4a974a6749764 box11138_6_gram23_run0_eq (box11138_6_gram23_run32_eq)

def box11138_6_gram23 : Tree 12 := .close 39 0x842084b982b992b882b5b24382438043b48284628540824084b9b4a9b39898a793a7a964b2548273a863804354a250a2937284629362634250428240324084a7a2969276427663a4a974a6749764
private theorem box11138_6_gram23_checked : box11138_6_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram23_run (by decide +kernel)

def box11138_6_gram21 : Tree 12 := .split 12 0x8043726184a772a38273a863a243634232408473a0434031 4 7 (-145955191433004) box11138_6_gram22 box11138_6_gram23
private theorem box11138_6_gram21_checked : box11138_6_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram21_run box11138_6_gram21_left_eq box11138_6_gram21_right_eq box11138_6_gram22_checked box11138_6_gram23_checked

def box11138_6_gram11 : Tree 12 := .split 1 0xa674 3 4 (40470120130132) box11138_6_gram12 box11138_6_gram21
private theorem box11138_6_gram11_checked : box11138_6_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram11_run box11138_6_gram11_left_eq box11138_6_gram11_right_eq box11138_6_gram12_checked box11138_6_gram21_checked

def box11138_6_gram3 : Tree 12 := .split 0 0x0 4 7 (-166094772451017) box11138_6_gram4 box11138_6_gram11
private theorem box11138_6_gram3_checked : box11138_6_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram3_run box11138_6_gram3_left_eq box11138_6_gram3_right_eq box11138_6_gram4_checked box11138_6_gram11_checked

private def box11138_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram2_right.bind (run row11138Orientation.signs 6 0x8273a8637263634232404031))).map Grid.toRows)
private def box11138_6_gram24_run0 : Option (Grid 12) := box11138_6_gram24_run0Rows.map Grid.ofRows
private theorem box11138_6_gram24_run0_eq : (box11138_6_gram2_right.bind (run row11138Orientation.signs 6 0x8273a8637263634232404031)) = box11138_6_gram24_run0 := by decide +kernel

private theorem box11138_6_gram24_run : box11138_6_gram2_right.bind (run row11138Orientation.signs 6 0x8273a8637263634232404031) = box11138_6_gram24_run0 :=
  box11138_6_gram24_run0_eq

private def box11138_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram24_run0 0 0 4 7 (-148116088926889) false).map Grid.toRows)
private def box11138_6_gram24_left : Option (Grid 12) := box11138_6_gram24_leftRows.map Grid.ofRows
private theorem box11138_6_gram24_left_eq : splitChild? row11138Orientation.signs box11138_6_gram24_run0 0 0 4 7 (-148116088926889) false = box11138_6_gram24_left := by decide +kernel

private def box11138_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram24_run0 0 0 4 7 (-148116088926889) true).map Grid.toRows)
private def box11138_6_gram24_right : Option (Grid 12) := box11138_6_gram24_rightRows.map Grid.ofRows
private theorem box11138_6_gram24_right_eq : splitChild? row11138Orientation.signs box11138_6_gram24_run0 0 0 4 7 (-148116088926889) true = box11138_6_gram24_right := by decide +kernel

private def box11138_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram24_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_6_gram25_run0 : Option (Grid 12) := box11138_6_gram25_run0Rows.map Grid.ofRows
private theorem box11138_6_gram25_run0_eq : (box11138_6_gram24_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_6_gram25_run0 := by decide +kernel

private theorem box11138_6_gram25_run : box11138_6_gram24_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_6_gram25_run0 :=
  box11138_6_gram25_run0_eq

def box11138_6_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_6_gram25_checked : box11138_6_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram25_run (by decide +kernel)

private def box11138_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram24_right.bind (run row11138Orientation.signs 19 0x92864286608482408462824084b9b4a9b39898a786a793a7a964a86384a763a7a67493749764))).map Grid.toRows)
private def box11138_6_gram26_run0 : Option (Grid 12) := box11138_6_gram26_run0Rows.map Grid.ofRows
private theorem box11138_6_gram26_run0_eq : (box11138_6_gram24_right.bind (run row11138Orientation.signs 19 0x92864286608482408462824084b9b4a9b39898a786a793a7a964a86384a763a7a67493749764)) = box11138_6_gram26_run0 := by decide +kernel

private theorem box11138_6_gram26_run : box11138_6_gram24_right.bind (run row11138Orientation.signs 19 0x92864286608482408462824084b9b4a9b39898a786a793a7a964a86384a763a7a67493749764) = box11138_6_gram26_run0 :=
  box11138_6_gram26_run0_eq

private def box11138_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram26_run0 0 0 3 4 (81282144218442) false).map Grid.toRows)
private def box11138_6_gram26_left : Option (Grid 12) := box11138_6_gram26_leftRows.map Grid.ofRows
private theorem box11138_6_gram26_left_eq : splitChild? row11138Orientation.signs box11138_6_gram26_run0 0 0 3 4 (81282144218442) false = box11138_6_gram26_left := by decide +kernel

private def box11138_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram26_run0 0 0 3 4 (81282144218442) true).map Grid.toRows)
private def box11138_6_gram26_right : Option (Grid 12) := box11138_6_gram26_rightRows.map Grid.ofRows
private theorem box11138_6_gram26_right_eq : splitChild? row11138Orientation.signs box11138_6_gram26_run0 0 0 3 4 (81282144218442) true = box11138_6_gram26_right := by decide +kernel

private def box11138_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram26_left.bind (run row11138Orientation.signs 20 0x73b8b794b394b493b482b34293408240324042868264b4938473b243824380439062604240313240))).map Grid.toRows)
private def box11138_6_gram27_run0 : Option (Grid 12) := box11138_6_gram27_run0Rows.map Grid.ofRows
private theorem box11138_6_gram27_run0_eq : (box11138_6_gram26_left.bind (run row11138Orientation.signs 20 0x73b8b794b394b493b482b34293408240324042868264b4938473b243824380439062604240313240)) = box11138_6_gram27_run0 := by decide +kernel

private theorem box11138_6_gram27_run : box11138_6_gram26_left.bind (run row11138Orientation.signs 20 0x73b8b794b394b493b482b34293408240324042868264b4938473b243824380439062604240313240) = box11138_6_gram27_run0 :=
  box11138_6_gram27_run0_eq

def box11138_6_gram27 : Tree 12 := .close 20 0x73b8b794b394b493b482b34293408240324042868264b4938473b243824380439062604240313240
private theorem box11138_6_gram27_checked : box11138_6_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram27_run (by decide +kernel)

private def box11138_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram26_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_6_gram28_run0 : Option (Grid 12) := box11138_6_gram28_run0Rows.map Grid.ofRows
private theorem box11138_6_gram28_run0_eq : (box11138_6_gram26_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_6_gram28_run0 := by decide +kernel

private theorem box11138_6_gram28_run : box11138_6_gram26_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_6_gram28_run0 :=
  box11138_6_gram28_run0_eq

def box11138_6_gram28 : Tree 12 := .close 1 0x7043
private theorem box11138_6_gram28_checked : box11138_6_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram28_run (by decide +kernel)

def box11138_6_gram26 : Tree 12 := .split 19 0x92864286608482408462824084b9b4a9b39898a786a793a7a964a86384a763a7a67493749764 3 4 (81282144218442) box11138_6_gram27 box11138_6_gram28
private theorem box11138_6_gram26_checked : box11138_6_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram26_run box11138_6_gram26_left_eq box11138_6_gram26_right_eq box11138_6_gram27_checked box11138_6_gram28_checked

def box11138_6_gram24 : Tree 12 := .split 6 0x8273a8637263634232404031 4 7 (-148116088926889) box11138_6_gram25 box11138_6_gram26
private theorem box11138_6_gram24_checked : box11138_6_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram24_run box11138_6_gram24_left_eq box11138_6_gram24_right_eq box11138_6_gram25_checked box11138_6_gram26_checked

def box11138_6_gram2 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11138_6_gram3 box11138_6_gram24
private theorem box11138_6_gram2_checked : box11138_6_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram2_run box11138_6_gram2_left_eq box11138_6_gram2_right_eq box11138_6_gram3_checked box11138_6_gram24_checked

private def box11138_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram1_right.bind (run row11138Orientation.signs 2 0x72a47264))).map Grid.toRows)
private def box11138_6_gram29_run0 : Option (Grid 12) := box11138_6_gram29_run0Rows.map Grid.ofRows
private theorem box11138_6_gram29_run0_eq : (box11138_6_gram1_right.bind (run row11138Orientation.signs 2 0x72a47264)) = box11138_6_gram29_run0 := by decide +kernel

private theorem box11138_6_gram29_run : box11138_6_gram1_right.bind (run row11138Orientation.signs 2 0x72a47264) = box11138_6_gram29_run0 :=
  box11138_6_gram29_run0_eq

private def box11138_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram29_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11138_6_gram29_left : Option (Grid 12) := box11138_6_gram29_leftRows.map Grid.ofRows
private theorem box11138_6_gram29_left_eq : splitChild? row11138Orientation.signs box11138_6_gram29_run0 0 0 3 4 (60876132174287) false = box11138_6_gram29_left := by decide +kernel

private def box11138_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram29_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11138_6_gram29_right : Option (Grid 12) := box11138_6_gram29_rightRows.map Grid.ofRows
private theorem box11138_6_gram29_right_eq : splitChild? row11138Orientation.signs box11138_6_gram29_run0 0 0 3 4 (60876132174287) true = box11138_6_gram29_right := by decide +kernel

private def box11138_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram29_left.bind (run row11138Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11138_6_gram30_run0 : Option (Grid 12) := box11138_6_gram30_run0Rows.map Grid.ofRows
private theorem box11138_6_gram30_run0_eq : (box11138_6_gram29_left.bind (run row11138Orientation.signs 2 0x32404031)) = box11138_6_gram30_run0 := by decide +kernel

private theorem box11138_6_gram30_run : box11138_6_gram29_left.bind (run row11138Orientation.signs 2 0x32404031) = box11138_6_gram30_run0 :=
  box11138_6_gram30_run0_eq

private def box11138_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram30_run0 0 0 4 7 (-85536448378965) false).map Grid.toRows)
private def box11138_6_gram30_left : Option (Grid 12) := box11138_6_gram30_leftRows.map Grid.ofRows
private theorem box11138_6_gram30_left_eq : splitChild? row11138Orientation.signs box11138_6_gram30_run0 0 0 4 7 (-85536448378965) false = box11138_6_gram30_left := by decide +kernel

private def box11138_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram30_run0 0 0 4 7 (-85536448378965) true).map Grid.toRows)
private def box11138_6_gram30_right : Option (Grid 12) := box11138_6_gram30_rightRows.map Grid.ofRows
private theorem box11138_6_gram30_right_eq : splitChild? row11138Orientation.signs box11138_6_gram30_run0 0 0 4 7 (-85536448378965) true = box11138_6_gram30_right := by decide +kernel

private def box11138_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram30_left.bind (run row11138Orientation.signs 2 0xa6747264))).map Grid.toRows)
private def box11138_6_gram31_run0 : Option (Grid 12) := box11138_6_gram31_run0Rows.map Grid.ofRows
private theorem box11138_6_gram31_run0_eq : (box11138_6_gram30_left.bind (run row11138Orientation.signs 2 0xa6747264)) = box11138_6_gram31_run0 := by decide +kernel

private theorem box11138_6_gram31_run : box11138_6_gram30_left.bind (run row11138Orientation.signs 2 0xa6747264) = box11138_6_gram31_run0 :=
  box11138_6_gram31_run0_eq

private def box11138_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram31_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11138_6_gram31_left : Option (Grid 12) := box11138_6_gram31_leftRows.map Grid.ofRows
private theorem box11138_6_gram31_left_eq : splitChild? row11138Orientation.signs box11138_6_gram31_run0 0 0 3 4 (40470120130132) false = box11138_6_gram31_left := by decide +kernel

private def box11138_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram31_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11138_6_gram31_right : Option (Grid 12) := box11138_6_gram31_rightRows.map Grid.ofRows
private theorem box11138_6_gram31_right_eq : splitChild? row11138Orientation.signs box11138_6_gram31_run0 0 0 3 4 (40470120130132) true = box11138_6_gram31_right := by decide +kernel

private def box11138_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram31_left.bind (run row11138Orientation.signs 5 0x32767243324063a44031))).map Grid.toRows)
private def box11138_6_gram32_run0 : Option (Grid 12) := box11138_6_gram32_run0Rows.map Grid.ofRows
private theorem box11138_6_gram32_run0_eq : (box11138_6_gram31_left.bind (run row11138Orientation.signs 5 0x32767243324063a44031)) = box11138_6_gram32_run0 := by decide +kernel

private theorem box11138_6_gram32_run : box11138_6_gram31_left.bind (run row11138Orientation.signs 5 0x32767243324063a44031) = box11138_6_gram32_run0 :=
  box11138_6_gram32_run0_eq

def box11138_6_gram32 : Tree 12 := .close 5 0x32767243324063a44031
private theorem box11138_6_gram32_checked : box11138_6_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram32_run (by decide +kernel)

private def box11138_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram31_right.bind (run row11138Orientation.signs 8 0x327472a342a3a273a243724332404031))).map Grid.toRows)
private def box11138_6_gram33_run0 : Option (Grid 12) := box11138_6_gram33_run0Rows.map Grid.ofRows
private theorem box11138_6_gram33_run0_eq : (box11138_6_gram31_right.bind (run row11138Orientation.signs 8 0x327472a342a3a273a243724332404031)) = box11138_6_gram33_run0 := by decide +kernel

private theorem box11138_6_gram33_run : box11138_6_gram31_right.bind (run row11138Orientation.signs 8 0x327472a342a3a273a243724332404031) = box11138_6_gram33_run0 :=
  box11138_6_gram33_run0_eq

def box11138_6_gram33 : Tree 12 := .close 8 0x327472a342a3a273a243724332404031
private theorem box11138_6_gram33_checked : box11138_6_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram33_run (by decide +kernel)

def box11138_6_gram31 : Tree 12 := .split 2 0xa6747264 3 4 (40470120130132) box11138_6_gram32 box11138_6_gram33
private theorem box11138_6_gram31_checked : box11138_6_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram31_run box11138_6_gram31_left_eq box11138_6_gram31_right_eq box11138_6_gram32_checked box11138_6_gram33_checked

private def box11138_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram30_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243))).map Grid.toRows)
private def box11138_6_gram34_run0 : Option (Grid 12) := box11138_6_gram34_run0Rows.map Grid.ofRows
private theorem box11138_6_gram34_run0_eq : (box11138_6_gram30_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243)) = box11138_6_gram34_run0 := by decide +kernel

private theorem box11138_6_gram34_run : box11138_6_gram30_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243) = box11138_6_gram34_run0 :=
  box11138_6_gram34_run0_eq

def box11138_6_gram34 : Tree 12 := .close 4 0x32a4a27432747243
private theorem box11138_6_gram34_checked : box11138_6_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram34_run (by decide +kernel)

def box11138_6_gram30 : Tree 12 := .split 2 0x32404031 4 7 (-85536448378965) box11138_6_gram31 box11138_6_gram34
private theorem box11138_6_gram30_checked : box11138_6_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram30_run box11138_6_gram30_left_eq box11138_6_gram30_right_eq box11138_6_gram31_checked box11138_6_gram34_checked

private def box11138_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram29_right.bind (run row11138Orientation.signs 9 0x2130427672a3214370427032324084314031))).map Grid.toRows)
private def box11138_6_gram35_run0 : Option (Grid 12) := box11138_6_gram35_run0Rows.map Grid.ofRows
private theorem box11138_6_gram35_run0_eq : (box11138_6_gram29_right.bind (run row11138Orientation.signs 9 0x2130427672a3214370427032324084314031)) = box11138_6_gram35_run0 := by decide +kernel

private theorem box11138_6_gram35_run : box11138_6_gram29_right.bind (run row11138Orientation.signs 9 0x2130427672a3214370427032324084314031) = box11138_6_gram35_run0 :=
  box11138_6_gram35_run0_eq

private def box11138_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram35_run0 0 0 4 7 (-85536448378965) false).map Grid.toRows)
private def box11138_6_gram35_left : Option (Grid 12) := box11138_6_gram35_leftRows.map Grid.ofRows
private theorem box11138_6_gram35_left_eq : splitChild? row11138Orientation.signs box11138_6_gram35_run0 0 0 4 7 (-85536448378965) false = box11138_6_gram35_left := by decide +kernel

private def box11138_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram35_run0 0 0 4 7 (-85536448378965) true).map Grid.toRows)
private def box11138_6_gram35_right : Option (Grid 12) := box11138_6_gram35_rightRows.map Grid.ofRows
private theorem box11138_6_gram35_right_eq : splitChild? row11138Orientation.signs box11138_6_gram35_run0 0 0 4 7 (-85536448378965) true = box11138_6_gram35_right := by decide +kernel

private def box11138_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram35_left.bind (run row11138Orientation.signs 11 0x84628240846282408462824084628273a67497647264))).map Grid.toRows)
private def box11138_6_gram36_run0 : Option (Grid 12) := box11138_6_gram36_run0Rows.map Grid.ofRows
private theorem box11138_6_gram36_run0_eq : (box11138_6_gram35_left.bind (run row11138Orientation.signs 11 0x84628240846282408462824084628273a67497647264)) = box11138_6_gram36_run0 := by decide +kernel

private theorem box11138_6_gram36_run : box11138_6_gram35_left.bind (run row11138Orientation.signs 11 0x84628240846282408462824084628273a67497647264) = box11138_6_gram36_run0 :=
  box11138_6_gram36_run0_eq

private def box11138_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram36_run0 0 0 3 4 (81282144218442) false).map Grid.toRows)
private def box11138_6_gram36_left : Option (Grid 12) := box11138_6_gram36_leftRows.map Grid.ofRows
private theorem box11138_6_gram36_left_eq : splitChild? row11138Orientation.signs box11138_6_gram36_run0 0 0 3 4 (81282144218442) false = box11138_6_gram36_left := by decide +kernel

private def box11138_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram36_run0 0 0 3 4 (81282144218442) true).map Grid.toRows)
private def box11138_6_gram36_right : Option (Grid 12) := box11138_6_gram36_rightRows.map Grid.ofRows
private theorem box11138_6_gram36_right_eq : splitChild? row11138Orientation.signs box11138_6_gram36_run0 0 0 3 4 (81282144218442) true = box11138_6_gram36_right := by decide +kernel

private def box11138_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram36_left.bind (run row11138Orientation.signs 32 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074a964a264726472a38273a863a243906263426042a6323240427663a49264726472a3a263a24393626342603232404276927472a3a243a0438462403182403240))).map Grid.toRows)
private def box11138_6_gram37_run0 : Option (Grid 12) := box11138_6_gram37_run0Rows.map Grid.ofRows
private theorem box11138_6_gram37_run0_eq : (box11138_6_gram36_left.bind (run row11138Orientation.signs 32 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074a964a264726472a38273a863a243906263426042a6323240427663a49264726472a3a263a24393626342603232404276927472a3a243a0438462403182403240)) = box11138_6_gram37_run0 := by decide +kernel

private def box11138_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram37_run0.bind (run row11138Orientation.signs 25 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074))).map Grid.toRows)
private def box11138_6_gram37_run32 : Option (Grid 12) := box11138_6_gram37_run32Rows.map Grid.ofRows
private theorem box11138_6_gram37_run32_eq : (box11138_6_gram37_run0.bind (run row11138Orientation.signs 25 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074)) = box11138_6_gram37_run32 := by decide +kernel

private theorem box11138_6_gram37_run : box11138_6_gram36_left.bind (run row11138Orientation.signs 57 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074a964a264726472a38273a863a243906263426042a6323240427663a49264726472a3a263a24393626342603232404276927472a3a243a0438462403182403240) = box11138_6_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 25 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074a964a264726472a38273a863a243906263426042a6323240427663a49264726472a3a263a24393626342603232404276927472a3a243a0438462403182403240 box11138_6_gram37_run0_eq (box11138_6_gram37_run32_eq)

private def box11138_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram37_run32 0 0 4 7 (-105676029396978) false).map Grid.toRows)
private def box11138_6_gram37_left : Option (Grid 12) := box11138_6_gram37_leftRows.map Grid.ofRows
private theorem box11138_6_gram37_left_eq : splitChild? row11138Orientation.signs box11138_6_gram37_run32 0 0 4 7 (-105676029396978) false = box11138_6_gram37_left := by decide +kernel

private def box11138_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram37_run32 0 0 4 7 (-105676029396978) true).map Grid.toRows)
private def box11138_6_gram37_right : Option (Grid 12) := box11138_6_gram37_rightRows.map Grid.ofRows
private theorem box11138_6_gram37_right_eq : splitChild? row11138Orientation.signs box11138_6_gram37_run32 0 0 4 7 (-105676029396978) true = box11138_6_gram37_right := by decide +kernel

private def box11138_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram37_left.bind (run row11138Orientation.signs 19 0x43b993b8b39898a793a7b394a964a864b493b48284629340824084b9b39898a786a7a6749764))).map Grid.toRows)
private def box11138_6_gram38_run0 : Option (Grid 12) := box11138_6_gram38_run0Rows.map Grid.ofRows
private theorem box11138_6_gram38_run0_eq : (box11138_6_gram37_left.bind (run row11138Orientation.signs 19 0x43b993b8b39898a793a7b394a964a864b493b48284629340824084b9b39898a786a7a6749764)) = box11138_6_gram38_run0 := by decide +kernel

private theorem box11138_6_gram38_run : box11138_6_gram37_left.bind (run row11138Orientation.signs 19 0x43b993b8b39898a793a7b394a964a864b493b48284629340824084b9b39898a786a7a6749764) = box11138_6_gram38_run0 :=
  box11138_6_gram38_run0_eq

def box11138_6_gram38 : Tree 12 := .close 19 0x43b993b8b39898a793a7b394a964a864b493b48284629340824084b9b39898a786a7a6749764
private theorem box11138_6_gram38_checked : box11138_6_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram38_run (by decide +kernel)

private def box11138_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram37_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_6_gram39_run0 : Option (Grid 12) := box11138_6_gram39_run0Rows.map Grid.ofRows
private theorem box11138_6_gram39_run0_eq : (box11138_6_gram37_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_6_gram39_run0 := by decide +kernel

private theorem box11138_6_gram39_run : box11138_6_gram37_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_6_gram39_run0 :=
  box11138_6_gram39_run0_eq

def box11138_6_gram39 : Tree 12 := .close 1 0x7043
private theorem box11138_6_gram39_checked : box11138_6_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram39_run (by decide +kernel)

def box11138_6_gram37 : Tree 12 := .split 57 0xb2439062b39898a760a4a8409340b4a993a7a097a9649264827384637042a63284328240324084b998a786a7427663a49074a964a264726472a38273a863a243906263426042a6323240427663a49264726472a3a263a24393626342603232404276927472a3a243a0438462403182403240 4 7 (-105676029396978) box11138_6_gram38 box11138_6_gram39
private theorem box11138_6_gram37_checked : box11138_6_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram37_run box11138_6_gram37_left_eq box11138_6_gram37_right_eq box11138_6_gram38_checked box11138_6_gram39_checked

private def box11138_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram36_right.bind (run row11138Orientation.signs 30 0x72648273a263324042318240213084a784626342a8408240324084a77264827384624231a84082402130846282403240a1408143a043843142314031))).map Grid.toRows)
private def box11138_6_gram40_run0 : Option (Grid 12) := box11138_6_gram40_run0Rows.map Grid.ofRows
private theorem box11138_6_gram40_run0_eq : (box11138_6_gram36_right.bind (run row11138Orientation.signs 30 0x72648273a263324042318240213084a784626342a8408240324084a77264827384624231a84082402130846282403240a1408143a043843142314031)) = box11138_6_gram40_run0 := by decide +kernel

private theorem box11138_6_gram40_run : box11138_6_gram36_right.bind (run row11138Orientation.signs 30 0x72648273a263324042318240213084a784626342a8408240324084a77264827384624231a84082402130846282403240a1408143a043843142314031) = box11138_6_gram40_run0 :=
  box11138_6_gram40_run0_eq

private def box11138_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram40_run0 0 0 4 7 (-105676029396978) false).map Grid.toRows)
private def box11138_6_gram40_left : Option (Grid 12) := box11138_6_gram40_leftRows.map Grid.ofRows
private theorem box11138_6_gram40_left_eq : splitChild? row11138Orientation.signs box11138_6_gram40_run0 0 0 4 7 (-105676029396978) false = box11138_6_gram40_left := by decide +kernel

private def box11138_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_6_gram40_run0 0 0 4 7 (-105676029396978) true).map Grid.toRows)
private def box11138_6_gram40_right : Option (Grid 12) := box11138_6_gram40_rightRows.map Grid.ofRows
private theorem box11138_6_gram40_right_eq : splitChild? row11138Orientation.signs box11138_6_gram40_run0 0 0 4 7 (-105676029396978) true = box11138_6_gram40_right := by decide +kernel

private def box11138_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram40_left.bind (run row11138Orientation.signs 14 0x8462824084b998a7a964b4828462824084b998a7a974a6749764b254))).map Grid.toRows)
private def box11138_6_gram41_run0 : Option (Grid 12) := box11138_6_gram41_run0Rows.map Grid.ofRows
private theorem box11138_6_gram41_run0_eq : (box11138_6_gram40_left.bind (run row11138Orientation.signs 14 0x8462824084b998a7a964b4828462824084b998a7a974a6749764b254)) = box11138_6_gram41_run0 := by decide +kernel

private theorem box11138_6_gram41_run : box11138_6_gram40_left.bind (run row11138Orientation.signs 14 0x8462824084b998a7a964b4828462824084b998a7a974a6749764b254) = box11138_6_gram41_run0 :=
  box11138_6_gram41_run0_eq

def box11138_6_gram41 : Tree 12 := .close 14 0x8462824084b998a7a964b4828462824084b998a7a974a6749764b254
private theorem box11138_6_gram41_checked : box11138_6_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box11138_6_gram41_run (by decide +kernel)

private def box11138_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram40_right.bind (run row11138Orientation.signs 32 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b482936290626342704260428471926193419041a84082403240813084b998a72196427661a460a4a6749274a1749174a074a96497647264b25482738073816384627042a632423172402130))).map Grid.toRows)
private def box11138_6_gram42_run0 : Option (Grid 12) := box11138_6_gram42_run0Rows.map Grid.ofRows
private theorem box11138_6_gram42_run0_eq : (box11138_6_gram40_right.bind (run row11138Orientation.signs 32 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b482936290626342704260428471926193419041a84082403240813084b998a72196427661a460a4a6749274a1749174a074a96497647264b25482738073816384627042a632423172402130)) = box11138_6_gram42_run0 := by decide +kernel

private def box11138_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram42_run0.bind (run row11138Orientation.signs 26 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b48293629062634270426042))).map Grid.toRows)
private def box11138_6_gram42_run32 : Option (Grid 12) := box11138_6_gram42_run32Rows.map Grid.ofRows
private theorem box11138_6_gram42_run32_eq : (box11138_6_gram42_run0.bind (run row11138Orientation.signs 26 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b48293629062634270426042)) = box11138_6_gram42_run32 := by decide +kernel

private theorem box11138_6_gram42_run : box11138_6_gram40_right.bind (run row11138Orientation.signs 58 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b482936290626342704260428471926193419041a84082403240813084b998a72196427661a460a4a6749274a1749174a074a96497647264b25482738073816384627042a632423172402130) = box11138_6_gram42_run32 :=
  run_from_eq row11138Orientation.signs 32 26 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b482936290626342704260428471926193419041a84082403240813084b998a72196427661a460a4a6749274a1749174a074a96497647264b25482738073816384627042a632423172402130 box11138_6_gram42_run0_eq (box11138_6_gram42_run32_eq)

def box11138_6_gram42 : Tree 12 := .close 58 0xb28442b3b4938273b243b482846293408240843084b9b39898a7b394a9647264b254b49382738073b482936290626342704260428471926193419041a84082403240813084b998a72196427661a460a4a6749274a1749174a074a96497647264b25482738073816384627042a632423172402130
private theorem box11138_6_gram42_checked : box11138_6_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram42_run (by decide +kernel)

def box11138_6_gram40 : Tree 12 := .split 30 0x72648273a263324042318240213084a784626342a8408240324084a77264827384624231a84082402130846282403240a1408143a043843142314031 4 7 (-105676029396978) box11138_6_gram41 box11138_6_gram42
private theorem box11138_6_gram40_checked : box11138_6_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram40_run box11138_6_gram40_left_eq box11138_6_gram40_right_eq box11138_6_gram41_checked box11138_6_gram42_checked

def box11138_6_gram36 : Tree 12 := .split 11 0x84628240846282408462824084628273a67497647264 3 4 (81282144218442) box11138_6_gram37 box11138_6_gram40
private theorem box11138_6_gram36_checked : box11138_6_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram36_run box11138_6_gram36_left_eq box11138_6_gram36_right_eq box11138_6_gram37_checked box11138_6_gram40_checked

private def box11138_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram35_right.bind (run row11138Orientation.signs 5 0x70434372704272417240))).map Grid.toRows)
private def box11138_6_gram43_run0 : Option (Grid 12) := box11138_6_gram43_run0Rows.map Grid.ofRows
private theorem box11138_6_gram43_run0_eq : (box11138_6_gram35_right.bind (run row11138Orientation.signs 5 0x70434372704272417240)) = box11138_6_gram43_run0 := by decide +kernel

private theorem box11138_6_gram43_run : box11138_6_gram35_right.bind (run row11138Orientation.signs 5 0x70434372704272417240) = box11138_6_gram43_run0 :=
  box11138_6_gram43_run0_eq

def box11138_6_gram43 : Tree 12 := .close 5 0x70434372704272417240
private theorem box11138_6_gram43_checked : box11138_6_gram43.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram43_run (by decide +kernel)

def box11138_6_gram35 : Tree 12 := .split 9 0x2130427672a3214370427032324084314031 4 7 (-85536448378965) box11138_6_gram36 box11138_6_gram43
private theorem box11138_6_gram35_checked : box11138_6_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram35_run box11138_6_gram35_left_eq box11138_6_gram35_right_eq box11138_6_gram36_checked box11138_6_gram43_checked

def box11138_6_gram29 : Tree 12 := .split 2 0x72a47264 3 4 (60876132174287) box11138_6_gram30 box11138_6_gram35
private theorem box11138_6_gram29_checked : box11138_6_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_6_gram29_run box11138_6_gram29_left_eq box11138_6_gram29_right_eq box11138_6_gram30_checked box11138_6_gram35_checked

def box11138_6_gram1 : Tree 12 := .split 1 0x3210 4 7 (-125815610414991) box11138_6_gram2 box11138_6_gram29
private theorem box11138_6_gram1_checked : box11138_6_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_6_gram1_run box11138_6_gram1_left_eq box11138_6_gram1_right_eq box11138_6_gram2_checked box11138_6_gram29_checked

private def box11138_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_6_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_6_gram44_run0 : Option (Grid 12) := box11138_6_gram44_run0Rows.map Grid.ofRows
private theorem box11138_6_gram44_run0_eq : (box11138_6_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_6_gram44_run0 := by decide +kernel

private theorem box11138_6_gram44_run : box11138_6_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_6_gram44_run0 :=
  box11138_6_gram44_run0_eq

def box11138_6_gram44 : Tree 12 := .close 1 0x3041
private theorem box11138_6_gram44_checked : box11138_6_gram44.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_6_gram44_run (by decide +kernel)

def box11138_6_gram0 : Tree 12 := .split 2 0x74a9a042 3 4 (101688156262597) box11138_6_gram1 box11138_6_gram44
private theorem box11138_6_gram0_checked : box11138_6_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_6_start = true :=
  Tree.checkToFrom_split_eq box11138_6_gram0_run box11138_6_gram0_left_eq box11138_6_gram0_right_eq box11138_6_gram1_checked box11138_6_gram44_checked

def box11138_6 : CoherenceTree 12 := .box box11138_6_gram0

theorem box11138_6_checked : box11138_6.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11138_6_gram0)
    box11138_6_start_eq box11138_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
