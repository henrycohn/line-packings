module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11132_2_start : Option (Grid 12) := box11132_2_startRows.map Grid.ofRows
private theorem box11132_2_start_eq : (some (angleStart row11132Pattern row11132Cuts (204526754952379, 204896190859312))) = box11132_2_start := by decide +kernel

private def box11132_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_start.bind (run row11132Orientation.signs 3 0x321074a982a4))).map Grid.toRows)
private def box11132_2_gram0_run0 : Option (Grid 12) := box11132_2_gram0_run0Rows.map Grid.ofRows
private theorem box11132_2_gram0_run0_eq : (box11132_2_start.bind (run row11132Orientation.signs 3 0x321074a982a4)) = box11132_2_gram0_run0 := by decide +kernel

private theorem box11132_2_gram0_run : box11132_2_start.bind (run row11132Orientation.signs 3 0x321074a982a4) = box11132_2_gram0_run0 :=
  box11132_2_gram0_run0_eq

private def box11132_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram0_run0 0 0 4 7 (-123574500143394) false).map Grid.toRows)
private def box11132_2_gram0_left : Option (Grid 12) := box11132_2_gram0_leftRows.map Grid.ofRows
private theorem box11132_2_gram0_left_eq : splitChild? row11132Orientation.signs box11132_2_gram0_run0 0 0 4 7 (-123574500143394) false = box11132_2_gram0_left := by decide +kernel

private def box11132_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram0_run0 0 0 4 7 (-123574500143394) true).map Grid.toRows)
private def box11132_2_gram0_right : Option (Grid 12) := box11132_2_gram0_rightRows.map Grid.ofRows
private theorem box11132_2_gram0_right_eq : splitChild? row11132Orientation.signs box11132_2_gram0_run0 0 0 4 7 (-123574500143394) true = box11132_2_gram0_right := by decide +kernel

private theorem box11132_2_gram1_run : box11132_2_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_2_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_2_gram0_left

private def box11132_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram0_left 0 0 3 4 (71679800880099) false).map Grid.toRows)
private def box11132_2_gram1_left : Option (Grid 12) := box11132_2_gram1_leftRows.map Grid.ofRows
private theorem box11132_2_gram1_left_eq : splitChild? row11132Orientation.signs box11132_2_gram0_left 0 0 3 4 (71679800880099) false = box11132_2_gram1_left := by decide +kernel

private def box11132_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram0_left 0 0 3 4 (71679800880099) true).map Grid.toRows)
private def box11132_2_gram1_right : Option (Grid 12) := box11132_2_gram1_rightRows.map Grid.ofRows
private theorem box11132_2_gram1_right_eq : splitChild? row11132Orientation.signs box11132_2_gram0_left 0 0 3 4 (71679800880099) true = box11132_2_gram1_right := by decide +kernel

private theorem box11132_2_gram2_run : box11132_2_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_2_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_2_gram1_left

private def box11132_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram1_left 0 0 4 7 (-164235345501353) false).map Grid.toRows)
private def box11132_2_gram2_left : Option (Grid 12) := box11132_2_gram2_leftRows.map Grid.ofRows
private theorem box11132_2_gram2_left_eq : splitChild? row11132Orientation.signs box11132_2_gram1_left 0 0 4 7 (-164235345501353) false = box11132_2_gram2_left := by decide +kernel

private def box11132_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram1_left 0 0 4 7 (-164235345501353) true).map Grid.toRows)
private def box11132_2_gram2_right : Option (Grid 12) := box11132_2_gram2_rightRows.map Grid.ofRows
private theorem box11132_2_gram2_right_eq : splitChild? row11132Orientation.signs box11132_2_gram1_left 0 0 4 7 (-164235345501353) true = box11132_2_gram2_right := by decide +kernel

private theorem box11132_2_gram3_run : box11132_2_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_2_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_2_gram2_left

private def box11132_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram2_left 0 0 3 4 (43716665401992) false).map Grid.toRows)
private def box11132_2_gram3_left : Option (Grid 12) := box11132_2_gram3_leftRows.map Grid.ofRows
private theorem box11132_2_gram3_left_eq : splitChild? row11132Orientation.signs box11132_2_gram2_left 0 0 3 4 (43716665401992) false = box11132_2_gram3_left := by decide +kernel

private def box11132_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram2_left 0 0 3 4 (43716665401992) true).map Grid.toRows)
private def box11132_2_gram3_right : Option (Grid 12) := box11132_2_gram3_rightRows.map Grid.ofRows
private theorem box11132_2_gram3_right_eq : splitChild? row11132Orientation.signs box11132_2_gram2_left 0 0 3 4 (43716665401992) true = box11132_2_gram3_right := by decide +kernel

private theorem box11132_2_gram4_run : box11132_2_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_2_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_2_gram3_left

private def box11132_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram3_left 0 0 4 7 (-184565768180333) false).map Grid.toRows)
private def box11132_2_gram4_left : Option (Grid 12) := box11132_2_gram4_leftRows.map Grid.ofRows
private theorem box11132_2_gram4_left_eq : splitChild? row11132Orientation.signs box11132_2_gram3_left 0 0 4 7 (-184565768180333) false = box11132_2_gram4_left := by decide +kernel

private def box11132_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram3_left 0 0 4 7 (-184565768180333) true).map Grid.toRows)
private def box11132_2_gram4_right : Option (Grid 12) := box11132_2_gram4_rightRows.map Grid.ofRows
private theorem box11132_2_gram4_right_eq : splitChild? row11132Orientation.signs box11132_2_gram3_left 0 0 4 7 (-184565768180333) true = box11132_2_gram4_right := by decide +kernel

private def box11132_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_2_gram5_run0 : Option (Grid 12) := box11132_2_gram5_run0Rows.map Grid.ofRows
private theorem box11132_2_gram5_run0_eq : (box11132_2_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_2_gram5_run0 := by decide +kernel

private theorem box11132_2_gram5_run : box11132_2_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_2_gram5_run0 :=
  box11132_2_gram5_run0_eq

def box11132_2_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_2_gram5_checked : box11132_2_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram5_run (by decide +kernel)

private def box11132_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram4_right.bind (run row11132Orientation.signs 1 0xa674))).map Grid.toRows)
private def box11132_2_gram6_run0 : Option (Grid 12) := box11132_2_gram6_run0Rows.map Grid.ofRows
private theorem box11132_2_gram6_run0_eq : (box11132_2_gram4_right.bind (run row11132Orientation.signs 1 0xa674)) = box11132_2_gram6_run0 := by decide +kernel

private theorem box11132_2_gram6_run : box11132_2_gram4_right.bind (run row11132Orientation.signs 1 0xa674) = box11132_2_gram6_run0 :=
  box11132_2_gram6_run0_eq

private def box11132_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram6_run0 0 0 3 4 (29735097662939) false).map Grid.toRows)
private def box11132_2_gram6_left : Option (Grid 12) := box11132_2_gram6_leftRows.map Grid.ofRows
private theorem box11132_2_gram6_left_eq : splitChild? row11132Orientation.signs box11132_2_gram6_run0 0 0 3 4 (29735097662939) false = box11132_2_gram6_left := by decide +kernel

private def box11132_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram6_run0 0 0 3 4 (29735097662939) true).map Grid.toRows)
private def box11132_2_gram6_right : Option (Grid 12) := box11132_2_gram6_rightRows.map Grid.ofRows
private theorem box11132_2_gram6_right_eq : splitChild? row11132Orientation.signs box11132_2_gram6_run0 0 0 3 4 (29735097662939) true = box11132_2_gram6_right := by decide +kernel

private def box11132_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram6_left.bind (run row11132Orientation.signs 4 0x3240874393414031))).map Grid.toRows)
private def box11132_2_gram7_run0 : Option (Grid 12) := box11132_2_gram7_run0Rows.map Grid.ofRows
private theorem box11132_2_gram7_run0_eq : (box11132_2_gram6_left.bind (run row11132Orientation.signs 4 0x3240874393414031)) = box11132_2_gram7_run0 := by decide +kernel

private theorem box11132_2_gram7_run : box11132_2_gram6_left.bind (run row11132Orientation.signs 4 0x3240874393414031) = box11132_2_gram7_run0 :=
  box11132_2_gram7_run0_eq

private def box11132_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram7_run0 0 0 4 7 (-174400556840843) false).map Grid.toRows)
private def box11132_2_gram7_left : Option (Grid 12) := box11132_2_gram7_leftRows.map Grid.ofRows
private theorem box11132_2_gram7_left_eq : splitChild? row11132Orientation.signs box11132_2_gram7_run0 0 0 4 7 (-174400556840843) false = box11132_2_gram7_left := by decide +kernel

private def box11132_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram7_run0 0 0 4 7 (-174400556840843) true).map Grid.toRows)
private def box11132_2_gram7_right : Option (Grid 12) := box11132_2_gram7_rightRows.map Grid.ofRows
private theorem box11132_2_gram7_right_eq : splitChild? row11132Orientation.signs box11132_2_gram7_run0 0 0 4 7 (-174400556840843) true = box11132_2_gram7_right := by decide +kernel

private def box11132_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram7_left.bind (run row11132Orientation.signs 23 0xb394b384b493b48284b998a793a782b587a4b394a384b493b243824384b985a9b498b39898a7a974937497648743))).map Grid.toRows)
private def box11132_2_gram8_run0 : Option (Grid 12) := box11132_2_gram8_run0Rows.map Grid.ofRows
private theorem box11132_2_gram8_run0_eq : (box11132_2_gram7_left.bind (run row11132Orientation.signs 23 0xb394b384b493b48284b998a793a782b587a4b394a384b493b243824384b985a9b498b39898a7a974937497648743)) = box11132_2_gram8_run0 := by decide +kernel

private theorem box11132_2_gram8_run : box11132_2_gram7_left.bind (run row11132Orientation.signs 23 0xb394b384b493b48284b998a793a782b587a4b394a384b493b243824384b985a9b498b39898a7a974937497648743) = box11132_2_gram8_run0 :=
  box11132_2_gram8_run0_eq

def box11132_2_gram8 : Tree 12 := .close 23 0xb394b384b493b48284b998a793a782b587a4b394a384b493b243824384b985a9b498b39898a7a974937497648743
private theorem box11132_2_gram8_checked : box11132_2_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram8_run (by decide +kernel)

private def box11132_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram7_right.bind (run row11132Orientation.signs 9 0x84b998a787a4a96484b998a7a974a6749764))).map Grid.toRows)
private def box11132_2_gram9_run0 : Option (Grid 12) := box11132_2_gram9_run0Rows.map Grid.ofRows
private theorem box11132_2_gram9_run0_eq : (box11132_2_gram7_right.bind (run row11132Orientation.signs 9 0x84b998a787a4a96484b998a7a974a6749764)) = box11132_2_gram9_run0 := by decide +kernel

private theorem box11132_2_gram9_run : box11132_2_gram7_right.bind (run row11132Orientation.signs 9 0x84b998a787a4a96484b998a7a974a6749764) = box11132_2_gram9_run0 :=
  box11132_2_gram9_run0_eq

def box11132_2_gram9 : Tree 12 := .close 9 0x84b998a787a4a96484b998a7a974a6749764
private theorem box11132_2_gram9_checked : box11132_2_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram9_run (by decide +kernel)

def box11132_2_gram7 : Tree 12 := .split 4 0x3240874393414031 4 7 (-174400556840843) box11132_2_gram8 box11132_2_gram9
private theorem box11132_2_gram7_checked : box11132_2_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram7_run box11132_2_gram7_left_eq box11132_2_gram7_right_eq box11132_2_gram8_checked box11132_2_gram9_checked

private def box11132_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram6_right.bind (run row11132Orientation.signs 8 0x92439364324063a7a374937487434031))).map Grid.toRows)
private def box11132_2_gram10_run0 : Option (Grid 12) := box11132_2_gram10_run0Rows.map Grid.ofRows
private theorem box11132_2_gram10_run0_eq : (box11132_2_gram6_right.bind (run row11132Orientation.signs 8 0x92439364324063a7a374937487434031)) = box11132_2_gram10_run0 := by decide +kernel

private theorem box11132_2_gram10_run : box11132_2_gram6_right.bind (run row11132Orientation.signs 8 0x92439364324063a7a374937487434031) = box11132_2_gram10_run0 :=
  box11132_2_gram10_run0_eq

private def box11132_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram10_run0 0 0 4 7 (-174400556840843) false).map Grid.toRows)
private def box11132_2_gram10_left : Option (Grid 12) := box11132_2_gram10_leftRows.map Grid.ofRows
private theorem box11132_2_gram10_left_eq : splitChild? row11132Orientation.signs box11132_2_gram10_run0 0 0 4 7 (-174400556840843) false = box11132_2_gram10_left := by decide +kernel

private def box11132_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram10_run0 0 0 4 7 (-174400556840843) true).map Grid.toRows)
private def box11132_2_gram10_right : Option (Grid 12) := box11132_2_gram10_rightRows.map Grid.ofRows
private theorem box11132_2_gram10_right_eq : splitChild? row11132Orientation.signs box11132_2_gram10_run0 0 0 4 7 (-174400556840843) true = box11132_2_gram10_right := by decide +kernel

private def box11132_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram10_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_2_gram11_run0 : Option (Grid 12) := box11132_2_gram11_run0Rows.map Grid.ofRows
private theorem box11132_2_gram11_run0_eq : (box11132_2_gram10_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_2_gram11_run0 := by decide +kernel

private theorem box11132_2_gram11_run : box11132_2_gram10_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_2_gram11_run0 :=
  box11132_2_gram11_run0_eq

def box11132_2_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_2_gram11_checked : box11132_2_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram11_run (by decide +kernel)

private def box11132_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram10_right.bind (run row11132Orientation.signs 9 0x82a5824384b985a998a7a296a974a6749764))).map Grid.toRows)
private def box11132_2_gram12_run0 : Option (Grid 12) := box11132_2_gram12_run0Rows.map Grid.ofRows
private theorem box11132_2_gram12_run0_eq : (box11132_2_gram10_right.bind (run row11132Orientation.signs 9 0x82a5824384b985a998a7a296a974a6749764)) = box11132_2_gram12_run0 := by decide +kernel

private theorem box11132_2_gram12_run : box11132_2_gram10_right.bind (run row11132Orientation.signs 9 0x82a5824384b985a998a7a296a974a6749764) = box11132_2_gram12_run0 :=
  box11132_2_gram12_run0_eq

def box11132_2_gram12 : Tree 12 := .close 9 0x82a5824384b985a998a7a296a974a6749764
private theorem box11132_2_gram12_checked : box11132_2_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram12_run (by decide +kernel)

def box11132_2_gram10 : Tree 12 := .split 8 0x92439364324063a7a374937487434031 4 7 (-174400556840843) box11132_2_gram11 box11132_2_gram12
private theorem box11132_2_gram10_checked : box11132_2_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram10_run box11132_2_gram10_left_eq box11132_2_gram10_right_eq box11132_2_gram11_checked box11132_2_gram12_checked

def box11132_2_gram6 : Tree 12 := .split 1 0xa674 3 4 (29735097662939) box11132_2_gram7 box11132_2_gram10
private theorem box11132_2_gram6_checked : box11132_2_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram6_run box11132_2_gram6_left_eq box11132_2_gram6_right_eq box11132_2_gram7_checked box11132_2_gram10_checked

def box11132_2_gram4 : Tree 12 := .split 0 0x0 4 7 (-184565768180333) box11132_2_gram5 box11132_2_gram6
private theorem box11132_2_gram4_checked : box11132_2_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram4_run box11132_2_gram4_left_eq box11132_2_gram4_right_eq box11132_2_gram5_checked box11132_2_gram6_checked

private def box11132_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_2_gram13_run0 : Option (Grid 12) := box11132_2_gram13_run0Rows.map Grid.ofRows
private theorem box11132_2_gram13_run0_eq : (box11132_2_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_2_gram13_run0 := by decide +kernel

private theorem box11132_2_gram13_run : box11132_2_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_2_gram13_run0 :=
  box11132_2_gram13_run0_eq

def box11132_2_gram13 : Tree 12 := .close 1 0x7043
private theorem box11132_2_gram13_checked : box11132_2_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram13_run (by decide +kernel)

def box11132_2_gram3 : Tree 12 := .split 0 0x0 3 4 (43716665401992) box11132_2_gram4 box11132_2_gram13
private theorem box11132_2_gram3_checked : box11132_2_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram3_run box11132_2_gram3_left_eq box11132_2_gram3_right_eq box11132_2_gram4_checked box11132_2_gram13_checked

private theorem box11132_2_gram14_run : box11132_2_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_2_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_2_gram2_right

private def box11132_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram2_right 0 0 3 4 (43716665401992) false).map Grid.toRows)
private def box11132_2_gram14_left : Option (Grid 12) := box11132_2_gram14_leftRows.map Grid.ofRows
private theorem box11132_2_gram14_left_eq : splitChild? row11132Orientation.signs box11132_2_gram2_right 0 0 3 4 (43716665401992) false = box11132_2_gram14_left := by decide +kernel

private def box11132_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram2_right 0 0 3 4 (43716665401992) true).map Grid.toRows)
private def box11132_2_gram14_right : Option (Grid 12) := box11132_2_gram14_rightRows.map Grid.ofRows
private theorem box11132_2_gram14_right_eq : splitChild? row11132Orientation.signs box11132_2_gram2_right 0 0 3 4 (43716665401992) true = box11132_2_gram14_right := by decide +kernel

private def box11132_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram14_left.bind (run row11132Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11132_2_gram15_run0 : Option (Grid 12) := box11132_2_gram15_run0Rows.map Grid.ofRows
private theorem box11132_2_gram15_run0_eq : (box11132_2_gram14_left.bind (run row11132Orientation.signs 2 0x32404031)) = box11132_2_gram15_run0 := by decide +kernel

private theorem box11132_2_gram15_run : box11132_2_gram14_left.bind (run row11132Orientation.signs 2 0x32404031) = box11132_2_gram15_run0 :=
  box11132_2_gram15_run0_eq

private def box11132_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram15_run0 0 0 4 7 (-143904922822374) false).map Grid.toRows)
private def box11132_2_gram15_left : Option (Grid 12) := box11132_2_gram15_leftRows.map Grid.ofRows
private theorem box11132_2_gram15_left_eq : splitChild? row11132Orientation.signs box11132_2_gram15_run0 0 0 4 7 (-143904922822374) false = box11132_2_gram15_left := by decide +kernel

private def box11132_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram15_run0 0 0 4 7 (-143904922822374) true).map Grid.toRows)
private def box11132_2_gram15_right : Option (Grid 12) := box11132_2_gram15_rightRows.map Grid.ofRows
private theorem box11132_2_gram15_right_eq : splitChild? row11132Orientation.signs box11132_2_gram15_run0 0 0 4 7 (-143904922822374) true = box11132_2_gram15_right := by decide +kernel

private def box11132_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram15_left.bind (run row11132Orientation.signs 5 0xa296a964a67493749764))).map Grid.toRows)
private def box11132_2_gram16_run0 : Option (Grid 12) := box11132_2_gram16_run0Rows.map Grid.ofRows
private theorem box11132_2_gram16_run0_eq : (box11132_2_gram15_left.bind (run row11132Orientation.signs 5 0xa296a964a67493749764)) = box11132_2_gram16_run0 := by decide +kernel

private theorem box11132_2_gram16_run : box11132_2_gram15_left.bind (run row11132Orientation.signs 5 0xa296a964a67493749764) = box11132_2_gram16_run0 :=
  box11132_2_gram16_run0_eq

private def box11132_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram16_run0 0 0 3 4 (29735097662939) false).map Grid.toRows)
private def box11132_2_gram16_left : Option (Grid 12) := box11132_2_gram16_leftRows.map Grid.ofRows
private theorem box11132_2_gram16_left_eq : splitChild? row11132Orientation.signs box11132_2_gram16_run0 0 0 3 4 (29735097662939) false = box11132_2_gram16_left := by decide +kernel

private def box11132_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram16_run0 0 0 3 4 (29735097662939) true).map Grid.toRows)
private def box11132_2_gram16_right : Option (Grid 12) := box11132_2_gram16_rightRows.map Grid.ofRows
private theorem box11132_2_gram16_right_eq : splitChild? row11132Orientation.signs box11132_2_gram16_run0 0 0 3 4 (29735097662939) true = box11132_2_gram16_right := by decide +kernel

private def box11132_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram16_left.bind (run row11132Orientation.signs 4 0x84b998a787439341))).map Grid.toRows)
private def box11132_2_gram17_run0 : Option (Grid 12) := box11132_2_gram17_run0Rows.map Grid.ofRows
private theorem box11132_2_gram17_run0_eq : (box11132_2_gram16_left.bind (run row11132Orientation.signs 4 0x84b998a787439341)) = box11132_2_gram17_run0 := by decide +kernel

private theorem box11132_2_gram17_run : box11132_2_gram16_left.bind (run row11132Orientation.signs 4 0x84b998a787439341) = box11132_2_gram17_run0 :=
  box11132_2_gram17_run0_eq

private def box11132_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram17_run0 0 0 4 7 (-154070134161864) false).map Grid.toRows)
private def box11132_2_gram17_left : Option (Grid 12) := box11132_2_gram17_leftRows.map Grid.ofRows
private theorem box11132_2_gram17_left_eq : splitChild? row11132Orientation.signs box11132_2_gram17_run0 0 0 4 7 (-154070134161864) false = box11132_2_gram17_left := by decide +kernel

private def box11132_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram17_run0 0 0 4 7 (-154070134161864) true).map Grid.toRows)
private def box11132_2_gram17_right : Option (Grid 12) := box11132_2_gram17_rightRows.map Grid.ofRows
private theorem box11132_2_gram17_right_eq : splitChild? row11132Orientation.signs box11132_2_gram17_run0 0 0 4 7 (-154070134161864) true = box11132_2_gram17_right := by decide +kernel

private def box11132_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram17_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743))).map Grid.toRows)
private def box11132_2_gram18_run0 : Option (Grid 12) := box11132_2_gram18_run0Rows.map Grid.ofRows
private theorem box11132_2_gram18_run0_eq : (box11132_2_gram17_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743)) = box11132_2_gram18_run0 := by decide +kernel

private theorem box11132_2_gram18_run : box11132_2_gram17_left.bind (run row11132Orientation.signs 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743) = box11132_2_gram18_run0 :=
  box11132_2_gram18_run0_eq

def box11132_2_gram18 : Tree 12 := .close 12 0x43b9b39898a793a7a384a96484b998a7a974a67497648743
private theorem box11132_2_gram18_checked : box11132_2_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram18_run (by decide +kernel)

private def box11132_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram17_right.bind (run row11132Orientation.signs 8 0x43b9b39898a793a7a387a97497648743))).map Grid.toRows)
private def box11132_2_gram19_run0 : Option (Grid 12) := box11132_2_gram19_run0Rows.map Grid.ofRows
private theorem box11132_2_gram19_run0_eq : (box11132_2_gram17_right.bind (run row11132Orientation.signs 8 0x43b9b39898a793a7a387a97497648743)) = box11132_2_gram19_run0 := by decide +kernel

private theorem box11132_2_gram19_run : box11132_2_gram17_right.bind (run row11132Orientation.signs 8 0x43b9b39898a793a7a387a97497648743) = box11132_2_gram19_run0 :=
  box11132_2_gram19_run0_eq

def box11132_2_gram19 : Tree 12 := .close 8 0x43b9b39898a793a7a387a97497648743
private theorem box11132_2_gram19_checked : box11132_2_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram19_run (by decide +kernel)

def box11132_2_gram17 : Tree 12 := .split 4 0x84b998a787439341 4 7 (-154070134161864) box11132_2_gram18 box11132_2_gram19
private theorem box11132_2_gram17_checked : box11132_2_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram17_run box11132_2_gram17_left_eq box11132_2_gram17_right_eq box11132_2_gram18_checked box11132_2_gram19_checked

private def box11132_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram16_right.bind (run row11132Orientation.signs 10 0x84b9b48282a58243324084b985a998a787434031))).map Grid.toRows)
private def box11132_2_gram20_run0 : Option (Grid 12) := box11132_2_gram20_run0Rows.map Grid.ofRows
private theorem box11132_2_gram20_run0_eq : (box11132_2_gram16_right.bind (run row11132Orientation.signs 10 0x84b9b48282a58243324084b985a998a787434031)) = box11132_2_gram20_run0 := by decide +kernel

private theorem box11132_2_gram20_run : box11132_2_gram16_right.bind (run row11132Orientation.signs 10 0x84b9b48282a58243324084b985a998a787434031) = box11132_2_gram20_run0 :=
  box11132_2_gram20_run0_eq

def box11132_2_gram20 : Tree 12 := .close 10 0x84b9b48282a58243324084b985a998a787434031
private theorem box11132_2_gram20_checked : box11132_2_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram20_run (by decide +kernel)

def box11132_2_gram16 : Tree 12 := .split 5 0xa296a964a67493749764 3 4 (29735097662939) box11132_2_gram17 box11132_2_gram20
private theorem box11132_2_gram16_checked : box11132_2_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram16_run box11132_2_gram16_left_eq box11132_2_gram16_right_eq box11132_2_gram17_checked box11132_2_gram20_checked

private def box11132_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram15_right.bind (run row11132Orientation.signs 7 0x728482a5a296a964a67497648743))).map Grid.toRows)
private def box11132_2_gram21_run0 : Option (Grid 12) := box11132_2_gram21_run0Rows.map Grid.ofRows
private theorem box11132_2_gram21_run0_eq : (box11132_2_gram15_right.bind (run row11132Orientation.signs 7 0x728482a5a296a964a67497648743)) = box11132_2_gram21_run0 := by decide +kernel

private theorem box11132_2_gram21_run : box11132_2_gram15_right.bind (run row11132Orientation.signs 7 0x728482a5a296a964a67497648743) = box11132_2_gram21_run0 :=
  box11132_2_gram21_run0_eq

private def box11132_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram21_run0 0 0 3 4 (29735097662939) false).map Grid.toRows)
private def box11132_2_gram21_left : Option (Grid 12) := box11132_2_gram21_leftRows.map Grid.ofRows
private theorem box11132_2_gram21_left_eq : splitChild? row11132Orientation.signs box11132_2_gram21_run0 0 0 3 4 (29735097662939) false = box11132_2_gram21_left := by decide +kernel

private def box11132_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram21_run0 0 0 3 4 (29735097662939) true).map Grid.toRows)
private def box11132_2_gram21_right : Option (Grid 12) := box11132_2_gram21_rightRows.map Grid.ofRows
private theorem box11132_2_gram21_right_eq : splitChild? row11132Orientation.signs box11132_2_gram21_run0 0 0 3 4 (29735097662939) true = box11132_2_gram21_right := by decide +kernel

private def box11132_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram21_left.bind (run row11132Orientation.signs 5 0x31203276217672436341))).map Grid.toRows)
private def box11132_2_gram22_run0 : Option (Grid 12) := box11132_2_gram22_run0Rows.map Grid.ofRows
private theorem box11132_2_gram22_run0_eq : (box11132_2_gram21_left.bind (run row11132Orientation.signs 5 0x31203276217672436341)) = box11132_2_gram22_run0 := by decide +kernel

private theorem box11132_2_gram22_run : box11132_2_gram21_left.bind (run row11132Orientation.signs 5 0x31203276217672436341) = box11132_2_gram22_run0 :=
  box11132_2_gram22_run0_eq

def box11132_2_gram22 : Tree 12 := .close 5 0x31203276217672436341
private theorem box11132_2_gram22_checked : box11132_2_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram22_run (by decide +kernel)

private def box11132_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_2_gram23_run0 : Option (Grid 12) := box11132_2_gram23_run0Rows.map Grid.ofRows
private theorem box11132_2_gram23_run0_eq : (box11132_2_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_2_gram23_run0 := by decide +kernel

private theorem box11132_2_gram23_run : box11132_2_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_2_gram23_run0 :=
  box11132_2_gram23_run0_eq

def box11132_2_gram23 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_2_gram23_checked : box11132_2_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram23_run (by decide +kernel)

def box11132_2_gram21 : Tree 12 := .split 7 0x728482a5a296a964a67497648743 3 4 (29735097662939) box11132_2_gram22 box11132_2_gram23
private theorem box11132_2_gram21_checked : box11132_2_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram21_run box11132_2_gram21_left_eq box11132_2_gram21_right_eq box11132_2_gram22_checked box11132_2_gram23_checked

def box11132_2_gram15 : Tree 12 := .split 2 0x32404031 4 7 (-143904922822374) box11132_2_gram16 box11132_2_gram21
private theorem box11132_2_gram15_checked : box11132_2_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram15_run box11132_2_gram15_left_eq box11132_2_gram15_right_eq box11132_2_gram16_checked box11132_2_gram21_checked

private def box11132_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram14_right.bind (run row11132Orientation.signs 3 0x324087434031))).map Grid.toRows)
private def box11132_2_gram24_run0 : Option (Grid 12) := box11132_2_gram24_run0Rows.map Grid.ofRows
private theorem box11132_2_gram24_run0_eq : (box11132_2_gram14_right.bind (run row11132Orientation.signs 3 0x324087434031)) = box11132_2_gram24_run0 := by decide +kernel

private theorem box11132_2_gram24_run : box11132_2_gram14_right.bind (run row11132Orientation.signs 3 0x324087434031) = box11132_2_gram24_run0 :=
  box11132_2_gram24_run0_eq

private def box11132_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram24_run0 0 0 4 7 (-143904922822374) false).map Grid.toRows)
private def box11132_2_gram24_left : Option (Grid 12) := box11132_2_gram24_leftRows.map Grid.ofRows
private theorem box11132_2_gram24_left_eq : splitChild? row11132Orientation.signs box11132_2_gram24_run0 0 0 4 7 (-143904922822374) false = box11132_2_gram24_left := by decide +kernel

private def box11132_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram24_run0 0 0 4 7 (-143904922822374) true).map Grid.toRows)
private def box11132_2_gram24_right : Option (Grid 12) := box11132_2_gram24_rightRows.map Grid.ofRows
private theorem box11132_2_gram24_right_eq : splitChild? row11132Orientation.signs box11132_2_gram24_run0 0 0 4 7 (-143904922822374) true = box11132_2_gram24_right := by decide +kernel

private def box11132_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram24_left.bind (run row11132Orientation.signs 21 0x84b9b48284b9b482b2545432824053a882a5a384a364804384b985a998a7a296a9645362a67497648743))).map Grid.toRows)
private def box11132_2_gram25_run0 : Option (Grid 12) := box11132_2_gram25_run0Rows.map Grid.ofRows
private theorem box11132_2_gram25_run0_eq : (box11132_2_gram24_left.bind (run row11132Orientation.signs 21 0x84b9b48284b9b482b2545432824053a882a5a384a364804384b985a998a7a296a9645362a67497648743)) = box11132_2_gram25_run0 := by decide +kernel

private theorem box11132_2_gram25_run : box11132_2_gram24_left.bind (run row11132Orientation.signs 21 0x84b9b48284b9b482b2545432824053a882a5a384a364804384b985a998a7a296a9645362a67497648743) = box11132_2_gram25_run0 :=
  box11132_2_gram25_run0_eq

def box11132_2_gram25 : Tree 12 := .close 21 0x84b9b48284b9b482b2545432824053a882a5a384a364804384b985a998a7a296a9645362a67497648743
private theorem box11132_2_gram25_checked : box11132_2_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram25_run (by decide +kernel)

private def box11132_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram24_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764))).map Grid.toRows)
private def box11132_2_gram26_run0 : Option (Grid 12) := box11132_2_gram26_run0Rows.map Grid.ofRows
private theorem box11132_2_gram26_run0_eq : (box11132_2_gram24_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764)) = box11132_2_gram26_run0 := by decide +kernel

private theorem box11132_2_gram26_run : box11132_2_gram24_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764) = box11132_2_gram26_run0 :=
  box11132_2_gram26_run0_eq

def box11132_2_gram26 : Tree 12 := .close 10 0x84b9b482824084b998a782a5a964a296a6749764
private theorem box11132_2_gram26_checked : box11132_2_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram26_run (by decide +kernel)

def box11132_2_gram24 : Tree 12 := .split 3 0x324087434031 4 7 (-143904922822374) box11132_2_gram25 box11132_2_gram26
private theorem box11132_2_gram24_checked : box11132_2_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram24_run box11132_2_gram24_left_eq box11132_2_gram24_right_eq box11132_2_gram25_checked box11132_2_gram26_checked

def box11132_2_gram14 : Tree 12 := .split 0 0x0 3 4 (43716665401992) box11132_2_gram15 box11132_2_gram24
private theorem box11132_2_gram14_checked : box11132_2_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram14_run box11132_2_gram14_left_eq box11132_2_gram14_right_eq box11132_2_gram15_checked box11132_2_gram24_checked

def box11132_2_gram2 : Tree 12 := .split 0 0x0 4 7 (-164235345501353) box11132_2_gram3 box11132_2_gram14
private theorem box11132_2_gram2_checked : box11132_2_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram2_run box11132_2_gram2_left_eq box11132_2_gram2_right_eq box11132_2_gram3_checked box11132_2_gram14_checked

private def box11132_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram1_right.bind (run row11132Orientation.signs 13 0x40313240431085a998a721434031324043104031431087434031))).map Grid.toRows)
private def box11132_2_gram27_run0 : Option (Grid 12) := box11132_2_gram27_run0Rows.map Grid.ofRows
private theorem box11132_2_gram27_run0_eq : (box11132_2_gram1_right.bind (run row11132Orientation.signs 13 0x40313240431085a998a721434031324043104031431087434031)) = box11132_2_gram27_run0 := by decide +kernel

private theorem box11132_2_gram27_run : box11132_2_gram1_right.bind (run row11132Orientation.signs 13 0x40313240431085a998a721434031324043104031431087434031) = box11132_2_gram27_run0 :=
  box11132_2_gram27_run0_eq

private def box11132_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram27_run0 0 0 4 7 (-142630487671480) false).map Grid.toRows)
private def box11132_2_gram27_left : Option (Grid 12) := box11132_2_gram27_leftRows.map Grid.ofRows
private theorem box11132_2_gram27_left_eq : splitChild? row11132Orientation.signs box11132_2_gram27_run0 0 0 4 7 (-142630487671480) false = box11132_2_gram27_left := by decide +kernel

private def box11132_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram27_run0 0 0 4 7 (-142630487671480) true).map Grid.toRows)
private def box11132_2_gram27_right : Option (Grid 12) := box11132_2_gram27_rightRows.map Grid.ofRows
private theorem box11132_2_gram27_right_eq : splitChild? row11132Orientation.signs box11132_2_gram27_run0 0 0 4 7 (-142630487671480) true = box11132_2_gram27_right := by decide +kernel

private def box11132_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram27_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_2_gram28_run0 : Option (Grid 12) := box11132_2_gram28_run0Rows.map Grid.ofRows
private theorem box11132_2_gram28_run0_eq : (box11132_2_gram27_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_2_gram28_run0 := by decide +kernel

private theorem box11132_2_gram28_run : box11132_2_gram27_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_2_gram28_run0 :=
  box11132_2_gram28_run0_eq

def box11132_2_gram28 : Tree 12 := .close 1 0x7043
private theorem box11132_2_gram28_checked : box11132_2_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram28_run (by decide +kernel)

private def box11132_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram27_right.bind (run row11132Orientation.signs 21 0x84b998a7a964b48242318240213084b998a782a5a974a674a2749764b254726142314031324021304310))).map Grid.toRows)
private def box11132_2_gram29_run0 : Option (Grid 12) := box11132_2_gram29_run0Rows.map Grid.ofRows
private theorem box11132_2_gram29_run0_eq : (box11132_2_gram27_right.bind (run row11132Orientation.signs 21 0x84b998a7a964b48242318240213084b998a782a5a974a674a2749764b254726142314031324021304310)) = box11132_2_gram29_run0 := by decide +kernel

private theorem box11132_2_gram29_run : box11132_2_gram27_right.bind (run row11132Orientation.signs 21 0x84b998a7a964b48242318240213084b998a782a5a974a674a2749764b254726142314031324021304310) = box11132_2_gram29_run0 :=
  box11132_2_gram29_run0_eq

def box11132_2_gram29 : Tree 12 := .close 21 0x84b998a7a964b48242318240213084b998a782a5a974a674a2749764b254726142314031324021304310
private theorem box11132_2_gram29_checked : box11132_2_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram29_run (by decide +kernel)

def box11132_2_gram27 : Tree 12 := .split 13 0x40313240431085a998a721434031324043104031431087434031 4 7 (-142630487671480) box11132_2_gram28 box11132_2_gram29
private theorem box11132_2_gram27_checked : box11132_2_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram27_run box11132_2_gram27_left_eq box11132_2_gram27_right_eq box11132_2_gram28_checked box11132_2_gram29_checked

def box11132_2_gram1 : Tree 12 := .split 0 0x0 3 4 (71679800880099) box11132_2_gram2 box11132_2_gram27
private theorem box11132_2_gram1_checked : box11132_2_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram1_run box11132_2_gram1_left_eq box11132_2_gram1_right_eq box11132_2_gram2_checked box11132_2_gram27_checked

private def box11132_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram0_right.bind (run row11132Orientation.signs 1 0x5476))).map Grid.toRows)
private def box11132_2_gram30_run0 : Option (Grid 12) := box11132_2_gram30_run0Rows.map Grid.ofRows
private theorem box11132_2_gram30_run0_eq : (box11132_2_gram0_right.bind (run row11132Orientation.signs 1 0x5476)) = box11132_2_gram30_run0 := by decide +kernel

private theorem box11132_2_gram30_run : box11132_2_gram0_right.bind (run row11132Orientation.signs 1 0x5476) = box11132_2_gram30_run0 :=
  box11132_2_gram30_run0_eq

private def box11132_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram30_run0 0 0 3 4 (76800162228585) false).map Grid.toRows)
private def box11132_2_gram30_left : Option (Grid 12) := box11132_2_gram30_leftRows.map Grid.ofRows
private theorem box11132_2_gram30_left_eq : splitChild? row11132Orientation.signs box11132_2_gram30_run0 0 0 3 4 (76800162228585) false = box11132_2_gram30_left := by decide +kernel

private def box11132_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram30_run0 0 0 3 4 (76800162228585) true).map Grid.toRows)
private def box11132_2_gram30_right : Option (Grid 12) := box11132_2_gram30_rightRows.map Grid.ofRows
private theorem box11132_2_gram30_right_eq : splitChild? row11132Orientation.signs box11132_2_gram30_run0 0 0 3 4 (76800162228585) true = box11132_2_gram30_right := by decide +kernel

private def box11132_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram30_left.bind (run row11132Orientation.signs 1 0x2140))).map Grid.toRows)
private def box11132_2_gram31_run0 : Option (Grid 12) := box11132_2_gram31_run0Rows.map Grid.ofRows
private theorem box11132_2_gram31_run0_eq : (box11132_2_gram30_left.bind (run row11132Orientation.signs 1 0x2140)) = box11132_2_gram31_run0 := by decide +kernel

private theorem box11132_2_gram31_run : box11132_2_gram30_left.bind (run row11132Orientation.signs 1 0x2140) = box11132_2_gram31_run0 :=
  box11132_2_gram31_run0_eq

private def box11132_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram31_run0 0 0 4 7 (-82913654785435) false).map Grid.toRows)
private def box11132_2_gram31_left : Option (Grid 12) := box11132_2_gram31_leftRows.map Grid.ofRows
private theorem box11132_2_gram31_left_eq : splitChild? row11132Orientation.signs box11132_2_gram31_run0 0 0 4 7 (-82913654785435) false = box11132_2_gram31_left := by decide +kernel

private def box11132_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram31_run0 0 0 4 7 (-82913654785435) true).map Grid.toRows)
private def box11132_2_gram31_right : Option (Grid 12) := box11132_2_gram31_rightRows.map Grid.ofRows
private theorem box11132_2_gram31_right_eq : splitChild? row11132Orientation.signs box11132_2_gram31_run0 0 0 4 7 (-82913654785435) true = box11132_2_gram31_right := by decide +kernel

private def box11132_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram31_left.bind (run row11132Orientation.signs 4 0x82a5a264a6747264))).map Grid.toRows)
private def box11132_2_gram32_run0 : Option (Grid 12) := box11132_2_gram32_run0Rows.map Grid.ofRows
private theorem box11132_2_gram32_run0_eq : (box11132_2_gram31_left.bind (run row11132Orientation.signs 4 0x82a5a264a6747264)) = box11132_2_gram32_run0 := by decide +kernel

private theorem box11132_2_gram32_run : box11132_2_gram31_left.bind (run row11132Orientation.signs 4 0x82a5a264a6747264) = box11132_2_gram32_run0 :=
  box11132_2_gram32_run0_eq

private def box11132_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram32_run0 0 0 3 4 (46276846076235) false).map Grid.toRows)
private def box11132_2_gram32_left : Option (Grid 12) := box11132_2_gram32_leftRows.map Grid.ofRows
private theorem box11132_2_gram32_left_eq : splitChild? row11132Orientation.signs box11132_2_gram32_run0 0 0 3 4 (46276846076235) false = box11132_2_gram32_left := by decide +kernel

private def box11132_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram32_run0 0 0 3 4 (46276846076235) true).map Grid.toRows)
private def box11132_2_gram32_right : Option (Grid 12) := box11132_2_gram32_rightRows.map Grid.ofRows
private theorem box11132_2_gram32_right_eq : splitChild? row11132Orientation.signs box11132_2_gram32_run0 0 0 3 4 (46276846076235) true = box11132_2_gram32_right := by decide +kernel

private def box11132_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram32_left.bind (run row11132Orientation.signs 17 0x312032a8a276217682b58574a364b25482437243321063a75487a387217672848743))).map Grid.toRows)
private def box11132_2_gram33_run0 : Option (Grid 12) := box11132_2_gram33_run0Rows.map Grid.ofRows
private theorem box11132_2_gram33_run0_eq : (box11132_2_gram32_left.bind (run row11132Orientation.signs 17 0x312032a8a276217682b58574a364b25482437243321063a75487a387217672848743)) = box11132_2_gram33_run0 := by decide +kernel

private theorem box11132_2_gram33_run : box11132_2_gram32_left.bind (run row11132Orientation.signs 17 0x312032a8a276217682b58574a364b25482437243321063a75487a387217672848743) = box11132_2_gram33_run0 :=
  box11132_2_gram33_run0_eq

def box11132_2_gram33 : Tree 12 := .close 17 0x312032a8a276217682b58574a364b25482437243321063a75487a387217672848743
private theorem box11132_2_gram33_checked : box11132_2_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram33_run (by decide +kernel)

private def box11132_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram32_right.bind (run row11132Orientation.signs 12 0x936242769274724353626342724070427261213032404031))).map Grid.toRows)
private def box11132_2_gram34_run0 : Option (Grid 12) := box11132_2_gram34_run0Rows.map Grid.ofRows
private theorem box11132_2_gram34_run0_eq : (box11132_2_gram32_right.bind (run row11132Orientation.signs 12 0x936242769274724353626342724070427261213032404031)) = box11132_2_gram34_run0 := by decide +kernel

private theorem box11132_2_gram34_run : box11132_2_gram32_right.bind (run row11132Orientation.signs 12 0x936242769274724353626342724070427261213032404031) = box11132_2_gram34_run0 :=
  box11132_2_gram34_run0_eq

private def box11132_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram34_run0 0 0 4 7 (-103244077464415) false).map Grid.toRows)
private def box11132_2_gram34_left : Option (Grid 12) := box11132_2_gram34_leftRows.map Grid.ofRows
private theorem box11132_2_gram34_left_eq : splitChild? row11132Orientation.signs box11132_2_gram34_run0 0 0 4 7 (-103244077464415) false = box11132_2_gram34_left := by decide +kernel

private def box11132_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram34_run0 0 0 4 7 (-103244077464415) true).map Grid.toRows)
private def box11132_2_gram34_right : Option (Grid 12) := box11132_2_gram34_rightRows.map Grid.ofRows
private theorem box11132_2_gram34_right_eq : splitChild? row11132Orientation.signs box11132_2_gram34_run0 0 0 4 7 (-103244077464415) true = box11132_2_gram34_right := by decide +kernel

private def box11132_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram34_left.bind (run row11132Orientation.signs 32 0xb18686b561a4b694b194b493b1938143b4829372653292617261824084b953b8b39898a786a7a17682a561a4b3848574a174a964b254937292619341874084b998a765a754a7a197a276a974a6749274917421749764724370428740))).map Grid.toRows)
private def box11132_2_gram35_run0 : Option (Grid 12) := box11132_2_gram35_run0Rows.map Grid.ofRows
private theorem box11132_2_gram35_run0_eq : (box11132_2_gram34_left.bind (run row11132Orientation.signs 32 0xb18686b561a4b694b194b493b1938143b4829372653292617261824084b953b8b39898a786a7a17682a561a4b3848574a174a964b254937292619341874084b998a765a754a7a197a276a974a6749274917421749764724370428740)) = box11132_2_gram35_run0 := by decide +kernel

private def box11132_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram35_run0.bind (run row11132Orientation.signs 14 0xb18686b561a4b694b194b493b1938143b48293726532926172618240))).map Grid.toRows)
private def box11132_2_gram35_run32 : Option (Grid 12) := box11132_2_gram35_run32Rows.map Grid.ofRows
private theorem box11132_2_gram35_run32_eq : (box11132_2_gram35_run0.bind (run row11132Orientation.signs 14 0xb18686b561a4b694b194b493b1938143b48293726532926172618240)) = box11132_2_gram35_run32 := by decide +kernel

private theorem box11132_2_gram35_run : box11132_2_gram34_left.bind (run row11132Orientation.signs 46 0xb18686b561a4b694b194b493b1938143b4829372653292617261824084b953b8b39898a786a7a17682a561a4b3848574a174a964b254937292619341874084b998a765a754a7a197a276a974a6749274917421749764724370428740) = box11132_2_gram35_run32 :=
  run_from_eq row11132Orientation.signs 32 14 0xb18686b561a4b694b194b493b1938143b4829372653292617261824084b953b8b39898a786a7a17682a561a4b3848574a174a964b254937292619341874084b998a765a754a7a197a276a974a6749274917421749764724370428740 box11132_2_gram35_run0_eq (box11132_2_gram35_run32_eq)

def box11132_2_gram35 : Tree 12 := .close 46 0xb18686b561a4b694b194b493b1938143b4829372653292617261824084b953b8b39898a786a7a17682a561a4b3848574a174a964b254937292619341874084b998a765a754a7a197a276a974a6749274917421749764724370428740
private theorem box11132_2_gram35_checked : box11132_2_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram35_run (by decide +kernel)

private def box11132_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram34_right.bind (run row11132Orientation.signs 4 0x7432427172417240))).map Grid.toRows)
private def box11132_2_gram36_run0 : Option (Grid 12) := box11132_2_gram36_run0Rows.map Grid.ofRows
private theorem box11132_2_gram36_run0_eq : (box11132_2_gram34_right.bind (run row11132Orientation.signs 4 0x7432427172417240)) = box11132_2_gram36_run0 := by decide +kernel

private theorem box11132_2_gram36_run : box11132_2_gram34_right.bind (run row11132Orientation.signs 4 0x7432427172417240) = box11132_2_gram36_run0 :=
  box11132_2_gram36_run0_eq

def box11132_2_gram36 : Tree 12 := .close 4 0x7432427172417240
private theorem box11132_2_gram36_checked : box11132_2_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram36_run (by decide +kernel)

def box11132_2_gram34 : Tree 12 := .split 12 0x936242769274724353626342724070427261213032404031 4 7 (-103244077464415) box11132_2_gram35 box11132_2_gram36
private theorem box11132_2_gram34_checked : box11132_2_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram34_run box11132_2_gram34_left_eq box11132_2_gram34_right_eq box11132_2_gram35_checked box11132_2_gram36_checked

def box11132_2_gram32 : Tree 12 := .split 4 0x82a5a264a6747264 3 4 (46276846076235) box11132_2_gram33 box11132_2_gram34
private theorem box11132_2_gram32_checked : box11132_2_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram32_run box11132_2_gram32_left_eq box11132_2_gram32_right_eq box11132_2_gram33_checked box11132_2_gram34_checked

private def box11132_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram31_right.bind (run row11132Orientation.signs 10 0x81a7a1767194619491849874a674917481748743))).map Grid.toRows)
private def box11132_2_gram37_run0 : Option (Grid 12) := box11132_2_gram37_run0Rows.map Grid.ofRows
private theorem box11132_2_gram37_run0_eq : (box11132_2_gram31_right.bind (run row11132Orientation.signs 10 0x81a7a1767194619491849874a674917481748743)) = box11132_2_gram37_run0 := by decide +kernel

private theorem box11132_2_gram37_run : box11132_2_gram31_right.bind (run row11132Orientation.signs 10 0x81a7a1767194619491849874a674917481748743) = box11132_2_gram37_run0 :=
  box11132_2_gram37_run0_eq

def box11132_2_gram37 : Tree 12 := .close 10 0x81a7a1767194619491849874a674917481748743
private theorem box11132_2_gram37_checked : box11132_2_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram37_run (by decide +kernel)

def box11132_2_gram31 : Tree 12 := .split 1 0x2140 4 7 (-82913654785435) box11132_2_gram32 box11132_2_gram37
private theorem box11132_2_gram31_checked : box11132_2_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box11132_2_gram31_run box11132_2_gram31_left_eq box11132_2_gram31_right_eq box11132_2_gram32_checked box11132_2_gram37_checked

private def box11132_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram30_right.bind (run row11132Orientation.signs 22 0x7083814380434031431074814031874043108143804340314310708480434031874043104031431084314031))).map Grid.toRows)
private def box11132_2_gram38_run0 : Option (Grid 12) := box11132_2_gram38_run0Rows.map Grid.ofRows
private theorem box11132_2_gram38_run0_eq : (box11132_2_gram30_right.bind (run row11132Orientation.signs 22 0x7083814380434031431074814031874043108143804340314310708480434031874043104031431084314031)) = box11132_2_gram38_run0 := by decide +kernel

private theorem box11132_2_gram38_run : box11132_2_gram30_right.bind (run row11132Orientation.signs 22 0x7083814380434031431074814031874043108143804340314310708480434031874043104031431084314031) = box11132_2_gram38_run0 :=
  box11132_2_gram38_run0_eq

private def box11132_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram38_run0 0 0 4 7 (-93147374871119) false).map Grid.toRows)
private def box11132_2_gram38_left : Option (Grid 12) := box11132_2_gram38_leftRows.map Grid.ofRows
private theorem box11132_2_gram38_left_eq : splitChild? row11132Orientation.signs box11132_2_gram38_run0 0 0 4 7 (-93147374871119) false = box11132_2_gram38_left := by decide +kernel

private def box11132_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_2_gram38_run0 0 0 4 7 (-93147374871119) true).map Grid.toRows)
private def box11132_2_gram38_right : Option (Grid 12) := box11132_2_gram38_rightRows.map Grid.ofRows
private theorem box11132_2_gram38_right_eq : splitChild? row11132Orientation.signs box11132_2_gram38_run0 0 0 4 7 (-93147374871119) true = box11132_2_gram38_right := by decide +kernel

private def box11132_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram38_left.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a264a6749764))).map Grid.toRows)
private def box11132_2_gram39_run0 : Option (Grid 12) := box11132_2_gram39_run0Rows.map Grid.ofRows
private theorem box11132_2_gram39_run0_eq : (box11132_2_gram38_left.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a264a6749764)) = box11132_2_gram39_run0 := by decide +kernel

private theorem box11132_2_gram39_run : box11132_2_gram38_left.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a264a6749764) = box11132_2_gram39_run0 :=
  box11132_2_gram39_run0_eq

def box11132_2_gram39 : Tree 12 := .close 10 0x84b9b482824084b998a782a5a964a264a6749764
private theorem box11132_2_gram39_checked : box11132_2_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box11132_2_gram39_run (by decide +kernel)

private def box11132_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_2_gram38_right.bind (run row11132Orientation.signs 2 0x84718740))).map Grid.toRows)
private def box11132_2_gram40_run0 : Option (Grid 12) := box11132_2_gram40_run0Rows.map Grid.ofRows
private theorem box11132_2_gram40_run0_eq : (box11132_2_gram38_right.bind (run row11132Orientation.signs 2 0x84718740)) = box11132_2_gram40_run0 := by decide +kernel

private theorem box11132_2_gram40_run : box11132_2_gram38_right.bind (run row11132Orientation.signs 2 0x84718740) = box11132_2_gram40_run0 :=
  box11132_2_gram40_run0_eq

def box11132_2_gram40 : Tree 12 := .close 2 0x84718740
private theorem box11132_2_gram40_checked : box11132_2_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box11132_2_gram40_run (by decide +kernel)

def box11132_2_gram38 : Tree 12 := .split 22 0x7083814380434031431074814031874043108143804340314310708480434031874043104031431084314031 4 7 (-93147374871119) box11132_2_gram39 box11132_2_gram40
private theorem box11132_2_gram38_checked : box11132_2_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram38_run box11132_2_gram38_left_eq box11132_2_gram38_right_eq box11132_2_gram39_checked box11132_2_gram40_checked

def box11132_2_gram30 : Tree 12 := .split 1 0x5476 3 4 (76800162228585) box11132_2_gram31 box11132_2_gram38
private theorem box11132_2_gram30_checked : box11132_2_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_2_gram30_run box11132_2_gram30_left_eq box11132_2_gram30_right_eq box11132_2_gram31_checked box11132_2_gram38_checked

def box11132_2_gram0 : Tree 12 := .split 3 0x321074a982a4 4 7 (-123574500143394) box11132_2_gram1 box11132_2_gram30
private theorem box11132_2_gram0_checked : box11132_2_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_2_start = true :=
  Tree.checkToFrom_split_eq box11132_2_gram0_run box11132_2_gram0_left_eq box11132_2_gram0_right_eq box11132_2_gram1_checked box11132_2_gram30_checked

def box11132_2 : CoherenceTree 12 := .box box11132_2_gram0

theorem box11132_2_checked : box11132_2.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11132_2_gram0)
    box11132_2_start_eq box11132_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
