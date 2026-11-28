module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_0_gram3_run : box27031_0_gram2_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram2_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram2_left

private def box27031_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram2_left 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27031_0_gram3_left : Option (Grid 12) := box27031_0_gram3_leftRows.map Grid.ofRows
private theorem box27031_0_gram3_left_eq : splitChild? row27031Orientation.signs box27031_0_gram2_left 0 0 4 7 (-108883598559678) false = box27031_0_gram3_left := by decide +kernel

private def box27031_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram2_left 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27031_0_gram3_right : Option (Grid 12) := box27031_0_gram3_rightRows.map Grid.ofRows
private theorem box27031_0_gram3_right_eq : splitChild? row27031Orientation.signs box27031_0_gram2_left 0 0 4 7 (-108883598559678) true = box27031_0_gram3_right := by decide +kernel

private def box27031_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram3_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_0_gram4_run0 : Option (Grid 12) := box27031_0_gram4_run0Rows.map Grid.ofRows
private theorem box27031_0_gram4_run0_eq : (box27031_0_gram3_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_0_gram4_run0 := by decide +kernel

private theorem box27031_0_gram4_run : box27031_0_gram3_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_0_gram4_run0 :=
  box27031_0_gram4_run0_eq

private def box27031_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram4_run0 0 0 0 10 (-156273863400989) false).map Grid.toRows)
private def box27031_0_gram4_left : Option (Grid 12) := box27031_0_gram4_leftRows.map Grid.ofRows
private theorem box27031_0_gram4_left_eq : splitChild? row27031Orientation.signs box27031_0_gram4_run0 0 0 0 10 (-156273863400989) false = box27031_0_gram4_left := by decide +kernel

private def box27031_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram4_run0 0 0 0 10 (-156273863400989) true).map Grid.toRows)
private def box27031_0_gram4_right : Option (Grid 12) := box27031_0_gram4_rightRows.map Grid.ofRows
private theorem box27031_0_gram4_right_eq : splitChild? row27031Orientation.signs box27031_0_gram4_run0 0 0 0 10 (-156273863400989) true = box27031_0_gram4_right := by decide +kernel

private def box27031_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram4_left.bind (run row27031Orientation.signs 5 0x80a150a1a130a320a410))).map Grid.toRows)
private def box27031_0_gram5_run0 : Option (Grid 12) := box27031_0_gram5_run0Rows.map Grid.ofRows
private theorem box27031_0_gram5_run0_eq : (box27031_0_gram4_left.bind (run row27031Orientation.signs 5 0x80a150a1a130a320a410)) = box27031_0_gram5_run0 := by decide +kernel

private theorem box27031_0_gram5_run : box27031_0_gram4_left.bind (run row27031Orientation.signs 5 0x80a150a1a130a320a410) = box27031_0_gram5_run0 :=
  box27031_0_gram5_run0_eq

private def box27031_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram5_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram5_left : Option (Grid 12) := box27031_0_gram5_leftRows.map Grid.ofRows
private theorem box27031_0_gram5_left_eq : splitChild? row27031Orientation.signs box27031_0_gram5_run0 0 0 0 7 (61246738316794) false = box27031_0_gram5_left := by decide +kernel

private def box27031_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram5_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram5_right : Option (Grid 12) := box27031_0_gram5_rightRows.map Grid.ofRows
private theorem box27031_0_gram5_right_eq : splitChild? row27031Orientation.signs box27031_0_gram5_run0 0 0 0 7 (61246738316794) true = box27031_0_gram5_right := by decide +kernel

private def box27031_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram5_left.bind (run row27031Orientation.signs 7 0x42312130325052a775a0a2704270))).map Grid.toRows)
private def box27031_0_gram6_run0 : Option (Grid 12) := box27031_0_gram6_run0Rows.map Grid.ofRows
private theorem box27031_0_gram6_run0_eq : (box27031_0_gram5_left.bind (run row27031Orientation.signs 7 0x42312130325052a775a0a2704270)) = box27031_0_gram6_run0 := by decide +kernel

private theorem box27031_0_gram6_run : box27031_0_gram5_left.bind (run row27031Orientation.signs 7 0x42312130325052a775a0a2704270) = box27031_0_gram6_run0 :=
  box27031_0_gram6_run0_eq

private def box27031_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram6_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram6_left : Option (Grid 12) := box27031_0_gram6_leftRows.map Grid.ofRows
private theorem box27031_0_gram6_left_eq : splitChild? row27031Orientation.signs box27031_0_gram6_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram6_left := by decide +kernel

private def box27031_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram6_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram6_right : Option (Grid 12) := box27031_0_gram6_rightRows.map Grid.ofRows
private theorem box27031_0_gram6_right_eq : splitChild? row27031Orientation.signs box27031_0_gram6_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram6_right := by decide +kernel

private def box27031_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram6_left.bind (run row27031Orientation.signs 7 0x42312130325052a77540541050a7))).map Grid.toRows)
private def box27031_0_gram7_run0 : Option (Grid 12) := box27031_0_gram7_run0Rows.map Grid.ofRows
private theorem box27031_0_gram7_run0_eq : (box27031_0_gram6_left.bind (run row27031Orientation.signs 7 0x42312130325052a77540541050a7)) = box27031_0_gram7_run0 := by decide +kernel

private theorem box27031_0_gram7_run : box27031_0_gram6_left.bind (run row27031Orientation.signs 7 0x42312130325052a77540541050a7) = box27031_0_gram7_run0 :=
  box27031_0_gram7_run0_eq

private def box27031_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram7_run0 0 0 0 10 (-180215591223218) false).map Grid.toRows)
private def box27031_0_gram7_left : Option (Grid 12) := box27031_0_gram7_leftRows.map Grid.ofRows
private theorem box27031_0_gram7_left_eq : splitChild? row27031Orientation.signs box27031_0_gram7_run0 0 0 0 10 (-180215591223218) false = box27031_0_gram7_left := by decide +kernel

private def box27031_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram7_run0 0 0 0 10 (-180215591223218) true).map Grid.toRows)
private def box27031_0_gram7_right : Option (Grid 12) := box27031_0_gram7_rightRows.map Grid.ofRows
private theorem box27031_0_gram7_right_eq : splitChild? row27031Orientation.signs box27031_0_gram7_run0 0 0 0 10 (-180215591223218) true = box27031_0_gram7_right := by decide +kernel

private def box27031_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram7_left.bind (run row27031Orientation.signs 5 0x7052504175a054a0a410))).map Grid.toRows)
private def box27031_0_gram8_run0 : Option (Grid 12) := box27031_0_gram8_run0Rows.map Grid.ofRows
private theorem box27031_0_gram8_run0_eq : (box27031_0_gram7_left.bind (run row27031Orientation.signs 5 0x7052504175a054a0a410)) = box27031_0_gram8_run0 := by decide +kernel

private theorem box27031_0_gram8_run : box27031_0_gram7_left.bind (run row27031Orientation.signs 5 0x7052504175a054a0a410) = box27031_0_gram8_run0 :=
  box27031_0_gram8_run0_eq

def box27031_0_gram8 : Tree 12 := .close 5 0x7052504175a054a0a410
private theorem box27031_0_gram8_checked : box27031_0_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram8_run (by decide +kernel)

private def box27031_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram7_right.bind (run row27031Orientation.signs 12 0x21402130321042a721433240a42042a7a42042a7a270a410))).map Grid.toRows)
private def box27031_0_gram9_run0 : Option (Grid 12) := box27031_0_gram9_run0Rows.map Grid.ofRows
private theorem box27031_0_gram9_run0_eq : (box27031_0_gram7_right.bind (run row27031Orientation.signs 12 0x21402130321042a721433240a42042a7a42042a7a270a410)) = box27031_0_gram9_run0 := by decide +kernel

private theorem box27031_0_gram9_run : box27031_0_gram7_right.bind (run row27031Orientation.signs 12 0x21402130321042a721433240a42042a7a42042a7a270a410) = box27031_0_gram9_run0 :=
  box27031_0_gram9_run0_eq

def box27031_0_gram9 : Tree 12 := .close 12 0x21402130321042a721433240a42042a7a42042a7a270a410
private theorem box27031_0_gram9_checked : box27031_0_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram9_run (by decide +kernel)

def box27031_0_gram7 : Tree 12 := .split 7 0x42312130325052a77540541050a7 0 10 (-180215591223218) box27031_0_gram8 box27031_0_gram9
private theorem box27031_0_gram7_checked : box27031_0_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram7_run box27031_0_gram7_left_eq box27031_0_gram7_right_eq box27031_0_gram8_checked box27031_0_gram9_checked

private def box27031_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7))).map Grid.toRows)
private def box27031_0_gram10_run0 : Option (Grid 12) := box27031_0_gram10_run0Rows.map Grid.ofRows
private theorem box27031_0_gram10_run0_eq : (box27031_0_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7)) = box27031_0_gram10_run0 := by decide +kernel

private theorem box27031_0_gram10_run : box27031_0_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7) = box27031_0_gram10_run0 :=
  box27031_0_gram10_run0_eq

def box27031_0_gram10 : Tree 12 := .close 3 0x4321214042a7
private theorem box27031_0_gram10_checked : box27031_0_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram10_run (by decide +kernel)

def box27031_0_gram6 : Tree 12 := .split 7 0x42312130325052a775a0a2704270 4 7 (-156520458802562) box27031_0_gram7 box27031_0_gram10
private theorem box27031_0_gram6_checked : box27031_0_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram6_run box27031_0_gram6_left_eq box27031_0_gram6_right_eq box27031_0_gram7_checked box27031_0_gram10_checked

private theorem box27031_0_gram11_run : box27031_0_gram5_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram5_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram5_right

private def box27031_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram5_right 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram11_left : Option (Grid 12) := box27031_0_gram11_leftRows.map Grid.ofRows
private theorem box27031_0_gram11_left_eq : splitChild? row27031Orientation.signs box27031_0_gram5_right 0 0 4 7 (-156520458802562) false = box27031_0_gram11_left := by decide +kernel

private def box27031_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram5_right 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram11_right : Option (Grid 12) := box27031_0_gram11_rightRows.map Grid.ofRows
private theorem box27031_0_gram11_right_eq : splitChild? row27031Orientation.signs box27031_0_gram5_right 0 0 4 7 (-156520458802562) true = box27031_0_gram11_right := by decide +kernel

private def box27031_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram11_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_0_gram12_run0 : Option (Grid 12) := box27031_0_gram12_run0Rows.map Grid.ofRows
private theorem box27031_0_gram12_run0_eq : (box27031_0_gram11_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_0_gram12_run0 := by decide +kernel

private theorem box27031_0_gram12_run : box27031_0_gram11_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_0_gram12_run0 :=
  box27031_0_gram12_run0_eq

private def box27031_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram12_run0 0 0 0 10 (-180215591223218) false).map Grid.toRows)
private def box27031_0_gram12_left : Option (Grid 12) := box27031_0_gram12_leftRows.map Grid.ofRows
private theorem box27031_0_gram12_left_eq : splitChild? row27031Orientation.signs box27031_0_gram12_run0 0 0 0 10 (-180215591223218) false = box27031_0_gram12_left := by decide +kernel

private def box27031_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram12_run0 0 0 0 10 (-180215591223218) true).map Grid.toRows)
private def box27031_0_gram12_right : Option (Grid 12) := box27031_0_gram12_rightRows.map Grid.ofRows
private theorem box27031_0_gram12_right_eq : splitChild? row27031Orientation.signs box27031_0_gram12_run0 0 0 0 10 (-180215591223218) true = box27031_0_gram12_right := by decide +kernel

private def box27031_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram12_left.bind (run row27031Orientation.signs 11 0xa210a19791a471a4a974a941a431a350a130a320a410))).map Grid.toRows)
private def box27031_0_gram13_run0 : Option (Grid 12) := box27031_0_gram13_run0Rows.map Grid.ofRows
private theorem box27031_0_gram13_run0_eq : (box27031_0_gram12_left.bind (run row27031Orientation.signs 11 0xa210a19791a471a4a974a941a431a350a130a320a410)) = box27031_0_gram13_run0 := by decide +kernel

private theorem box27031_0_gram13_run : box27031_0_gram12_left.bind (run row27031Orientation.signs 11 0xa210a19791a471a4a974a941a431a350a130a320a410) = box27031_0_gram13_run0 :=
  box27031_0_gram13_run0_eq

def box27031_0_gram13 : Tree 12 := .close 11 0xa210a19791a471a4a974a941a431a350a130a320a410
private theorem box27031_0_gram13_checked : box27031_0_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram13_run (by decide +kernel)

private def box27031_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram12_right.bind (run row27031Orientation.signs 6 0x213042a732a0a270a410a310))).map Grid.toRows)
private def box27031_0_gram14_run0 : Option (Grid 12) := box27031_0_gram14_run0Rows.map Grid.ofRows
private theorem box27031_0_gram14_run0_eq : (box27031_0_gram12_right.bind (run row27031Orientation.signs 6 0x213042a732a0a270a410a310)) = box27031_0_gram14_run0 := by decide +kernel

private theorem box27031_0_gram14_run : box27031_0_gram12_right.bind (run row27031Orientation.signs 6 0x213042a732a0a270a410a310) = box27031_0_gram14_run0 :=
  box27031_0_gram14_run0_eq

private def box27031_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram14_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram14_left : Option (Grid 12) := box27031_0_gram14_leftRows.map Grid.ofRows
private theorem box27031_0_gram14_left_eq : splitChild? row27031Orientation.signs box27031_0_gram14_run0 0 0 0 7 (85065168438236) false = box27031_0_gram14_left := by decide +kernel

private def box27031_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram14_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram14_right : Option (Grid 12) := box27031_0_gram14_rightRows.map Grid.ofRows
private theorem box27031_0_gram14_right_eq : splitChild? row27031Orientation.signs box27031_0_gram14_run0 0 0 0 7 (85065168438236) true = box27031_0_gram14_right := by decide +kernel

private def box27031_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram14_left.bind (run row27031Orientation.signs 18 0x432142702140213042a7a4703240a42042a742313250a42052a742a7423175a032a0a270))).map Grid.toRows)
private def box27031_0_gram15_run0 : Option (Grid 12) := box27031_0_gram15_run0Rows.map Grid.ofRows
private theorem box27031_0_gram15_run0_eq : (box27031_0_gram14_left.bind (run row27031Orientation.signs 18 0x432142702140213042a7a4703240a42042a742313250a42052a742a7423175a032a0a270)) = box27031_0_gram15_run0 := by decide +kernel

private theorem box27031_0_gram15_run : box27031_0_gram14_left.bind (run row27031Orientation.signs 18 0x432142702140213042a7a4703240a42042a742313250a42052a742a7423175a032a0a270) = box27031_0_gram15_run0 :=
  box27031_0_gram15_run0_eq

def box27031_0_gram15 : Tree 12 := .close 18 0x432142702140213042a7a4703240a42042a742313250a42052a742a7423175a032a0a270
private theorem box27031_0_gram15_checked : box27031_0_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram15_run (by decide +kernel)

private def box27031_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram14_right.bind (run row27031Orientation.signs 8 0x4231a1302130a32032a0a370a2707320))).map Grid.toRows)
private def box27031_0_gram16_run0 : Option (Grid 12) := box27031_0_gram16_run0Rows.map Grid.ofRows
private theorem box27031_0_gram16_run0_eq : (box27031_0_gram14_right.bind (run row27031Orientation.signs 8 0x4231a1302130a32032a0a370a2707320)) = box27031_0_gram16_run0 := by decide +kernel

private theorem box27031_0_gram16_run : box27031_0_gram14_right.bind (run row27031Orientation.signs 8 0x4231a1302130a32032a0a370a2707320) = box27031_0_gram16_run0 :=
  box27031_0_gram16_run0_eq

private def box27031_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram16_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram16_left : Option (Grid 12) := box27031_0_gram16_leftRows.map Grid.ofRows
private theorem box27031_0_gram16_left_eq : splitChild? row27031Orientation.signs box27031_0_gram16_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram16_left := by decide +kernel

private def box27031_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram16_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram16_right : Option (Grid 12) := box27031_0_gram16_rightRows.map Grid.ofRows
private theorem box27031_0_gram16_right_eq : splitChild? row27031Orientation.signs box27031_0_gram16_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram16_right := by decide +kernel

private def box27031_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram16_left.bind (run row27031Orientation.signs 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140))).map Grid.toRows)
private def box27031_0_gram17_run0 : Option (Grid 12) := box27031_0_gram17_run0Rows.map Grid.ofRows
private theorem box27031_0_gram17_run0_eq : (box27031_0_gram16_left.bind (run row27031Orientation.signs 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140)) = box27031_0_gram17_run0 := by decide +kernel

private theorem box27031_0_gram17_run : box27031_0_gram16_left.bind (run row27031Orientation.signs 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140) = box27031_0_gram17_run0 :=
  box27031_0_gram17_run0_eq

def box27031_0_gram17 : Tree 12 := .close 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140
private theorem box27031_0_gram17_checked : box27031_0_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram17_run (by decide +kernel)

private def box27031_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram18_run0 : Option (Grid 12) := box27031_0_gram18_run0Rows.map Grid.ofRows
private theorem box27031_0_gram18_run0_eq : (box27031_0_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram18_run0 := by decide +kernel

private theorem box27031_0_gram18_run : box27031_0_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram18_run0 :=
  box27031_0_gram18_run0_eq

def box27031_0_gram18 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram18_checked : box27031_0_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram18_run (by decide +kernel)

def box27031_0_gram16 : Tree 12 := .split 8 0x4231a1302130a32032a0a370a2707320 4 7 (-180338888924004) box27031_0_gram17 box27031_0_gram18
private theorem box27031_0_gram16_checked : box27031_0_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram16_run box27031_0_gram16_left_eq box27031_0_gram16_right_eq box27031_0_gram17_checked box27031_0_gram18_checked

def box27031_0_gram14 : Tree 12 := .split 6 0x213042a732a0a270a410a310 0 7 (85065168438236) box27031_0_gram15 box27031_0_gram16
private theorem box27031_0_gram14_checked : box27031_0_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram14_run box27031_0_gram14_left_eq box27031_0_gram14_right_eq box27031_0_gram15_checked box27031_0_gram16_checked

def box27031_0_gram12 : Tree 12 := .split 3 0x917471947140 0 10 (-180215591223218) box27031_0_gram13 box27031_0_gram14
private theorem box27031_0_gram12_checked : box27031_0_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram12_run box27031_0_gram12_left_eq box27031_0_gram12_right_eq box27031_0_gram13_checked box27031_0_gram14_checked

private def box27031_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram11_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_0_gram19_run0 : Option (Grid 12) := box27031_0_gram19_run0Rows.map Grid.ofRows
private theorem box27031_0_gram19_run0_eq : (box27031_0_gram11_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_0_gram19_run0 := by decide +kernel

private theorem box27031_0_gram19_run : box27031_0_gram11_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_0_gram19_run0 :=
  box27031_0_gram19_run0_eq

private def box27031_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram19_run0 0 0 0 10 (-180215591223218) false).map Grid.toRows)
private def box27031_0_gram19_left : Option (Grid 12) := box27031_0_gram19_leftRows.map Grid.ofRows
private theorem box27031_0_gram19_left_eq : splitChild? row27031Orientation.signs box27031_0_gram19_run0 0 0 0 10 (-180215591223218) false = box27031_0_gram19_left := by decide +kernel

private def box27031_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram19_run0 0 0 0 10 (-180215591223218) true).map Grid.toRows)
private def box27031_0_gram19_right : Option (Grid 12) := box27031_0_gram19_rightRows.map Grid.ofRows
private theorem box27031_0_gram19_right_eq : splitChild? row27031Orientation.signs box27031_0_gram19_run0 0 0 0 10 (-180215591223218) true = box27031_0_gram19_right := by decide +kernel

private def box27031_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram19_left.bind (run row27031Orientation.signs 7 0xa174a43171a0a350a130a320a410))).map Grid.toRows)
private def box27031_0_gram20_run0 : Option (Grid 12) := box27031_0_gram20_run0Rows.map Grid.ofRows
private theorem box27031_0_gram20_run0_eq : (box27031_0_gram19_left.bind (run row27031Orientation.signs 7 0xa174a43171a0a350a130a320a410)) = box27031_0_gram20_run0 := by decide +kernel

private theorem box27031_0_gram20_run : box27031_0_gram19_left.bind (run row27031Orientation.signs 7 0xa174a43171a0a350a130a320a410) = box27031_0_gram20_run0 :=
  box27031_0_gram20_run0_eq

def box27031_0_gram20 : Tree 12 := .close 7 0xa174a43171a0a350a130a320a410
private theorem box27031_0_gram20_checked : box27031_0_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram20_run (by decide +kernel)

private def box27031_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram19_right.bind (run row27031Orientation.signs 30 0x70a880a48043a472704242318470325087408430a2304230213052a742a780a787a132a07540a340a23071a484a154a150a1a34187a075a0a470a130))).map Grid.toRows)
private def box27031_0_gram21_run0 : Option (Grid 12) := box27031_0_gram21_run0Rows.map Grid.ofRows
private theorem box27031_0_gram21_run0_eq : (box27031_0_gram19_right.bind (run row27031Orientation.signs 30 0x70a880a48043a472704242318470325087408430a2304230213052a742a780a787a132a07540a340a23071a484a154a150a1a34187a075a0a470a130)) = box27031_0_gram21_run0 := by decide +kernel

private theorem box27031_0_gram21_run : box27031_0_gram19_right.bind (run row27031Orientation.signs 30 0x70a880a48043a472704242318470325087408430a2304230213052a742a780a787a132a07540a340a23071a484a154a150a1a34187a075a0a470a130) = box27031_0_gram21_run0 :=
  box27031_0_gram21_run0_eq

def box27031_0_gram21 : Tree 12 := .close 30 0x70a880a48043a472704242318470325087408430a2304230213052a742a780a787a132a07540a340a23071a484a154a150a1a34187a075a0a470a130
private theorem box27031_0_gram21_checked : box27031_0_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram21_run (by decide +kernel)

def box27031_0_gram19 : Tree 12 := .split 1 0x7140 0 10 (-180215591223218) box27031_0_gram20 box27031_0_gram21
private theorem box27031_0_gram19_checked : box27031_0_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram19_run box27031_0_gram19_left_eq box27031_0_gram19_right_eq box27031_0_gram20_checked box27031_0_gram21_checked

def box27031_0_gram11 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box27031_0_gram12 box27031_0_gram19
private theorem box27031_0_gram11_checked : box27031_0_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram11_run box27031_0_gram11_left_eq box27031_0_gram11_right_eq box27031_0_gram12_checked box27031_0_gram19_checked

def box27031_0_gram5 : Tree 12 := .split 5 0x80a150a1a130a320a410 0 7 (61246738316794) box27031_0_gram6 box27031_0_gram11
private theorem box27031_0_gram5_checked : box27031_0_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram5_run box27031_0_gram5_left_eq box27031_0_gram5_right_eq box27031_0_gram6_checked box27031_0_gram11_checked

private theorem box27031_0_gram22_run : box27031_0_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram4_right

private def box27031_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram4_right 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram22_left : Option (Grid 12) := box27031_0_gram22_leftRows.map Grid.ofRows
private theorem box27031_0_gram22_left_eq : splitChild? row27031Orientation.signs box27031_0_gram4_right 0 0 0 7 (61246738316794) false = box27031_0_gram22_left := by decide +kernel

private def box27031_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram4_right 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram22_right : Option (Grid 12) := box27031_0_gram22_rightRows.map Grid.ofRows
private theorem box27031_0_gram22_right_eq : splitChild? row27031Orientation.signs box27031_0_gram4_right 0 0 0 7 (61246738316794) true = box27031_0_gram22_right := by decide +kernel

private def box27031_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram22_left.bind (run row27031Orientation.signs 2 0x80a787a0))).map Grid.toRows)
private def box27031_0_gram23_run0 : Option (Grid 12) := box27031_0_gram23_run0Rows.map Grid.ofRows
private theorem box27031_0_gram23_run0_eq : (box27031_0_gram22_left.bind (run row27031Orientation.signs 2 0x80a787a0)) = box27031_0_gram23_run0 := by decide +kernel

private theorem box27031_0_gram23_run : box27031_0_gram22_left.bind (run row27031Orientation.signs 2 0x80a787a0) = box27031_0_gram23_run0 :=
  box27031_0_gram23_run0_eq

private def box27031_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram23_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram23_left : Option (Grid 12) := box27031_0_gram23_leftRows.map Grid.ofRows
private theorem box27031_0_gram23_left_eq : splitChild? row27031Orientation.signs box27031_0_gram23_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram23_left := by decide +kernel

private def box27031_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram23_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram23_right : Option (Grid 12) := box27031_0_gram23_rightRows.map Grid.ofRows
private theorem box27031_0_gram23_right_eq : splitChild? row27031Orientation.signs box27031_0_gram23_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram23_right := by decide +kernel

private def box27031_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram23_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram24_run0 : Option (Grid 12) := box27031_0_gram24_run0Rows.map Grid.ofRows
private theorem box27031_0_gram24_run0_eq : (box27031_0_gram23_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram24_run0 := by decide +kernel

private theorem box27031_0_gram24_run : box27031_0_gram23_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram24_run0 :=
  box27031_0_gram24_run0_eq

private def box27031_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram24_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram24_left : Option (Grid 12) := box27031_0_gram24_leftRows.map Grid.ofRows
private theorem box27031_0_gram24_left_eq : splitChild? row27031Orientation.signs box27031_0_gram24_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram24_left := by decide +kernel

private def box27031_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram24_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram24_right : Option (Grid 12) := box27031_0_gram24_rightRows.map Grid.ofRows
private theorem box27031_0_gram24_right_eq : splitChild? row27031Orientation.signs box27031_0_gram24_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram24_right := by decide +kernel

private def box27031_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram24_left.bind (run row27031Orientation.signs 3 0x80a787a0a130))).map Grid.toRows)
private def box27031_0_gram25_run0 : Option (Grid 12) := box27031_0_gram25_run0Rows.map Grid.ofRows
private theorem box27031_0_gram25_run0_eq : (box27031_0_gram24_left.bind (run row27031Orientation.signs 3 0x80a787a0a130)) = box27031_0_gram25_run0 := by decide +kernel

private theorem box27031_0_gram25_run : box27031_0_gram24_left.bind (run row27031Orientation.signs 3 0x80a787a0a130) = box27031_0_gram25_run0 :=
  box27031_0_gram25_run0_eq

private def box27031_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram25_run0 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27031_0_gram25_left : Option (Grid 12) := box27031_0_gram25_leftRows.map Grid.ofRows
private theorem box27031_0_gram25_left_eq : splitChild? row27031Orientation.signs box27031_0_gram25_run0 0 0 0 7 (37428308195352) false = box27031_0_gram25_left := by decide +kernel

private def box27031_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram25_run0 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27031_0_gram25_right : Option (Grid 12) := box27031_0_gram25_rightRows.map Grid.ofRows
private theorem box27031_0_gram25_right_eq : splitChild? row27031Orientation.signs box27031_0_gram25_run0 0 0 0 7 (37428308195352) true = box27031_0_gram25_right := by decide +kernel

private def box27031_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram25_left.bind (run row27031Orientation.signs 8 0x70a887408430841080a787a080a787a0))).map Grid.toRows)
private def box27031_0_gram26_run0 : Option (Grid 12) := box27031_0_gram26_run0Rows.map Grid.ofRows
private theorem box27031_0_gram26_run0_eq : (box27031_0_gram25_left.bind (run row27031Orientation.signs 8 0x70a887408430841080a787a080a787a0)) = box27031_0_gram26_run0 := by decide +kernel

private theorem box27031_0_gram26_run : box27031_0_gram25_left.bind (run row27031Orientation.signs 8 0x70a887408430841080a787a080a787a0) = box27031_0_gram26_run0 :=
  box27031_0_gram26_run0_eq

def box27031_0_gram26 : Tree 12 := .close 8 0x70a887408430841080a787a080a787a0
private theorem box27031_0_gram26_checked : box27031_0_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram26_run (by decide +kernel)

private def box27031_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram25_right.bind (run row27031Orientation.signs 6 0x9072904192a79174a2707140))).map Grid.toRows)
private def box27031_0_gram27_run0 : Option (Grid 12) := box27031_0_gram27_run0Rows.map Grid.ofRows
private theorem box27031_0_gram27_run0_eq : (box27031_0_gram25_right.bind (run row27031Orientation.signs 6 0x9072904192a79174a2707140)) = box27031_0_gram27_run0 := by decide +kernel

private theorem box27031_0_gram27_run : box27031_0_gram25_right.bind (run row27031Orientation.signs 6 0x9072904192a79174a2707140) = box27031_0_gram27_run0 :=
  box27031_0_gram27_run0_eq

private def box27031_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram27_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram27_left : Option (Grid 12) := box27031_0_gram27_leftRows.map Grid.ofRows
private theorem box27031_0_gram27_left_eq : splitChild? row27031Orientation.signs box27031_0_gram27_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram27_left := by decide +kernel

private def box27031_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram27_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram27_right : Option (Grid 12) := box27031_0_gram27_rightRows.map Grid.ofRows
private theorem box27031_0_gram27_right_eq : splitChild? row27031Orientation.signs box27031_0_gram27_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram27_right := by decide +kernel

private def box27031_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram27_left.bind (run row27031Orientation.signs 8 0x31909170934071407194917490747140))).map Grid.toRows)
private def box27031_0_gram28_run0 : Option (Grid 12) := box27031_0_gram28_run0Rows.map Grid.ofRows
private theorem box27031_0_gram28_run0_eq : (box27031_0_gram27_left.bind (run row27031Orientation.signs 8 0x31909170934071407194917490747140)) = box27031_0_gram28_run0 := by decide +kernel

private theorem box27031_0_gram28_run : box27031_0_gram27_left.bind (run row27031Orientation.signs 8 0x31909170934071407194917490747140) = box27031_0_gram28_run0 :=
  box27031_0_gram28_run0_eq

def box27031_0_gram28 : Tree 12 := .close 8 0x31909170934071407194917490747140
private theorem box27031_0_gram28_checked : box27031_0_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram28_run (by decide +kernel)

private def box27031_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram29_run0 : Option (Grid 12) := box27031_0_gram29_run0Rows.map Grid.ofRows
private theorem box27031_0_gram29_run0_eq : (box27031_0_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram29_run0 := by decide +kernel

private theorem box27031_0_gram29_run : box27031_0_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram29_run0 :=
  box27031_0_gram29_run0_eq

def box27031_0_gram29 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram29_checked : box27031_0_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram29_run (by decide +kernel)

def box27031_0_gram27 : Tree 12 := .split 6 0x9072904192a79174a2707140 4 7 (-180338888924004) box27031_0_gram28 box27031_0_gram29
private theorem box27031_0_gram27_checked : box27031_0_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram27_run box27031_0_gram27_left_eq box27031_0_gram27_right_eq box27031_0_gram28_checked box27031_0_gram29_checked

def box27031_0_gram25 : Tree 12 := .split 3 0x80a787a0a130 0 7 (37428308195352) box27031_0_gram26 box27031_0_gram27
private theorem box27031_0_gram25_checked : box27031_0_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram25_run box27031_0_gram25_left_eq box27031_0_gram25_right_eq box27031_0_gram26_checked box27031_0_gram27_checked

private def box27031_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram24_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_0_gram30_run0 : Option (Grid 12) := box27031_0_gram30_run0Rows.map Grid.ofRows
private theorem box27031_0_gram30_run0_eq : (box27031_0_gram24_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_0_gram30_run0 := by decide +kernel

private theorem box27031_0_gram30_run : box27031_0_gram24_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_0_gram30_run0 :=
  box27031_0_gram30_run0_eq

private def box27031_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram30_run0 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27031_0_gram30_left : Option (Grid 12) := box27031_0_gram30_leftRows.map Grid.ofRows
private theorem box27031_0_gram30_left_eq : splitChild? row27031Orientation.signs box27031_0_gram30_run0 0 0 0 7 (37428308195352) false = box27031_0_gram30_left := by decide +kernel

private def box27031_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram30_run0 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27031_0_gram30_right : Option (Grid 12) := box27031_0_gram30_rightRows.map Grid.ofRows
private theorem box27031_0_gram30_right_eq : splitChild? row27031Orientation.signs box27031_0_gram30_run0 0 0 0 7 (37428308195352) true = box27031_0_gram30_right := by decide +kernel

private def box27031_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram30_left.bind (run row27031Orientation.signs 22 0x87a08740843080a7804387a08470804187a08470841080a7804187a08470804187a0847080a787a080a787a0))).map Grid.toRows)
private def box27031_0_gram31_run0 : Option (Grid 12) := box27031_0_gram31_run0Rows.map Grid.ofRows
private theorem box27031_0_gram31_run0_eq : (box27031_0_gram30_left.bind (run row27031Orientation.signs 22 0x87a08740843080a7804387a08470804187a08470841080a7804187a08470804187a0847080a787a080a787a0)) = box27031_0_gram31_run0 := by decide +kernel

private theorem box27031_0_gram31_run : box27031_0_gram30_left.bind (run row27031Orientation.signs 22 0x87a08740843080a7804387a08470804187a08470841080a7804187a08470804187a0847080a787a080a787a0) = box27031_0_gram31_run0 :=
  box27031_0_gram31_run0_eq

def box27031_0_gram31 : Tree 12 := .close 22 0x87a08740843080a7804387a08470804187a08470841080a7804187a08470804187a0847080a787a080a787a0
private theorem box27031_0_gram31_checked : box27031_0_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram31_run (by decide +kernel)

private def box27031_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram30_right.bind (run row27031Orientation.signs 3 0x87a080a787a0))).map Grid.toRows)
private def box27031_0_gram32_run0 : Option (Grid 12) := box27031_0_gram32_run0Rows.map Grid.ofRows
private theorem box27031_0_gram32_run0_eq : (box27031_0_gram30_right.bind (run row27031Orientation.signs 3 0x87a080a787a0)) = box27031_0_gram32_run0 := by decide +kernel

private theorem box27031_0_gram32_run : box27031_0_gram30_right.bind (run row27031Orientation.signs 3 0x87a080a787a0) = box27031_0_gram32_run0 :=
  box27031_0_gram32_run0_eq

private def box27031_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram32_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram32_left : Option (Grid 12) := box27031_0_gram32_leftRows.map Grid.ofRows
private theorem box27031_0_gram32_left_eq : splitChild? row27031Orientation.signs box27031_0_gram32_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram32_left := by decide +kernel

private def box27031_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram32_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram32_right : Option (Grid 12) := box27031_0_gram32_rightRows.map Grid.ofRows
private theorem box27031_0_gram32_right_eq : splitChild? row27031Orientation.signs box27031_0_gram32_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram32_right := by decide +kernel

private def box27031_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_0_gram33_run0 : Option (Grid 12) := box27031_0_gram33_run0Rows.map Grid.ofRows
private theorem box27031_0_gram33_run0_eq : (box27031_0_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_0_gram33_run0 := by decide +kernel

private theorem box27031_0_gram33_run : box27031_0_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_0_gram33_run0 :=
  box27031_0_gram33_run0_eq

def box27031_0_gram33 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_0_gram33_checked : box27031_0_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram33_run (by decide +kernel)

private def box27031_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram32_right.bind (run row27031Orientation.signs 6 0x874184a074a0a47084707140))).map Grid.toRows)
private def box27031_0_gram34_run0 : Option (Grid 12) := box27031_0_gram34_run0Rows.map Grid.ofRows
private theorem box27031_0_gram34_run0_eq : (box27031_0_gram32_right.bind (run row27031Orientation.signs 6 0x874184a074a0a47084707140)) = box27031_0_gram34_run0 := by decide +kernel

private theorem box27031_0_gram34_run : box27031_0_gram32_right.bind (run row27031Orientation.signs 6 0x874184a074a0a47084707140) = box27031_0_gram34_run0 :=
  box27031_0_gram34_run0_eq

def box27031_0_gram34 : Tree 12 := .close 6 0x874184a074a0a47084707140
private theorem box27031_0_gram34_checked : box27031_0_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram34_run (by decide +kernel)

def box27031_0_gram32 : Tree 12 := .split 3 0x87a080a787a0 4 7 (-180338888924004) box27031_0_gram33 box27031_0_gram34
private theorem box27031_0_gram32_checked : box27031_0_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram32_run box27031_0_gram32_left_eq box27031_0_gram32_right_eq box27031_0_gram33_checked box27031_0_gram34_checked

def box27031_0_gram30 : Tree 12 := .split 1 0xa130 0 7 (37428308195352) box27031_0_gram31 box27031_0_gram32
private theorem box27031_0_gram30_checked : box27031_0_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram30_run box27031_0_gram30_left_eq box27031_0_gram30_right_eq box27031_0_gram31_checked box27031_0_gram32_checked

def box27031_0_gram24 : Tree 12 := .split 2 0xa4977194 0 10 (-132332135578760) box27031_0_gram25 box27031_0_gram30
private theorem box27031_0_gram24_checked : box27031_0_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram24_run box27031_0_gram24_left_eq box27031_0_gram24_right_eq box27031_0_gram25_checked box27031_0_gram30_checked

private def box27031_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram23_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_0_gram35_run0 : Option (Grid 12) := box27031_0_gram35_run0Rows.map Grid.ofRows
private theorem box27031_0_gram35_run0_eq : (box27031_0_gram23_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_0_gram35_run0 := by decide +kernel

private theorem box27031_0_gram35_run : box27031_0_gram23_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_0_gram35_run0 :=
  box27031_0_gram35_run0_eq

private def box27031_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram35_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram35_left : Option (Grid 12) := box27031_0_gram35_leftRows.map Grid.ofRows
private theorem box27031_0_gram35_left_eq : splitChild? row27031Orientation.signs box27031_0_gram35_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram35_left := by decide +kernel

private def box27031_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram35_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram35_right : Option (Grid 12) := box27031_0_gram35_rightRows.map Grid.ofRows
private theorem box27031_0_gram35_right_eq : splitChild? row27031Orientation.signs box27031_0_gram35_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram35_right := by decide +kernel

private def box27031_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram35_left.bind (run row27031Orientation.signs 13 0x432132402140213042a7423132a0a470a340a42042a7a270a410))).map Grid.toRows)
private def box27031_0_gram36_run0 : Option (Grid 12) := box27031_0_gram36_run0Rows.map Grid.ofRows
private theorem box27031_0_gram36_run0_eq : (box27031_0_gram35_left.bind (run row27031Orientation.signs 13 0x432132402140213042a7423132a0a470a340a42042a7a270a410)) = box27031_0_gram36_run0 := by decide +kernel

private theorem box27031_0_gram36_run : box27031_0_gram35_left.bind (run row27031Orientation.signs 13 0x432132402140213042a7423132a0a470a340a42042a7a270a410) = box27031_0_gram36_run0 :=
  box27031_0_gram36_run0_eq

def box27031_0_gram36 : Tree 12 := .close 13 0x432132402140213042a7423132a0a470a340a42042a7a270a410
private theorem box27031_0_gram36_checked : box27031_0_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram36_run (by decide +kernel)

private def box27031_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram35_right.bind (run row27031Orientation.signs 27 0x87a08740843070a880a7804387a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0))).map Grid.toRows)
private def box27031_0_gram37_run0 : Option (Grid 12) := box27031_0_gram37_run0Rows.map Grid.ofRows
private theorem box27031_0_gram37_run0_eq : (box27031_0_gram35_right.bind (run row27031Orientation.signs 27 0x87a08740843070a880a7804387a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0)) = box27031_0_gram37_run0 := by decide +kernel

private theorem box27031_0_gram37_run : box27031_0_gram35_right.bind (run row27031Orientation.signs 27 0x87a08740843070a880a7804387a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0) = box27031_0_gram37_run0 :=
  box27031_0_gram37_run0_eq

def box27031_0_gram37 : Tree 12 := .close 27 0x87a08740843070a880a7804387a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0
private theorem box27031_0_gram37_checked : box27031_0_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram37_run (by decide +kernel)

def box27031_0_gram35 : Tree 12 := .split 1 0x4270 0 10 (-132332135578760) box27031_0_gram36 box27031_0_gram37
private theorem box27031_0_gram35_checked : box27031_0_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram35_run box27031_0_gram35_left_eq box27031_0_gram35_right_eq box27031_0_gram36_checked box27031_0_gram37_checked

def box27031_0_gram23 : Tree 12 := .split 2 0x80a787a0 4 7 (-156520458802562) box27031_0_gram24 box27031_0_gram35
private theorem box27031_0_gram23_checked : box27031_0_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram23_run box27031_0_gram23_left_eq box27031_0_gram23_right_eq box27031_0_gram24_checked box27031_0_gram35_checked

private def box27031_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram22_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_0_gram38_run0 : Option (Grid 12) := box27031_0_gram38_run0Rows.map Grid.ofRows
private theorem box27031_0_gram38_run0_eq : (box27031_0_gram22_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_0_gram38_run0 := by decide +kernel

private theorem box27031_0_gram38_run : box27031_0_gram22_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_0_gram38_run0 :=
  box27031_0_gram38_run0_eq

private def box27031_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram38_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram38_left : Option (Grid 12) := box27031_0_gram38_leftRows.map Grid.ofRows
private theorem box27031_0_gram38_left_eq : splitChild? row27031Orientation.signs box27031_0_gram38_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram38_left := by decide +kernel

private def box27031_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram38_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram38_right : Option (Grid 12) := box27031_0_gram38_rightRows.map Grid.ofRows
private theorem box27031_0_gram38_right_eq : splitChild? row27031Orientation.signs box27031_0_gram38_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram38_right := by decide +kernel

private def box27031_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram38_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram39_run0 : Option (Grid 12) := box27031_0_gram39_run0Rows.map Grid.ofRows
private theorem box27031_0_gram39_run0_eq : (box27031_0_gram38_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram39_run0 := by decide +kernel

private theorem box27031_0_gram39_run : box27031_0_gram38_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram39_run0 :=
  box27031_0_gram39_run0_eq

private def box27031_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram39_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram39_left : Option (Grid 12) := box27031_0_gram39_leftRows.map Grid.ofRows
private theorem box27031_0_gram39_left_eq : splitChild? row27031Orientation.signs box27031_0_gram39_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram39_left := by decide +kernel

private def box27031_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram39_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram39_right : Option (Grid 12) := box27031_0_gram39_rightRows.map Grid.ofRows
private theorem box27031_0_gram39_right_eq : splitChild? row27031Orientation.signs box27031_0_gram39_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram39_right := by decide +kernel

private theorem box27031_0_gram40_run : box27031_0_gram39_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram39_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram39_left

private def box27031_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram39_left 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram40_left : Option (Grid 12) := box27031_0_gram40_leftRows.map Grid.ofRows
private theorem box27031_0_gram40_left_eq : splitChild? row27031Orientation.signs box27031_0_gram39_left 0 0 0 7 (85065168438236) false = box27031_0_gram40_left := by decide +kernel

private def box27031_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram39_left 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram40_right : Option (Grid 12) := box27031_0_gram40_rightRows.map Grid.ofRows
private theorem box27031_0_gram40_right_eq : splitChild? row27031Orientation.signs box27031_0_gram39_left 0 0 0 7 (85065168438236) true = box27031_0_gram40_right := by decide +kernel

private def box27031_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram40_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_0_gram41_run0 : Option (Grid 12) := box27031_0_gram41_run0Rows.map Grid.ofRows
private theorem box27031_0_gram41_run0_eq : (box27031_0_gram40_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_0_gram41_run0 := by decide +kernel

private theorem box27031_0_gram41_run : box27031_0_gram40_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_0_gram41_run0 :=
  box27031_0_gram41_run0_eq

private def box27031_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram41_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram41_left : Option (Grid 12) := box27031_0_gram41_leftRows.map Grid.ofRows
private theorem box27031_0_gram41_left_eq : splitChild? row27031Orientation.signs box27031_0_gram41_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram41_left := by decide +kernel

private def box27031_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram41_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram41_right : Option (Grid 12) := box27031_0_gram41_rightRows.map Grid.ofRows
private theorem box27031_0_gram41_right_eq : splitChild? row27031Orientation.signs box27031_0_gram41_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram41_right := by decide +kernel

private def box27031_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram41_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_0_gram42_run0 : Option (Grid 12) := box27031_0_gram42_run0Rows.map Grid.ofRows
private theorem box27031_0_gram42_run0_eq : (box27031_0_gram41_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_0_gram42_run0 := by decide +kernel

private theorem box27031_0_gram42_run : box27031_0_gram41_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_0_gram42_run0 :=
  box27031_0_gram42_run0_eq

def box27031_0_gram42 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_0_gram42_checked : box27031_0_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram42_run (by decide +kernel)

private def box27031_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram41_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram43_run0 : Option (Grid 12) := box27031_0_gram43_run0Rows.map Grid.ofRows
private theorem box27031_0_gram43_run0_eq : (box27031_0_gram41_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram43_run0 := by decide +kernel

private theorem box27031_0_gram43_run : box27031_0_gram41_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram43_run0 :=
  box27031_0_gram43_run0_eq

def box27031_0_gram43 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram43_checked : box27031_0_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram43_run (by decide +kernel)

def box27031_0_gram41 : Tree 12 := .split 1 0xa130 4 7 (-180338888924004) box27031_0_gram42 box27031_0_gram43
private theorem box27031_0_gram41_checked : box27031_0_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram41_run box27031_0_gram41_left_eq box27031_0_gram41_right_eq box27031_0_gram42_checked box27031_0_gram43_checked

private def box27031_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram40_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_0_gram44_run0 : Option (Grid 12) := box27031_0_gram44_run0Rows.map Grid.ofRows
private theorem box27031_0_gram44_run0_eq : (box27031_0_gram40_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_0_gram44_run0 := by decide +kernel

private theorem box27031_0_gram44_run : box27031_0_gram40_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_0_gram44_run0 :=
  box27031_0_gram44_run0_eq

private def box27031_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram44_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram44_left : Option (Grid 12) := box27031_0_gram44_leftRows.map Grid.ofRows
private theorem box27031_0_gram44_left_eq : splitChild? row27031Orientation.signs box27031_0_gram44_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram44_left := by decide +kernel

private def box27031_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram44_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram44_right : Option (Grid 12) := box27031_0_gram44_rightRows.map Grid.ofRows
private theorem box27031_0_gram44_right_eq : splitChild? row27031Orientation.signs box27031_0_gram44_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram44_right := by decide +kernel

private def box27031_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram44_left.bind (run row27031Orientation.signs 10 0x109491749074907292a1a9717140719491747140))).map Grid.toRows)
private def box27031_0_gram45_run0 : Option (Grid 12) := box27031_0_gram45_run0Rows.map Grid.ofRows
private theorem box27031_0_gram45_run0_eq : (box27031_0_gram44_left.bind (run row27031Orientation.signs 10 0x109491749074907292a1a9717140719491747140)) = box27031_0_gram45_run0 := by decide +kernel

private theorem box27031_0_gram45_run : box27031_0_gram44_left.bind (run row27031Orientation.signs 10 0x109491749074907292a1a9717140719491747140) = box27031_0_gram45_run0 :=
  box27031_0_gram45_run0_eq

def box27031_0_gram45 : Tree 12 := .close 10 0x109491749074907292a1a9717140719491747140
private theorem box27031_0_gram45_checked : box27031_0_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram45_run (by decide +kernel)

private def box27031_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram46_run0 : Option (Grid 12) := box27031_0_gram46_run0Rows.map Grid.ofRows
private theorem box27031_0_gram46_run0_eq : (box27031_0_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram46_run0 := by decide +kernel

private theorem box27031_0_gram46_run : box27031_0_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram46_run0 :=
  box27031_0_gram46_run0_eq

def box27031_0_gram46 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram46_checked : box27031_0_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram46_run (by decide +kernel)

def box27031_0_gram44 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-180338888924004) box27031_0_gram45 box27031_0_gram46
private theorem box27031_0_gram44_checked : box27031_0_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram44_run box27031_0_gram44_left_eq box27031_0_gram44_right_eq box27031_0_gram45_checked box27031_0_gram46_checked

def box27031_0_gram40 : Tree 12 := .split 0 0x0 0 7 (85065168438236) box27031_0_gram41 box27031_0_gram44
private theorem box27031_0_gram40_checked : box27031_0_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram40_run box27031_0_gram40_left_eq box27031_0_gram40_right_eq box27031_0_gram41_checked box27031_0_gram44_checked

private def box27031_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram39_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_0_gram47_run0 : Option (Grid 12) := box27031_0_gram47_run0Rows.map Grid.ofRows
private theorem box27031_0_gram47_run0_eq : (box27031_0_gram39_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_0_gram47_run0 := by decide +kernel

private theorem box27031_0_gram47_run : box27031_0_gram39_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_0_gram47_run0 :=
  box27031_0_gram47_run0_eq

private def box27031_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram47_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram47_left : Option (Grid 12) := box27031_0_gram47_leftRows.map Grid.ofRows
private theorem box27031_0_gram47_left_eq : splitChild? row27031Orientation.signs box27031_0_gram47_run0 0 0 0 7 (85065168438236) false = box27031_0_gram47_left := by decide +kernel

private def box27031_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram47_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram47_right : Option (Grid 12) := box27031_0_gram47_rightRows.map Grid.ofRows
private theorem box27031_0_gram47_right_eq : splitChild? row27031Orientation.signs box27031_0_gram47_run0 0 0 0 7 (85065168438236) true = box27031_0_gram47_right := by decide +kernel

private theorem box27031_0_gram48_run : box27031_0_gram47_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram47_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram47_left

private def box27031_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram47_left 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram48_left : Option (Grid 12) := box27031_0_gram48_leftRows.map Grid.ofRows
private theorem box27031_0_gram48_left_eq : splitChild? row27031Orientation.signs box27031_0_gram47_left 0 0 4 7 (-180338888924004) false = box27031_0_gram48_left := by decide +kernel

private def box27031_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram47_left 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram48_right : Option (Grid 12) := box27031_0_gram48_rightRows.map Grid.ofRows
private theorem box27031_0_gram48_right_eq : splitChild? row27031Orientation.signs box27031_0_gram47_left 0 0 4 7 (-180338888924004) true = box27031_0_gram48_right := by decide +kernel

private def box27031_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram48_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_0_gram49_run0 : Option (Grid 12) := box27031_0_gram49_run0Rows.map Grid.ofRows
private theorem box27031_0_gram49_run0_eq : (box27031_0_gram48_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_0_gram49_run0 := by decide +kernel

private theorem box27031_0_gram49_run : box27031_0_gram48_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_0_gram49_run0 :=
  box27031_0_gram49_run0_eq

def box27031_0_gram49 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_0_gram49_checked : box27031_0_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram49_run (by decide +kernel)

private def box27031_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram48_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram50_run0 : Option (Grid 12) := box27031_0_gram50_run0Rows.map Grid.ofRows
private theorem box27031_0_gram50_run0_eq : (box27031_0_gram48_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram50_run0 := by decide +kernel

private theorem box27031_0_gram50_run : box27031_0_gram48_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram50_run0 :=
  box27031_0_gram50_run0_eq

def box27031_0_gram50 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram50_checked : box27031_0_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram50_run (by decide +kernel)

def box27031_0_gram48 : Tree 12 := .split 0 0x0 4 7 (-180338888924004) box27031_0_gram49 box27031_0_gram50
private theorem box27031_0_gram48_checked : box27031_0_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram48_run box27031_0_gram48_left_eq box27031_0_gram48_right_eq box27031_0_gram49_checked box27031_0_gram50_checked

private def box27031_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram47_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_0_gram51_run0 : Option (Grid 12) := box27031_0_gram51_run0Rows.map Grid.ofRows
private theorem box27031_0_gram51_run0_eq : (box27031_0_gram47_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_0_gram51_run0 := by decide +kernel

private theorem box27031_0_gram51_run : box27031_0_gram47_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_0_gram51_run0 :=
  box27031_0_gram51_run0_eq

private def box27031_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram51_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram51_left : Option (Grid 12) := box27031_0_gram51_leftRows.map Grid.ofRows
private theorem box27031_0_gram51_left_eq : splitChild? row27031Orientation.signs box27031_0_gram51_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram51_left := by decide +kernel

private def box27031_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram51_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram51_right : Option (Grid 12) := box27031_0_gram51_rightRows.map Grid.ofRows
private theorem box27031_0_gram51_right_eq : splitChild? row27031Orientation.signs box27031_0_gram51_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram51_right := by decide +kernel

private def box27031_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram51_left.bind (run row27031Orientation.signs 10 0x109491749074907292a1a9717140719491747140))).map Grid.toRows)
private def box27031_0_gram52_run0 : Option (Grid 12) := box27031_0_gram52_run0Rows.map Grid.ofRows
private theorem box27031_0_gram52_run0_eq : (box27031_0_gram51_left.bind (run row27031Orientation.signs 10 0x109491749074907292a1a9717140719491747140)) = box27031_0_gram52_run0 := by decide +kernel

private theorem box27031_0_gram52_run : box27031_0_gram51_left.bind (run row27031Orientation.signs 10 0x109491749074907292a1a9717140719491747140) = box27031_0_gram52_run0 :=
  box27031_0_gram52_run0_eq

def box27031_0_gram52 : Tree 12 := .close 10 0x109491749074907292a1a9717140719491747140
private theorem box27031_0_gram52_checked : box27031_0_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram52_run (by decide +kernel)

private def box27031_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram51_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram53_run0 : Option (Grid 12) := box27031_0_gram53_run0Rows.map Grid.ofRows
private theorem box27031_0_gram53_run0_eq : (box27031_0_gram51_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram53_run0 := by decide +kernel

private theorem box27031_0_gram53_run : box27031_0_gram51_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram53_run0 :=
  box27031_0_gram53_run0_eq

def box27031_0_gram53 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram53_checked : box27031_0_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram53_run (by decide +kernel)

def box27031_0_gram51 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-180338888924004) box27031_0_gram52 box27031_0_gram53
private theorem box27031_0_gram51_checked : box27031_0_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram51_run box27031_0_gram51_left_eq box27031_0_gram51_right_eq box27031_0_gram52_checked box27031_0_gram53_checked

def box27031_0_gram47 : Tree 12 := .split 2 0xa340a130 0 7 (85065168438236) box27031_0_gram48 box27031_0_gram51
private theorem box27031_0_gram47_checked : box27031_0_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram39_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram47_run box27031_0_gram47_left_eq box27031_0_gram47_right_eq box27031_0_gram48_checked box27031_0_gram51_checked

def box27031_0_gram39 : Tree 12 := .split 2 0xa4977194 0 10 (-132332135578760) box27031_0_gram40 box27031_0_gram47
private theorem box27031_0_gram39_checked : box27031_0_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram39_run box27031_0_gram39_left_eq box27031_0_gram39_right_eq box27031_0_gram40_checked box27031_0_gram47_checked

private theorem box27031_0_gram54_run : box27031_0_gram38_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram38_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram38_right

private def box27031_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram38_right 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram54_left : Option (Grid 12) := box27031_0_gram54_leftRows.map Grid.ofRows
private theorem box27031_0_gram54_left_eq : splitChild? row27031Orientation.signs box27031_0_gram38_right 0 0 0 10 (-132332135578760) false = box27031_0_gram54_left := by decide +kernel

private def box27031_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram38_right 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram54_right : Option (Grid 12) := box27031_0_gram54_rightRows.map Grid.ofRows
private theorem box27031_0_gram54_right_eq : splitChild? row27031Orientation.signs box27031_0_gram38_right 0 0 0 10 (-132332135578760) true = box27031_0_gram54_right := by decide +kernel

private def box27031_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram54_left.bind (run row27031Orientation.signs 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310))).map Grid.toRows)
private def box27031_0_gram55_run0 : Option (Grid 12) := box27031_0_gram55_run0Rows.map Grid.ofRows
private theorem box27031_0_gram55_run0_eq : (box27031_0_gram54_left.bind (run row27031Orientation.signs 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310)) = box27031_0_gram55_run0 := by decide +kernel

private theorem box27031_0_gram55_run : box27031_0_gram54_left.bind (run row27031Orientation.signs 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310) = box27031_0_gram55_run0 :=
  box27031_0_gram55_run0_eq

def box27031_0_gram55 : Tree 12 := .close 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310
private theorem box27031_0_gram55_checked : box27031_0_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram55_run (by decide +kernel)

private def box27031_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram54_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_0_gram56_run0 : Option (Grid 12) := box27031_0_gram56_run0Rows.map Grid.ofRows
private theorem box27031_0_gram56_run0_eq : (box27031_0_gram54_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_0_gram56_run0 := by decide +kernel

private theorem box27031_0_gram56_run : box27031_0_gram54_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_0_gram56_run0 :=
  box27031_0_gram56_run0_eq

private def box27031_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram56_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram56_left : Option (Grid 12) := box27031_0_gram56_leftRows.map Grid.ofRows
private theorem box27031_0_gram56_left_eq : splitChild? row27031Orientation.signs box27031_0_gram56_run0 0 0 0 7 (85065168438236) false = box27031_0_gram56_left := by decide +kernel

private def box27031_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram56_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram56_right : Option (Grid 12) := box27031_0_gram56_rightRows.map Grid.ofRows
private theorem box27031_0_gram56_right_eq : splitChild? row27031Orientation.signs box27031_0_gram56_run0 0 0 0 7 (85065168438236) true = box27031_0_gram56_right := by decide +kernel

private def box27031_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram56_left.bind (run row27031Orientation.signs 27 0x804384a0a470843080a78073a471734187a0714071307341804184707130734180418470713080a7734187a0713080a787a073a07140))).map Grid.toRows)
private def box27031_0_gram57_run0 : Option (Grid 12) := box27031_0_gram57_run0Rows.map Grid.ofRows
private theorem box27031_0_gram57_run0_eq : (box27031_0_gram56_left.bind (run row27031Orientation.signs 27 0x804384a0a470843080a78073a471734187a0714071307341804184707130734180418470713080a7734187a0713080a787a073a07140)) = box27031_0_gram57_run0 := by decide +kernel

private theorem box27031_0_gram57_run : box27031_0_gram56_left.bind (run row27031Orientation.signs 27 0x804384a0a470843080a78073a471734187a0714071307341804184707130734180418470713080a7734187a0713080a787a073a07140) = box27031_0_gram57_run0 :=
  box27031_0_gram57_run0_eq

def box27031_0_gram57 : Tree 12 := .close 27 0x804384a0a470843080a78073a471734187a0714071307341804184707130734180418470713080a7734187a0713080a787a073a07140
private theorem box27031_0_gram57_checked : box27031_0_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram57_run (by decide +kernel)

private def box27031_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram56_right.bind (run row27031Orientation.signs 11 0x10949174907474a0a47090a7a974a471714071307320))).map Grid.toRows)
private def box27031_0_gram58_run0 : Option (Grid 12) := box27031_0_gram58_run0Rows.map Grid.ofRows
private theorem box27031_0_gram58_run0_eq : (box27031_0_gram56_right.bind (run row27031Orientation.signs 11 0x10949174907474a0a47090a7a974a471714071307320)) = box27031_0_gram58_run0 := by decide +kernel

private theorem box27031_0_gram58_run : box27031_0_gram56_right.bind (run row27031Orientation.signs 11 0x10949174907474a0a47090a7a974a471714071307320) = box27031_0_gram58_run0 :=
  box27031_0_gram58_run0_eq

def box27031_0_gram58 : Tree 12 := .close 11 0x10949174907474a0a47090a7a974a471714071307320
private theorem box27031_0_gram58_checked : box27031_0_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram58_run (by decide +kernel)

def box27031_0_gram56 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (85065168438236) box27031_0_gram57 box27031_0_gram58
private theorem box27031_0_gram56_checked : box27031_0_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram56_run box27031_0_gram56_left_eq box27031_0_gram56_right_eq box27031_0_gram57_checked box27031_0_gram58_checked

def box27031_0_gram54 : Tree 12 := .split 0 0x0 0 10 (-132332135578760) box27031_0_gram55 box27031_0_gram56
private theorem box27031_0_gram54_checked : box27031_0_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram54_run box27031_0_gram54_left_eq box27031_0_gram54_right_eq box27031_0_gram55_checked box27031_0_gram56_checked

def box27031_0_gram38 : Tree 12 := .split 1 0x7320 4 7 (-156520458802562) box27031_0_gram39 box27031_0_gram54
private theorem box27031_0_gram38_checked : box27031_0_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram38_run box27031_0_gram38_left_eq box27031_0_gram38_right_eq box27031_0_gram39_checked box27031_0_gram54_checked

def box27031_0_gram22 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27031_0_gram23 box27031_0_gram38
private theorem box27031_0_gram22_checked : box27031_0_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram22_run box27031_0_gram22_left_eq box27031_0_gram22_right_eq box27031_0_gram23_checked box27031_0_gram38_checked

def box27031_0_gram4 : Tree 12 := .split 1 0x7194 0 10 (-156273863400989) box27031_0_gram5 box27031_0_gram22
private theorem box27031_0_gram4_checked : box27031_0_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram4_run box27031_0_gram4_left_eq box27031_0_gram4_right_eq box27031_0_gram5_checked box27031_0_gram22_checked

private def box27031_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram3_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_0_gram59_run0 : Option (Grid 12) := box27031_0_gram59_run0Rows.map Grid.ofRows
private theorem box27031_0_gram59_run0_eq : (box27031_0_gram3_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_0_gram59_run0 := by decide +kernel

private theorem box27031_0_gram59_run : box27031_0_gram3_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_0_gram59_run0 :=
  box27031_0_gram59_run0_eq

private def box27031_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram59_run0 0 0 0 10 (-156273863400989) false).map Grid.toRows)
private def box27031_0_gram59_left : Option (Grid 12) := box27031_0_gram59_leftRows.map Grid.ofRows
private theorem box27031_0_gram59_left_eq : splitChild? row27031Orientation.signs box27031_0_gram59_run0 0 0 0 10 (-156273863400989) false = box27031_0_gram59_left := by decide +kernel

private def box27031_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram59_run0 0 0 0 10 (-156273863400989) true).map Grid.toRows)
private def box27031_0_gram59_right : Option (Grid 12) := box27031_0_gram59_rightRows.map Grid.ofRows
private theorem box27031_0_gram59_right_eq : splitChild? row27031Orientation.signs box27031_0_gram59_run0 0 0 0 10 (-156273863400989) true = box27031_0_gram59_right := by decide +kernel

private def box27031_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram59_left.bind (run row27031Orientation.signs 14 0x73414231712042512130325052a77540541050a1a270a130a320a410))).map Grid.toRows)
private def box27031_0_gram60_run0 : Option (Grid 12) := box27031_0_gram60_run0Rows.map Grid.ofRows
private theorem box27031_0_gram60_run0_eq : (box27031_0_gram59_left.bind (run row27031Orientation.signs 14 0x73414231712042512130325052a77540541050a1a270a130a320a410)) = box27031_0_gram60_run0 := by decide +kernel

private theorem box27031_0_gram60_run : box27031_0_gram59_left.bind (run row27031Orientation.signs 14 0x73414231712042512130325052a77540541050a1a270a130a320a410) = box27031_0_gram60_run0 :=
  box27031_0_gram60_run0_eq

private def box27031_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram60_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram60_left : Option (Grid 12) := box27031_0_gram60_leftRows.map Grid.ofRows
private theorem box27031_0_gram60_left_eq : splitChild? row27031Orientation.signs box27031_0_gram60_run0 0 0 0 7 (61246738316794) false = box27031_0_gram60_left := by decide +kernel

private def box27031_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram60_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram60_right : Option (Grid 12) := box27031_0_gram60_rightRows.map Grid.ofRows
private theorem box27031_0_gram60_right_eq : splitChild? row27031Orientation.signs box27031_0_gram60_run0 0 0 0 7 (61246738316794) true = box27031_0_gram60_right := by decide +kernel

private def box27031_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram60_left.bind (run row27031Orientation.signs 6 0xa17474a1a471714071307320))).map Grid.toRows)
private def box27031_0_gram61_run0 : Option (Grid 12) := box27031_0_gram61_run0Rows.map Grid.ofRows
private theorem box27031_0_gram61_run0_eq : (box27031_0_gram60_left.bind (run row27031Orientation.signs 6 0xa17474a1a471714071307320)) = box27031_0_gram61_run0 := by decide +kernel

private theorem box27031_0_gram61_run : box27031_0_gram60_left.bind (run row27031Orientation.signs 6 0xa17474a1a471714071307320) = box27031_0_gram61_run0 :=
  box27031_0_gram61_run0_eq

def box27031_0_gram61 : Tree 12 := .close 6 0xa17474a1a471714071307320
private theorem box27031_0_gram61_checked : box27031_0_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram61_run (by decide +kernel)

private def box27031_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram60_right.bind (run row27031Orientation.signs 12 0xa27474a1a4717140713042a7a471734173a0a27042707140))).map Grid.toRows)
private def box27031_0_gram62_run0 : Option (Grid 12) := box27031_0_gram62_run0Rows.map Grid.ofRows
private theorem box27031_0_gram62_run0_eq : (box27031_0_gram60_right.bind (run row27031Orientation.signs 12 0xa27474a1a4717140713042a7a471734173a0a27042707140)) = box27031_0_gram62_run0 := by decide +kernel

private theorem box27031_0_gram62_run : box27031_0_gram60_right.bind (run row27031Orientation.signs 12 0xa27474a1a4717140713042a7a471734173a0a27042707140) = box27031_0_gram62_run0 :=
  box27031_0_gram62_run0_eq

def box27031_0_gram62 : Tree 12 := .close 12 0xa27474a1a4717140713042a7a471734173a0a27042707140
private theorem box27031_0_gram62_checked : box27031_0_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram62_run (by decide +kernel)

def box27031_0_gram60 : Tree 12 := .split 14 0x73414231712042512130325052a77540541050a1a270a130a320a410 0 7 (61246738316794) box27031_0_gram61 box27031_0_gram62
private theorem box27031_0_gram60_checked : box27031_0_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram60_run box27031_0_gram60_left_eq box27031_0_gram60_right_eq box27031_0_gram61_checked box27031_0_gram62_checked

private def box27031_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram59_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_0_gram63_run0 : Option (Grid 12) := box27031_0_gram63_run0Rows.map Grid.ofRows
private theorem box27031_0_gram63_run0_eq : (box27031_0_gram59_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_0_gram63_run0 := by decide +kernel

private theorem box27031_0_gram63_run : box27031_0_gram59_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_0_gram63_run0 :=
  box27031_0_gram63_run0_eq

private def box27031_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram63_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram63_left : Option (Grid 12) := box27031_0_gram63_leftRows.map Grid.ofRows
private theorem box27031_0_gram63_left_eq : splitChild? row27031Orientation.signs box27031_0_gram63_run0 0 0 0 7 (61246738316794) false = box27031_0_gram63_left := by decide +kernel

private def box27031_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram63_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram63_right : Option (Grid 12) := box27031_0_gram63_rightRows.map Grid.ofRows
private theorem box27031_0_gram63_right_eq : splitChild? row27031Orientation.signs box27031_0_gram63_run0 0 0 0 7 (61246738316794) true = box27031_0_gram63_right := by decide +kernel

private def box27031_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram63_left.bind (run row27031Orientation.signs 19 0x3241423142a032703250734052a742a750a7a471734175407140713050a7734173a0a2707120))).map Grid.toRows)
private def box27031_0_gram64_run0 : Option (Grid 12) := box27031_0_gram64_run0Rows.map Grid.ofRows
private theorem box27031_0_gram64_run0_eq : (box27031_0_gram63_left.bind (run row27031Orientation.signs 19 0x3241423142a032703250734052a742a750a7a471734175407140713050a7734173a0a2707120)) = box27031_0_gram64_run0 := by decide +kernel

private theorem box27031_0_gram64_run : box27031_0_gram63_left.bind (run row27031Orientation.signs 19 0x3241423142a032703250734052a742a750a7a471734175407140713050a7734173a0a2707120) = box27031_0_gram64_run0 :=
  box27031_0_gram64_run0_eq

def box27031_0_gram64 : Tree 12 := .close 19 0x3241423142a032703250734052a742a750a7a471734175407140713050a7734173a0a2707120
private theorem box27031_0_gram64_checked : box27031_0_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram64_run (by decide +kernel)

private def box27031_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram63_right.bind (run row27031Orientation.signs 10 0x714373417340713073a0a3407341a47071407120))).map Grid.toRows)
private def box27031_0_gram65_run0 : Option (Grid 12) := box27031_0_gram65_run0Rows.map Grid.ofRows
private theorem box27031_0_gram65_run0_eq : (box27031_0_gram63_right.bind (run row27031Orientation.signs 10 0x714373417340713073a0a3407341a47071407120)) = box27031_0_gram65_run0 := by decide +kernel

private theorem box27031_0_gram65_run : box27031_0_gram63_right.bind (run row27031Orientation.signs 10 0x714373417340713073a0a3407341a47071407120) = box27031_0_gram65_run0 :=
  box27031_0_gram65_run0_eq

def box27031_0_gram65 : Tree 12 := .close 10 0x714373417340713073a0a3407341a47071407120
private theorem box27031_0_gram65_checked : box27031_0_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram65_run (by decide +kernel)

def box27031_0_gram63 : Tree 12 := .split 2 0xa130a410 0 7 (61246738316794) box27031_0_gram64 box27031_0_gram65
private theorem box27031_0_gram63_checked : box27031_0_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram63_run box27031_0_gram63_left_eq box27031_0_gram63_right_eq box27031_0_gram64_checked box27031_0_gram65_checked

def box27031_0_gram59 : Tree 12 := .split 1 0x7140 0 10 (-156273863400989) box27031_0_gram60 box27031_0_gram63
private theorem box27031_0_gram59_checked : box27031_0_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram59_run box27031_0_gram59_left_eq box27031_0_gram59_right_eq box27031_0_gram60_checked box27031_0_gram63_checked

def box27031_0_gram3 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box27031_0_gram4 box27031_0_gram59
theorem box27031_0_gram3_checked : box27031_0_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram3_run box27031_0_gram3_left_eq box27031_0_gram3_right_eq box27031_0_gram4_checked box27031_0_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
