module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_1_gram3_run0 : Option (Grid 12) := box27031_1_gram3_run0Rows.map Grid.ofRows
private theorem box27031_1_gram3_run0_eq : (box27031_1_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_1_gram3_run0 := by decide +kernel

private theorem box27031_1_gram3_run : box27031_1_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_1_gram3_run0 :=
  box27031_1_gram3_run0_eq

private def box27031_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram3_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27031_1_gram3_left : Option (Grid 12) := box27031_1_gram3_leftRows.map Grid.ofRows
private theorem box27031_1_gram3_left_eq : splitChild? row27031Orientation.signs box27031_1_gram3_run0 0 0 4 7 (-109603744591010) false = box27031_1_gram3_left := by decide +kernel

private def box27031_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram3_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27031_1_gram3_right : Option (Grid 12) := box27031_1_gram3_rightRows.map Grid.ofRows
private theorem box27031_1_gram3_right_eq : splitChild? row27031Orientation.signs box27031_1_gram3_run0 0 0 4 7 (-109603744591010) true = box27031_1_gram3_right := by decide +kernel

private theorem box27031_1_gram4_run : box27031_1_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram3_left

private def box27031_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram3_left 0 0 0 10 (-156737484685074) false).map Grid.toRows)
private def box27031_1_gram4_left : Option (Grid 12) := box27031_1_gram4_leftRows.map Grid.ofRows
private theorem box27031_1_gram4_left_eq : splitChild? row27031Orientation.signs box27031_1_gram3_left 0 0 0 10 (-156737484685074) false = box27031_1_gram4_left := by decide +kernel

private def box27031_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram3_left 0 0 0 10 (-156737484685074) true).map Grid.toRows)
private def box27031_1_gram4_right : Option (Grid 12) := box27031_1_gram4_rightRows.map Grid.ofRows
private theorem box27031_1_gram4_right_eq : splitChild? row27031Orientation.signs box27031_1_gram3_left 0 0 0 10 (-156737484685074) true = box27031_1_gram4_right := by decide +kernel

private def box27031_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram4_left.bind (run row27031Orientation.signs 4 0x50a1a130a320a410))).map Grid.toRows)
private def box27031_1_gram5_run0 : Option (Grid 12) := box27031_1_gram5_run0Rows.map Grid.ofRows
private theorem box27031_1_gram5_run0_eq : (box27031_1_gram4_left.bind (run row27031Orientation.signs 4 0x50a1a130a320a410)) = box27031_1_gram5_run0 := by decide +kernel

private theorem box27031_1_gram5_run : box27031_1_gram4_left.bind (run row27031Orientation.signs 4 0x50a1a130a320a410) = box27031_1_gram5_run0 :=
  box27031_1_gram5_run0_eq

private def box27031_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram5_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram5_left : Option (Grid 12) := box27031_1_gram5_leftRows.map Grid.ofRows
private theorem box27031_1_gram5_left_eq : splitChild? row27031Orientation.signs box27031_1_gram5_run0 0 0 0 7 (62142239410324) false = box27031_1_gram5_left := by decide +kernel

private def box27031_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram5_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram5_right : Option (Grid 12) := box27031_1_gram5_rightRows.map Grid.ofRows
private theorem box27031_1_gram5_right_eq : splitChild? row27031Orientation.signs box27031_1_gram5_run0 0 0 0 7 (62142239410324) true = box27031_1_gram5_right := by decide +kernel

private def box27031_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram5_left.bind (run row27031Orientation.signs 7 0x21304231325052a775a0a2704270))).map Grid.toRows)
private def box27031_1_gram6_run0 : Option (Grid 12) := box27031_1_gram6_run0Rows.map Grid.ofRows
private theorem box27031_1_gram6_run0_eq : (box27031_1_gram5_left.bind (run row27031Orientation.signs 7 0x21304231325052a775a0a2704270)) = box27031_1_gram6_run0 := by decide +kernel

private theorem box27031_1_gram6_run : box27031_1_gram5_left.bind (run row27031Orientation.signs 7 0x21304231325052a775a0a2704270) = box27031_1_gram6_run0 :=
  box27031_1_gram6_run0_eq

private def box27031_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram6_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram6_left : Option (Grid 12) := box27031_1_gram6_leftRows.map Grid.ofRows
private theorem box27031_1_gram6_left_eq : splitChild? row27031Orientation.signs box27031_1_gram6_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram6_left := by decide +kernel

private def box27031_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram6_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram6_right : Option (Grid 12) := box27031_1_gram6_rightRows.map Grid.ofRows
private theorem box27031_1_gram6_right_eq : splitChild? row27031Orientation.signs box27031_1_gram6_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram6_right := by decide +kernel

private def box27031_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram6_left.bind (run row27031Orientation.signs 4 0x42312130325050a7))).map Grid.toRows)
private def box27031_1_gram7_run0 : Option (Grid 12) := box27031_1_gram7_run0Rows.map Grid.ofRows
private theorem box27031_1_gram7_run0_eq : (box27031_1_gram6_left.bind (run row27031Orientation.signs 4 0x42312130325050a7)) = box27031_1_gram7_run0 := by decide +kernel

private theorem box27031_1_gram7_run : box27031_1_gram6_left.bind (run row27031Orientation.signs 4 0x42312130325050a7) = box27031_1_gram7_run0 :=
  box27031_1_gram7_run0_eq

private def box27031_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram7_run0 0 0 0 10 (-180632119818727) false).map Grid.toRows)
private def box27031_1_gram7_left : Option (Grid 12) := box27031_1_gram7_leftRows.map Grid.ofRows
private theorem box27031_1_gram7_left_eq : splitChild? row27031Orientation.signs box27031_1_gram7_run0 0 0 0 10 (-180632119818727) false = box27031_1_gram7_left := by decide +kernel

private def box27031_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram7_run0 0 0 0 10 (-180632119818727) true).map Grid.toRows)
private def box27031_1_gram7_right : Option (Grid 12) := box27031_1_gram7_rightRows.map Grid.ofRows
private theorem box27031_1_gram7_right_eq : splitChild? row27031Orientation.signs box27031_1_gram7_run0 0 0 0 10 (-180632119818727) true = box27031_1_gram7_right := by decide +kernel

private def box27031_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram7_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_1_gram8_run0 : Option (Grid 12) := box27031_1_gram8_run0Rows.map Grid.ofRows
private theorem box27031_1_gram8_run0_eq : (box27031_1_gram7_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_1_gram8_run0 := by decide +kernel

private theorem box27031_1_gram8_run : box27031_1_gram7_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_1_gram8_run0 :=
  box27031_1_gram8_run0_eq

def box27031_1_gram8 : Tree 12 := .close 1 0xa150
private theorem box27031_1_gram8_checked : box27031_1_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram8_run (by decide +kernel)

private def box27031_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram7_right.bind (run row27031Orientation.signs 16 0xa043a472423132402140a420421042a721433240a42042a7a42042a7a270a410))).map Grid.toRows)
private def box27031_1_gram9_run0 : Option (Grid 12) := box27031_1_gram9_run0Rows.map Grid.ofRows
private theorem box27031_1_gram9_run0_eq : (box27031_1_gram7_right.bind (run row27031Orientation.signs 16 0xa043a472423132402140a420421042a721433240a42042a7a42042a7a270a410)) = box27031_1_gram9_run0 := by decide +kernel

private theorem box27031_1_gram9_run : box27031_1_gram7_right.bind (run row27031Orientation.signs 16 0xa043a472423132402140a420421042a721433240a42042a7a42042a7a270a410) = box27031_1_gram9_run0 :=
  box27031_1_gram9_run0_eq

def box27031_1_gram9 : Tree 12 := .close 16 0xa043a472423132402140a420421042a721433240a42042a7a42042a7a270a410
private theorem box27031_1_gram9_checked : box27031_1_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram9_run (by decide +kernel)

def box27031_1_gram7 : Tree 12 := .split 4 0x42312130325050a7 0 10 (-180632119818727) box27031_1_gram8 box27031_1_gram9
private theorem box27031_1_gram7_checked : box27031_1_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram7_run box27031_1_gram7_left_eq box27031_1_gram7_right_eq box27031_1_gram8_checked box27031_1_gram9_checked

private def box27031_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7))).map Grid.toRows)
private def box27031_1_gram10_run0 : Option (Grid 12) := box27031_1_gram10_run0Rows.map Grid.ofRows
private theorem box27031_1_gram10_run0_eq : (box27031_1_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7)) = box27031_1_gram10_run0 := by decide +kernel

private theorem box27031_1_gram10_run : box27031_1_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7) = box27031_1_gram10_run0 :=
  box27031_1_gram10_run0_eq

def box27031_1_gram10 : Tree 12 := .close 3 0x4321214042a7
private theorem box27031_1_gram10_checked : box27031_1_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram10_run (by decide +kernel)

def box27031_1_gram6 : Tree 12 := .split 7 0x21304231325052a775a0a2704270 4 7 (-157065249771695) box27031_1_gram7 box27031_1_gram10
private theorem box27031_1_gram6_checked : box27031_1_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram6_run box27031_1_gram6_left_eq box27031_1_gram6_right_eq box27031_1_gram7_checked box27031_1_gram10_checked

private theorem box27031_1_gram11_run : box27031_1_gram5_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram5_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram5_right

private def box27031_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram5_right 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram11_left : Option (Grid 12) := box27031_1_gram11_leftRows.map Grid.ofRows
private theorem box27031_1_gram11_left_eq : splitChild? row27031Orientation.signs box27031_1_gram5_right 0 0 4 7 (-157065249771695) false = box27031_1_gram11_left := by decide +kernel

private def box27031_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram5_right 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram11_right : Option (Grid 12) := box27031_1_gram11_rightRows.map Grid.ofRows
private theorem box27031_1_gram11_right_eq : splitChild? row27031Orientation.signs box27031_1_gram5_right 0 0 4 7 (-157065249771695) true = box27031_1_gram11_right := by decide +kernel

private def box27031_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram11_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_1_gram12_run0 : Option (Grid 12) := box27031_1_gram12_run0Rows.map Grid.ofRows
private theorem box27031_1_gram12_run0_eq : (box27031_1_gram11_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_1_gram12_run0 := by decide +kernel

private theorem box27031_1_gram12_run : box27031_1_gram11_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_1_gram12_run0 :=
  box27031_1_gram12_run0_eq

private def box27031_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram12_run0 0 0 0 10 (-180632119818727) false).map Grid.toRows)
private def box27031_1_gram12_left : Option (Grid 12) := box27031_1_gram12_leftRows.map Grid.ofRows
private theorem box27031_1_gram12_left_eq : splitChild? row27031Orientation.signs box27031_1_gram12_run0 0 0 0 10 (-180632119818727) false = box27031_1_gram12_left := by decide +kernel

private def box27031_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram12_run0 0 0 0 10 (-180632119818727) true).map Grid.toRows)
private def box27031_1_gram12_right : Option (Grid 12) := box27031_1_gram12_rightRows.map Grid.ofRows
private theorem box27031_1_gram12_right_eq : splitChild? row27031Orientation.signs box27031_1_gram12_run0 0 0 0 10 (-180632119818727) true = box27031_1_gram12_right := by decide +kernel

private def box27031_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram12_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_1_gram13_run0 : Option (Grid 12) := box27031_1_gram13_run0Rows.map Grid.ofRows
private theorem box27031_1_gram13_run0_eq : (box27031_1_gram12_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_1_gram13_run0 := by decide +kernel

private theorem box27031_1_gram13_run : box27031_1_gram12_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_1_gram13_run0 :=
  box27031_1_gram13_run0_eq

def box27031_1_gram13 : Tree 12 := .close 1 0xa150
private theorem box27031_1_gram13_checked : box27031_1_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram13_run (by decide +kernel)

private def box27031_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram12_right.bind (run row27031Orientation.signs 6 0x213042a732a0a270a410a310))).map Grid.toRows)
private def box27031_1_gram14_run0 : Option (Grid 12) := box27031_1_gram14_run0Rows.map Grid.ofRows
private theorem box27031_1_gram14_run0_eq : (box27031_1_gram12_right.bind (run row27031Orientation.signs 6 0x213042a732a0a270a410a310)) = box27031_1_gram14_run0 := by decide +kernel

private theorem box27031_1_gram14_run : box27031_1_gram12_right.bind (run row27031Orientation.signs 6 0x213042a732a0a270a410a310) = box27031_1_gram14_run0 :=
  box27031_1_gram14_run0_eq

private def box27031_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram14_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram14_left : Option (Grid 12) := box27031_1_gram14_leftRows.map Grid.ofRows
private theorem box27031_1_gram14_left_eq : splitChild? row27031Orientation.signs box27031_1_gram14_run0 0 0 0 7 (85872992000666) false = box27031_1_gram14_left := by decide +kernel

private def box27031_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram14_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram14_right : Option (Grid 12) := box27031_1_gram14_rightRows.map Grid.ofRows
private theorem box27031_1_gram14_right_eq : splitChild? row27031Orientation.signs box27031_1_gram14_run0 0 0 0 7 (85872992000666) true = box27031_1_gram14_right := by decide +kernel

private def box27031_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram14_left.bind (run row27031Orientation.signs 19 0x432142702140213042a7a4703240a42042a7423132502130a42052a742a7423175a032a0a270))).map Grid.toRows)
private def box27031_1_gram15_run0 : Option (Grid 12) := box27031_1_gram15_run0Rows.map Grid.ofRows
private theorem box27031_1_gram15_run0_eq : (box27031_1_gram14_left.bind (run row27031Orientation.signs 19 0x432142702140213042a7a4703240a42042a7423132502130a42052a742a7423175a032a0a270)) = box27031_1_gram15_run0 := by decide +kernel

private theorem box27031_1_gram15_run : box27031_1_gram14_left.bind (run row27031Orientation.signs 19 0x432142702140213042a7a4703240a42042a7423132502130a42052a742a7423175a032a0a270) = box27031_1_gram15_run0 :=
  box27031_1_gram15_run0_eq

def box27031_1_gram15 : Tree 12 := .close 19 0x432142702140213042a7a4703240a42042a7423132502130a42052a742a7423175a032a0a270
private theorem box27031_1_gram15_checked : box27031_1_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram15_run (by decide +kernel)

private def box27031_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram14_right.bind (run row27031Orientation.signs 11 0x4231a430a1302130a320917432a0a370a27071407320))).map Grid.toRows)
private def box27031_1_gram16_run0 : Option (Grid 12) := box27031_1_gram16_run0Rows.map Grid.ofRows
private theorem box27031_1_gram16_run0_eq : (box27031_1_gram14_right.bind (run row27031Orientation.signs 11 0x4231a430a1302130a320917432a0a370a27071407320)) = box27031_1_gram16_run0 := by decide +kernel

private theorem box27031_1_gram16_run : box27031_1_gram14_right.bind (run row27031Orientation.signs 11 0x4231a430a1302130a320917432a0a370a27071407320) = box27031_1_gram16_run0 :=
  box27031_1_gram16_run0_eq

private def box27031_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram16_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram16_left : Option (Grid 12) := box27031_1_gram16_leftRows.map Grid.ofRows
private theorem box27031_1_gram16_left_eq : splitChild? row27031Orientation.signs box27031_1_gram16_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram16_left := by decide +kernel

private def box27031_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram16_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram16_right : Option (Grid 12) := box27031_1_gram16_rightRows.map Grid.ofRows
private theorem box27031_1_gram16_right_eq : splitChild? row27031Orientation.signs box27031_1_gram16_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram16_right := by decide +kernel

private def box27031_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram16_left.bind (run row27031Orientation.signs 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140))).map Grid.toRows)
private def box27031_1_gram17_run0 : Option (Grid 12) := box27031_1_gram17_run0Rows.map Grid.ofRows
private theorem box27031_1_gram17_run0_eq : (box27031_1_gram16_left.bind (run row27031Orientation.signs 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140)) = box27031_1_gram17_run0 := by decide +kernel

private theorem box27031_1_gram17_run : box27031_1_gram16_left.bind (run row27031Orientation.signs 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140) = box27031_1_gram17_run0 :=
  box27031_1_gram17_run0_eq

def box27031_1_gram17 : Tree 12 := .close 25 0x905390439372907292a1a9719571a941954193417341504154a073a0a470a3403240714042a791a7a49771949174a9717140
private theorem box27031_1_gram17_checked : box27031_1_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram17_run (by decide +kernel)

private def box27031_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram18_run0 : Option (Grid 12) := box27031_1_gram18_run0Rows.map Grid.ofRows
private theorem box27031_1_gram18_run0_eq : (box27031_1_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram18_run0 := by decide +kernel

private theorem box27031_1_gram18_run : box27031_1_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram18_run0 :=
  box27031_1_gram18_run0_eq

def box27031_1_gram18 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram18_checked : box27031_1_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram18_run (by decide +kernel)

def box27031_1_gram16 : Tree 12 := .split 11 0x4231a430a1302130a320917432a0a370a27071407320 4 7 (-180796002362037) box27031_1_gram17 box27031_1_gram18
private theorem box27031_1_gram16_checked : box27031_1_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram16_run box27031_1_gram16_left_eq box27031_1_gram16_right_eq box27031_1_gram17_checked box27031_1_gram18_checked

def box27031_1_gram14 : Tree 12 := .split 6 0x213042a732a0a270a410a310 0 7 (85872992000666) box27031_1_gram15 box27031_1_gram16
private theorem box27031_1_gram14_checked : box27031_1_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram14_run box27031_1_gram14_left_eq box27031_1_gram14_right_eq box27031_1_gram15_checked box27031_1_gram16_checked

def box27031_1_gram12 : Tree 12 := .split 1 0x7194 0 10 (-180632119818727) box27031_1_gram13 box27031_1_gram14
private theorem box27031_1_gram12_checked : box27031_1_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram12_run box27031_1_gram12_left_eq box27031_1_gram12_right_eq box27031_1_gram13_checked box27031_1_gram14_checked

private theorem box27031_1_gram19_run : box27031_1_gram11_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram11_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram11_right

private def box27031_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram11_right 0 0 0 10 (-180632119818727) false).map Grid.toRows)
private def box27031_1_gram19_left : Option (Grid 12) := box27031_1_gram19_leftRows.map Grid.ofRows
private theorem box27031_1_gram19_left_eq : splitChild? row27031Orientation.signs box27031_1_gram11_right 0 0 0 10 (-180632119818727) false = box27031_1_gram19_left := by decide +kernel

private def box27031_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram11_right 0 0 0 10 (-180632119818727) true).map Grid.toRows)
private def box27031_1_gram19_right : Option (Grid 12) := box27031_1_gram19_rightRows.map Grid.ofRows
private theorem box27031_1_gram19_right_eq : splitChild? row27031Orientation.signs box27031_1_gram11_right 0 0 0 10 (-180632119818727) true = box27031_1_gram19_right := by decide +kernel

private def box27031_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram19_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_1_gram20_run0 : Option (Grid 12) := box27031_1_gram20_run0Rows.map Grid.ofRows
private theorem box27031_1_gram20_run0_eq : (box27031_1_gram19_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_1_gram20_run0 := by decide +kernel

private theorem box27031_1_gram20_run : box27031_1_gram19_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_1_gram20_run0 :=
  box27031_1_gram20_run0_eq

def box27031_1_gram20 : Tree 12 := .close 1 0xa150
private theorem box27031_1_gram20_checked : box27031_1_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram20_run (by decide +kernel)

private def box27031_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram19_right.bind (run row27031Orientation.signs 20 0x74204210214342313250213052a742a77540a230423054a150a1a34175a032a0a470a270a130a310))).map Grid.toRows)
private def box27031_1_gram21_run0 : Option (Grid 12) := box27031_1_gram21_run0Rows.map Grid.ofRows
private theorem box27031_1_gram21_run0_eq : (box27031_1_gram19_right.bind (run row27031Orientation.signs 20 0x74204210214342313250213052a742a77540a230423054a150a1a34175a032a0a470a270a130a310)) = box27031_1_gram21_run0 := by decide +kernel

private theorem box27031_1_gram21_run : box27031_1_gram19_right.bind (run row27031Orientation.signs 20 0x74204210214342313250213052a742a77540a230423054a150a1a34175a032a0a470a270a130a310) = box27031_1_gram21_run0 :=
  box27031_1_gram21_run0_eq

def box27031_1_gram21 : Tree 12 := .close 20 0x74204210214342313250213052a742a77540a230423054a150a1a34175a032a0a470a270a130a310
private theorem box27031_1_gram21_checked : box27031_1_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram21_run (by decide +kernel)

def box27031_1_gram19 : Tree 12 := .split 0 0x0 0 10 (-180632119818727) box27031_1_gram20 box27031_1_gram21
private theorem box27031_1_gram19_checked : box27031_1_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram19_run box27031_1_gram19_left_eq box27031_1_gram19_right_eq box27031_1_gram20_checked box27031_1_gram21_checked

def box27031_1_gram11 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box27031_1_gram12 box27031_1_gram19
private theorem box27031_1_gram11_checked : box27031_1_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram11_run box27031_1_gram11_left_eq box27031_1_gram11_right_eq box27031_1_gram12_checked box27031_1_gram19_checked

def box27031_1_gram5 : Tree 12 := .split 4 0x50a1a130a320a410 0 7 (62142239410324) box27031_1_gram6 box27031_1_gram11
private theorem box27031_1_gram5_checked : box27031_1_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram5_run box27031_1_gram5_left_eq box27031_1_gram5_right_eq box27031_1_gram6_checked box27031_1_gram11_checked

private theorem box27031_1_gram22_run : box27031_1_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram4_right

private def box27031_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram4_right 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram22_left : Option (Grid 12) := box27031_1_gram22_leftRows.map Grid.ofRows
private theorem box27031_1_gram22_left_eq : splitChild? row27031Orientation.signs box27031_1_gram4_right 0 0 0 7 (62142239410324) false = box27031_1_gram22_left := by decide +kernel

private def box27031_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram4_right 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram22_right : Option (Grid 12) := box27031_1_gram22_rightRows.map Grid.ofRows
private theorem box27031_1_gram22_right_eq : splitChild? row27031Orientation.signs box27031_1_gram4_right 0 0 0 7 (62142239410324) true = box27031_1_gram22_right := by decide +kernel

private def box27031_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram22_left.bind (run row27031Orientation.signs 2 0x80a787a0))).map Grid.toRows)
private def box27031_1_gram23_run0 : Option (Grid 12) := box27031_1_gram23_run0Rows.map Grid.ofRows
private theorem box27031_1_gram23_run0_eq : (box27031_1_gram22_left.bind (run row27031Orientation.signs 2 0x80a787a0)) = box27031_1_gram23_run0 := by decide +kernel

private theorem box27031_1_gram23_run : box27031_1_gram22_left.bind (run row27031Orientation.signs 2 0x80a787a0) = box27031_1_gram23_run0 :=
  box27031_1_gram23_run0_eq

private def box27031_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram23_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram23_left : Option (Grid 12) := box27031_1_gram23_leftRows.map Grid.ofRows
private theorem box27031_1_gram23_left_eq : splitChild? row27031Orientation.signs box27031_1_gram23_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram23_left := by decide +kernel

private def box27031_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram23_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram23_right : Option (Grid 12) := box27031_1_gram23_rightRows.map Grid.ofRows
private theorem box27031_1_gram23_right_eq : splitChild? row27031Orientation.signs box27031_1_gram23_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram23_right := by decide +kernel

private def box27031_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram23_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram24_run0 : Option (Grid 12) := box27031_1_gram24_run0Rows.map Grid.ofRows
private theorem box27031_1_gram24_run0_eq : (box27031_1_gram23_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram24_run0 := by decide +kernel

private theorem box27031_1_gram24_run : box27031_1_gram23_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram24_run0 :=
  box27031_1_gram24_run0_eq

private def box27031_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram24_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram24_left : Option (Grid 12) := box27031_1_gram24_leftRows.map Grid.ofRows
private theorem box27031_1_gram24_left_eq : splitChild? row27031Orientation.signs box27031_1_gram24_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram24_left := by decide +kernel

private def box27031_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram24_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram24_right : Option (Grid 12) := box27031_1_gram24_rightRows.map Grid.ofRows
private theorem box27031_1_gram24_right_eq : splitChild? row27031Orientation.signs box27031_1_gram24_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram24_right := by decide +kernel

private def box27031_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram24_left.bind (run row27031Orientation.signs 2 0x80a7a130))).map Grid.toRows)
private def box27031_1_gram25_run0 : Option (Grid 12) := box27031_1_gram25_run0Rows.map Grid.ofRows
private theorem box27031_1_gram25_run0_eq : (box27031_1_gram24_left.bind (run row27031Orientation.signs 2 0x80a7a130)) = box27031_1_gram25_run0 := by decide +kernel

private theorem box27031_1_gram25_run : box27031_1_gram24_left.bind (run row27031Orientation.signs 2 0x80a7a130) = box27031_1_gram25_run0 :=
  box27031_1_gram25_run0_eq

private def box27031_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram25_run0 0 0 0 7 (38411486819982) false).map Grid.toRows)
private def box27031_1_gram25_left : Option (Grid 12) := box27031_1_gram25_leftRows.map Grid.ofRows
private theorem box27031_1_gram25_left_eq : splitChild? row27031Orientation.signs box27031_1_gram25_run0 0 0 0 7 (38411486819982) false = box27031_1_gram25_left := by decide +kernel

private def box27031_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram25_run0 0 0 0 7 (38411486819982) true).map Grid.toRows)
private def box27031_1_gram25_right : Option (Grid 12) := box27031_1_gram25_rightRows.map Grid.ofRows
private theorem box27031_1_gram25_right_eq : splitChild? row27031Orientation.signs box27031_1_gram25_run0 0 0 0 7 (38411486819982) true = box27031_1_gram25_right := by decide +kernel

private def box27031_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram25_left.bind (run row27031Orientation.signs 10 0x70a887408430841080a787a080a787a080a787a0))).map Grid.toRows)
private def box27031_1_gram26_run0 : Option (Grid 12) := box27031_1_gram26_run0Rows.map Grid.ofRows
private theorem box27031_1_gram26_run0_eq : (box27031_1_gram25_left.bind (run row27031Orientation.signs 10 0x70a887408430841080a787a080a787a080a787a0)) = box27031_1_gram26_run0 := by decide +kernel

private theorem box27031_1_gram26_run : box27031_1_gram25_left.bind (run row27031Orientation.signs 10 0x70a887408430841080a787a080a787a080a787a0) = box27031_1_gram26_run0 :=
  box27031_1_gram26_run0_eq

def box27031_1_gram26 : Tree 12 := .close 10 0x70a887408430841080a787a080a787a080a787a0
private theorem box27031_1_gram26_checked : box27031_1_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram26_run (by decide +kernel)

private def box27031_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram25_right.bind (run row27031Orientation.signs 3 0x907292a7a270))).map Grid.toRows)
private def box27031_1_gram27_run0 : Option (Grid 12) := box27031_1_gram27_run0Rows.map Grid.ofRows
private theorem box27031_1_gram27_run0_eq : (box27031_1_gram25_right.bind (run row27031Orientation.signs 3 0x907292a7a270)) = box27031_1_gram27_run0 := by decide +kernel

private theorem box27031_1_gram27_run : box27031_1_gram25_right.bind (run row27031Orientation.signs 3 0x907292a7a270) = box27031_1_gram27_run0 :=
  box27031_1_gram27_run0_eq

private def box27031_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram27_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram27_left : Option (Grid 12) := box27031_1_gram27_leftRows.map Grid.ofRows
private theorem box27031_1_gram27_left_eq : splitChild? row27031Orientation.signs box27031_1_gram27_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram27_left := by decide +kernel

private def box27031_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram27_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram27_right : Option (Grid 12) := box27031_1_gram27_rightRows.map Grid.ofRows
private theorem box27031_1_gram27_right_eq : splitChild? row27031Orientation.signs box27031_1_gram27_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram27_right := by decide +kernel

private def box27031_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram27_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140))).map Grid.toRows)
private def box27031_1_gram28_run0 : Option (Grid 12) := box27031_1_gram28_run0Rows.map Grid.ofRows
private theorem box27031_1_gram28_run0_eq : (box27031_1_gram27_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140)) = box27031_1_gram28_run0 := by decide +kernel

private theorem box27031_1_gram28_run : box27031_1_gram27_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140) = box27031_1_gram28_run0 :=
  box27031_1_gram28_run0_eq

def box27031_1_gram28 : Tree 12 := .close 8 0x90319170934071407194917490747140
private theorem box27031_1_gram28_checked : box27031_1_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram28_run (by decide +kernel)

private def box27031_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram29_run0 : Option (Grid 12) := box27031_1_gram29_run0Rows.map Grid.ofRows
private theorem box27031_1_gram29_run0_eq : (box27031_1_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram29_run0 := by decide +kernel

private theorem box27031_1_gram29_run : box27031_1_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram29_run0 :=
  box27031_1_gram29_run0_eq

def box27031_1_gram29 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram29_checked : box27031_1_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram29_run (by decide +kernel)

def box27031_1_gram27 : Tree 12 := .split 3 0x907292a7a270 4 7 (-180796002362037) box27031_1_gram28 box27031_1_gram29
private theorem box27031_1_gram27_checked : box27031_1_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram27_run box27031_1_gram27_left_eq box27031_1_gram27_right_eq box27031_1_gram28_checked box27031_1_gram29_checked

def box27031_1_gram25 : Tree 12 := .split 2 0x80a7a130 0 7 (38411486819982) box27031_1_gram26 box27031_1_gram27
private theorem box27031_1_gram25_checked : box27031_1_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram25_run box27031_1_gram25_left_eq box27031_1_gram25_right_eq box27031_1_gram26_checked box27031_1_gram27_checked

private def box27031_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram24_right.bind (run row27031Orientation.signs 3 0x80a787a0a130))).map Grid.toRows)
private def box27031_1_gram30_run0 : Option (Grid 12) := box27031_1_gram30_run0Rows.map Grid.ofRows
private theorem box27031_1_gram30_run0_eq : (box27031_1_gram24_right.bind (run row27031Orientation.signs 3 0x80a787a0a130)) = box27031_1_gram30_run0 := by decide +kernel

private theorem box27031_1_gram30_run : box27031_1_gram24_right.bind (run row27031Orientation.signs 3 0x80a787a0a130) = box27031_1_gram30_run0 :=
  box27031_1_gram30_run0_eq

private def box27031_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram30_run0 0 0 0 7 (38411486819982) false).map Grid.toRows)
private def box27031_1_gram30_left : Option (Grid 12) := box27031_1_gram30_leftRows.map Grid.ofRows
private theorem box27031_1_gram30_left_eq : splitChild? row27031Orientation.signs box27031_1_gram30_run0 0 0 0 7 (38411486819982) false = box27031_1_gram30_left := by decide +kernel

private def box27031_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram30_run0 0 0 0 7 (38411486819982) true).map Grid.toRows)
private def box27031_1_gram30_right : Option (Grid 12) := box27031_1_gram30_rightRows.map Grid.ofRows
private theorem box27031_1_gram30_right_eq : splitChild? row27031Orientation.signs box27031_1_gram30_run0 0 0 0 7 (38411486819982) true = box27031_1_gram30_right := by decide +kernel

private def box27031_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram30_left.bind (run row27031Orientation.signs 31 0x87a08740843080a7804387a08470841080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0))).map Grid.toRows)
private def box27031_1_gram31_run0 : Option (Grid 12) := box27031_1_gram31_run0Rows.map Grid.ofRows
private theorem box27031_1_gram31_run0_eq : (box27031_1_gram30_left.bind (run row27031Orientation.signs 31 0x87a08740843080a7804387a08470841080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0)) = box27031_1_gram31_run0 := by decide +kernel

private theorem box27031_1_gram31_run : box27031_1_gram30_left.bind (run row27031Orientation.signs 31 0x87a08740843080a7804387a08470841080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0) = box27031_1_gram31_run0 :=
  box27031_1_gram31_run0_eq

def box27031_1_gram31 : Tree 12 := .close 31 0x87a08740843080a7804387a08470841080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a0
private theorem box27031_1_gram31_checked : box27031_1_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram31_run (by decide +kernel)

private theorem box27031_1_gram32_run : box27031_1_gram30_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram30_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram30_right

private def box27031_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram30_right 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram32_left : Option (Grid 12) := box27031_1_gram32_leftRows.map Grid.ofRows
private theorem box27031_1_gram32_left_eq : splitChild? row27031Orientation.signs box27031_1_gram30_right 0 0 4 7 (-180796002362037) false = box27031_1_gram32_left := by decide +kernel

private def box27031_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram30_right 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram32_right : Option (Grid 12) := box27031_1_gram32_rightRows.map Grid.ofRows
private theorem box27031_1_gram32_right_eq : splitChild? row27031Orientation.signs box27031_1_gram30_right 0 0 4 7 (-180796002362037) true = box27031_1_gram32_right := by decide +kernel

private def box27031_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_1_gram33_run0 : Option (Grid 12) := box27031_1_gram33_run0Rows.map Grid.ofRows
private theorem box27031_1_gram33_run0_eq : (box27031_1_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_1_gram33_run0 := by decide +kernel

private theorem box27031_1_gram33_run : box27031_1_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_1_gram33_run0 :=
  box27031_1_gram33_run0_eq

def box27031_1_gram33 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_1_gram33_checked : box27031_1_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram33_run (by decide +kernel)

private def box27031_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram34_run0 : Option (Grid 12) := box27031_1_gram34_run0Rows.map Grid.ofRows
private theorem box27031_1_gram34_run0_eq : (box27031_1_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram34_run0 := by decide +kernel

private theorem box27031_1_gram34_run : box27031_1_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram34_run0 :=
  box27031_1_gram34_run0_eq

def box27031_1_gram34 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram34_checked : box27031_1_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram34_run (by decide +kernel)

def box27031_1_gram32 : Tree 12 := .split 0 0x0 4 7 (-180796002362037) box27031_1_gram33 box27031_1_gram34
private theorem box27031_1_gram32_checked : box27031_1_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram32_run box27031_1_gram32_left_eq box27031_1_gram32_right_eq box27031_1_gram33_checked box27031_1_gram34_checked

def box27031_1_gram30 : Tree 12 := .split 3 0x80a787a0a130 0 7 (38411486819982) box27031_1_gram31 box27031_1_gram32
private theorem box27031_1_gram30_checked : box27031_1_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram30_run box27031_1_gram30_left_eq box27031_1_gram30_right_eq box27031_1_gram31_checked box27031_1_gram32_checked

def box27031_1_gram24 : Tree 12 := .split 2 0xa4977194 0 10 (-132842849551421) box27031_1_gram25 box27031_1_gram30
private theorem box27031_1_gram24_checked : box27031_1_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram24_run box27031_1_gram24_left_eq box27031_1_gram24_right_eq box27031_1_gram25_checked box27031_1_gram30_checked

private def box27031_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram23_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_1_gram35_run0 : Option (Grid 12) := box27031_1_gram35_run0Rows.map Grid.ofRows
private theorem box27031_1_gram35_run0_eq : (box27031_1_gram23_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_1_gram35_run0 := by decide +kernel

private theorem box27031_1_gram35_run : box27031_1_gram23_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_1_gram35_run0 :=
  box27031_1_gram35_run0_eq

private def box27031_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram35_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram35_left : Option (Grid 12) := box27031_1_gram35_leftRows.map Grid.ofRows
private theorem box27031_1_gram35_left_eq : splitChild? row27031Orientation.signs box27031_1_gram35_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram35_left := by decide +kernel

private def box27031_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram35_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram35_right : Option (Grid 12) := box27031_1_gram35_rightRows.map Grid.ofRows
private theorem box27031_1_gram35_right_eq : splitChild? row27031Orientation.signs box27031_1_gram35_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram35_right := by decide +kernel

private def box27031_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram35_left.bind (run row27031Orientation.signs 14 0x432132402140213042a72143423132a0a470a340a42042a7a270a410))).map Grid.toRows)
private def box27031_1_gram36_run0 : Option (Grid 12) := box27031_1_gram36_run0Rows.map Grid.ofRows
private theorem box27031_1_gram36_run0_eq : (box27031_1_gram35_left.bind (run row27031Orientation.signs 14 0x432132402140213042a72143423132a0a470a340a42042a7a270a410)) = box27031_1_gram36_run0 := by decide +kernel

private theorem box27031_1_gram36_run : box27031_1_gram35_left.bind (run row27031Orientation.signs 14 0x432132402140213042a72143423132a0a470a340a42042a7a270a410) = box27031_1_gram36_run0 :=
  box27031_1_gram36_run0_eq

def box27031_1_gram36 : Tree 12 := .close 14 0x432132402140213042a72143423132a0a470a340a42042a7a270a410
private theorem box27031_1_gram36_checked : box27031_1_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram36_run (by decide +kernel)

private def box27031_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram35_right.bind (run row27031Orientation.signs 32 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a080a787a0a270))).map Grid.toRows)
private def box27031_1_gram37_run0 : Option (Grid 12) := box27031_1_gram37_run0Rows.map Grid.ofRows
private theorem box27031_1_gram37_run0_eq : (box27031_1_gram35_right.bind (run row27031Orientation.signs 32 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a080a787a0a270)) = box27031_1_gram37_run0 := by decide +kernel

private def box27031_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram37_run0.bind (run row27031Orientation.signs 10 0x80a7804187a0847080a7804187a0847080a78041))).map Grid.toRows)
private def box27031_1_gram37_run32 : Option (Grid 12) := box27031_1_gram37_run32Rows.map Grid.ofRows
private theorem box27031_1_gram37_run32_eq : (box27031_1_gram37_run0.bind (run row27031Orientation.signs 10 0x80a7804187a0847080a7804187a0847080a78041)) = box27031_1_gram37_run32 := by decide +kernel

private theorem box27031_1_gram37_run : box27031_1_gram35_right.bind (run row27031Orientation.signs 42 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a080a787a0a270) = box27031_1_gram37_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a080a787a0a270 box27031_1_gram37_run0_eq (box27031_1_gram37_run32_eq)

private def box27031_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram37_run32 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram37_left : Option (Grid 12) := box27031_1_gram37_leftRows.map Grid.ofRows
private theorem box27031_1_gram37_left_eq : splitChild? row27031Orientation.signs box27031_1_gram37_run32 0 0 4 7 (-133334497181353) false = box27031_1_gram37_left := by decide +kernel

private def box27031_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram37_run32 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram37_right : Option (Grid 12) := box27031_1_gram37_rightRows.map Grid.ofRows
private theorem box27031_1_gram37_right_eq : splitChild? row27031Orientation.signs box27031_1_gram37_run32 0 0 4 7 (-133334497181353) true = box27031_1_gram37_right := by decide +kernel

private def box27031_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram37_left.bind (run row27031Orientation.signs 8 0xa480a4708470a42042a7a49780438470))).map Grid.toRows)
private def box27031_1_gram38_run0 : Option (Grid 12) := box27031_1_gram38_run0Rows.map Grid.ofRows
private theorem box27031_1_gram38_run0_eq : (box27031_1_gram37_left.bind (run row27031Orientation.signs 8 0xa480a4708470a42042a7a49780438470)) = box27031_1_gram38_run0 := by decide +kernel

private theorem box27031_1_gram38_run : box27031_1_gram37_left.bind (run row27031Orientation.signs 8 0xa480a4708470a42042a7a49780438470) = box27031_1_gram38_run0 :=
  box27031_1_gram38_run0_eq

def box27031_1_gram38 : Tree 12 := .close 8 0xa480a4708470a42042a7a49780438470
private theorem box27031_1_gram38_checked : box27031_1_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram38_run (by decide +kernel)

private def box27031_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram37_right.bind (run row27031Orientation.signs 7 0x8740843070a880a7804387a08470))).map Grid.toRows)
private def box27031_1_gram39_run0 : Option (Grid 12) := box27031_1_gram39_run0Rows.map Grid.ofRows
private theorem box27031_1_gram39_run0_eq : (box27031_1_gram37_right.bind (run row27031Orientation.signs 7 0x8740843070a880a7804387a08470)) = box27031_1_gram39_run0 := by decide +kernel

private theorem box27031_1_gram39_run : box27031_1_gram37_right.bind (run row27031Orientation.signs 7 0x8740843070a880a7804387a08470) = box27031_1_gram39_run0 :=
  box27031_1_gram39_run0_eq

def box27031_1_gram39 : Tree 12 := .close 7 0x8740843070a880a7804387a08470
private theorem box27031_1_gram39_checked : box27031_1_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram39_run (by decide +kernel)

def box27031_1_gram37 : Tree 12 := .split 42 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a787a080a787a080a787a0a270 4 7 (-133334497181353) box27031_1_gram38 box27031_1_gram39
private theorem box27031_1_gram37_checked : box27031_1_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram37_run box27031_1_gram37_left_eq box27031_1_gram37_right_eq box27031_1_gram38_checked box27031_1_gram39_checked

def box27031_1_gram35 : Tree 12 := .split 1 0x4270 0 10 (-132842849551421) box27031_1_gram36 box27031_1_gram37
private theorem box27031_1_gram35_checked : box27031_1_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram35_run box27031_1_gram35_left_eq box27031_1_gram35_right_eq box27031_1_gram36_checked box27031_1_gram37_checked

def box27031_1_gram23 : Tree 12 := .split 2 0x80a787a0 4 7 (-157065249771695) box27031_1_gram24 box27031_1_gram35
private theorem box27031_1_gram23_checked : box27031_1_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram23_run box27031_1_gram23_left_eq box27031_1_gram23_right_eq box27031_1_gram24_checked box27031_1_gram35_checked

private def box27031_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram22_right.bind (run row27031Orientation.signs 2 0x42707320))).map Grid.toRows)
private def box27031_1_gram40_run0 : Option (Grid 12) := box27031_1_gram40_run0Rows.map Grid.ofRows
private theorem box27031_1_gram40_run0_eq : (box27031_1_gram22_right.bind (run row27031Orientation.signs 2 0x42707320)) = box27031_1_gram40_run0 := by decide +kernel

private theorem box27031_1_gram40_run : box27031_1_gram22_right.bind (run row27031Orientation.signs 2 0x42707320) = box27031_1_gram40_run0 :=
  box27031_1_gram40_run0_eq

private def box27031_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram40_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram40_left : Option (Grid 12) := box27031_1_gram40_leftRows.map Grid.ofRows
private theorem box27031_1_gram40_left_eq : splitChild? row27031Orientation.signs box27031_1_gram40_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram40_left := by decide +kernel

private def box27031_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram40_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram40_right : Option (Grid 12) := box27031_1_gram40_rightRows.map Grid.ofRows
private theorem box27031_1_gram40_right_eq : splitChild? row27031Orientation.signs box27031_1_gram40_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram40_right := by decide +kernel

private def box27031_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram40_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram41_run0 : Option (Grid 12) := box27031_1_gram41_run0Rows.map Grid.ofRows
private theorem box27031_1_gram41_run0_eq : (box27031_1_gram40_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram41_run0 := by decide +kernel

private theorem box27031_1_gram41_run : box27031_1_gram40_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram41_run0 :=
  box27031_1_gram41_run0_eq

private def box27031_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram41_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram41_left : Option (Grid 12) := box27031_1_gram41_leftRows.map Grid.ofRows
private theorem box27031_1_gram41_left_eq : splitChild? row27031Orientation.signs box27031_1_gram41_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram41_left := by decide +kernel

private def box27031_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram41_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram41_right : Option (Grid 12) := box27031_1_gram41_rightRows.map Grid.ofRows
private theorem box27031_1_gram41_right_eq : splitChild? row27031Orientation.signs box27031_1_gram41_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram41_right := by decide +kernel

private theorem box27031_1_gram42_run : box27031_1_gram41_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram41_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram41_left

private def box27031_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram41_left 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram42_left : Option (Grid 12) := box27031_1_gram42_leftRows.map Grid.ofRows
private theorem box27031_1_gram42_left_eq : splitChild? row27031Orientation.signs box27031_1_gram41_left 0 0 0 7 (85872992000666) false = box27031_1_gram42_left := by decide +kernel

private def box27031_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram41_left 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram42_right : Option (Grid 12) := box27031_1_gram42_rightRows.map Grid.ofRows
private theorem box27031_1_gram42_right_eq : splitChild? row27031Orientation.signs box27031_1_gram41_left 0 0 0 7 (85872992000666) true = box27031_1_gram42_right := by decide +kernel

private def box27031_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram42_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_1_gram43_run0 : Option (Grid 12) := box27031_1_gram43_run0Rows.map Grid.ofRows
private theorem box27031_1_gram43_run0_eq : (box27031_1_gram42_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_1_gram43_run0 := by decide +kernel

private theorem box27031_1_gram43_run : box27031_1_gram42_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_1_gram43_run0 :=
  box27031_1_gram43_run0_eq

private def box27031_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram43_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram43_left : Option (Grid 12) := box27031_1_gram43_leftRows.map Grid.ofRows
private theorem box27031_1_gram43_left_eq : splitChild? row27031Orientation.signs box27031_1_gram43_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram43_left := by decide +kernel

private def box27031_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram43_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram43_right : Option (Grid 12) := box27031_1_gram43_rightRows.map Grid.ofRows
private theorem box27031_1_gram43_right_eq : splitChild? row27031Orientation.signs box27031_1_gram43_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram43_right := by decide +kernel

private def box27031_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram43_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_1_gram44_run0 : Option (Grid 12) := box27031_1_gram44_run0Rows.map Grid.ofRows
private theorem box27031_1_gram44_run0_eq : (box27031_1_gram43_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_1_gram44_run0 := by decide +kernel

private theorem box27031_1_gram44_run : box27031_1_gram43_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_1_gram44_run0 :=
  box27031_1_gram44_run0_eq

def box27031_1_gram44 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_1_gram44_checked : box27031_1_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram44_run (by decide +kernel)

private def box27031_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram45_run0 : Option (Grid 12) := box27031_1_gram45_run0Rows.map Grid.ofRows
private theorem box27031_1_gram45_run0_eq : (box27031_1_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram45_run0 := by decide +kernel

private theorem box27031_1_gram45_run : box27031_1_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram45_run0 :=
  box27031_1_gram45_run0_eq

def box27031_1_gram45 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram45_checked : box27031_1_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram45_run (by decide +kernel)

def box27031_1_gram43 : Tree 12 := .split 1 0xa130 4 7 (-180796002362037) box27031_1_gram44 box27031_1_gram45
private theorem box27031_1_gram43_checked : box27031_1_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram43_run box27031_1_gram43_left_eq box27031_1_gram43_right_eq box27031_1_gram44_checked box27031_1_gram45_checked

private def box27031_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram42_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_1_gram46_run0 : Option (Grid 12) := box27031_1_gram46_run0Rows.map Grid.ofRows
private theorem box27031_1_gram46_run0_eq : (box27031_1_gram42_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_1_gram46_run0 := by decide +kernel

private theorem box27031_1_gram46_run : box27031_1_gram42_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_1_gram46_run0 :=
  box27031_1_gram46_run0_eq

private def box27031_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram46_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram46_left : Option (Grid 12) := box27031_1_gram46_leftRows.map Grid.ofRows
private theorem box27031_1_gram46_left_eq : splitChild? row27031Orientation.signs box27031_1_gram46_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram46_left := by decide +kernel

private def box27031_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram46_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram46_right : Option (Grid 12) := box27031_1_gram46_rightRows.map Grid.ofRows
private theorem box27031_1_gram46_right_eq : splitChild? row27031Orientation.signs box27031_1_gram46_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram46_right := by decide +kernel

private def box27031_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram46_left.bind (run row27031Orientation.signs 15 0x109790a4a97491749074907292a1a971a47190717140a497719491747140))).map Grid.toRows)
private def box27031_1_gram47_run0 : Option (Grid 12) := box27031_1_gram47_run0Rows.map Grid.ofRows
private theorem box27031_1_gram47_run0_eq : (box27031_1_gram46_left.bind (run row27031Orientation.signs 15 0x109790a4a97491749074907292a1a971a47190717140a497719491747140)) = box27031_1_gram47_run0 := by decide +kernel

private theorem box27031_1_gram47_run : box27031_1_gram46_left.bind (run row27031Orientation.signs 15 0x109790a4a97491749074907292a1a971a47190717140a497719491747140) = box27031_1_gram47_run0 :=
  box27031_1_gram47_run0_eq

def box27031_1_gram47 : Tree 12 := .close 15 0x109790a4a97491749074907292a1a971a47190717140a497719491747140
private theorem box27031_1_gram47_checked : box27031_1_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram47_run (by decide +kernel)

private def box27031_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram48_run0 : Option (Grid 12) := box27031_1_gram48_run0Rows.map Grid.ofRows
private theorem box27031_1_gram48_run0_eq : (box27031_1_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram48_run0 := by decide +kernel

private theorem box27031_1_gram48_run : box27031_1_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram48_run0 :=
  box27031_1_gram48_run0_eq

def box27031_1_gram48 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram48_checked : box27031_1_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram48_run (by decide +kernel)

def box27031_1_gram46 : Tree 12 := .split 5 0x213032a0a130a320a270 4 7 (-180796002362037) box27031_1_gram47 box27031_1_gram48
private theorem box27031_1_gram46_checked : box27031_1_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram46_run box27031_1_gram46_left_eq box27031_1_gram46_right_eq box27031_1_gram47_checked box27031_1_gram48_checked

def box27031_1_gram42 : Tree 12 := .split 0 0x0 0 7 (85872992000666) box27031_1_gram43 box27031_1_gram46
private theorem box27031_1_gram42_checked : box27031_1_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram42_run box27031_1_gram42_left_eq box27031_1_gram42_right_eq box27031_1_gram43_checked box27031_1_gram46_checked

private def box27031_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram41_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_1_gram49_run0 : Option (Grid 12) := box27031_1_gram49_run0Rows.map Grid.ofRows
private theorem box27031_1_gram49_run0_eq : (box27031_1_gram41_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_1_gram49_run0 := by decide +kernel

private theorem box27031_1_gram49_run : box27031_1_gram41_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_1_gram49_run0 :=
  box27031_1_gram49_run0_eq

private def box27031_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram49_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram49_left : Option (Grid 12) := box27031_1_gram49_leftRows.map Grid.ofRows
private theorem box27031_1_gram49_left_eq : splitChild? row27031Orientation.signs box27031_1_gram49_run0 0 0 0 7 (85872992000666) false = box27031_1_gram49_left := by decide +kernel

private def box27031_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram49_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram49_right : Option (Grid 12) := box27031_1_gram49_rightRows.map Grid.ofRows
private theorem box27031_1_gram49_right_eq : splitChild? row27031Orientation.signs box27031_1_gram49_run0 0 0 0 7 (85872992000666) true = box27031_1_gram49_right := by decide +kernel

private theorem box27031_1_gram50_run : box27031_1_gram49_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram49_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram49_left

private def box27031_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram49_left 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram50_left : Option (Grid 12) := box27031_1_gram50_leftRows.map Grid.ofRows
private theorem box27031_1_gram50_left_eq : splitChild? row27031Orientation.signs box27031_1_gram49_left 0 0 4 7 (-180796002362037) false = box27031_1_gram50_left := by decide +kernel

private def box27031_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram49_left 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram50_right : Option (Grid 12) := box27031_1_gram50_rightRows.map Grid.ofRows
private theorem box27031_1_gram50_right_eq : splitChild? row27031Orientation.signs box27031_1_gram49_left 0 0 4 7 (-180796002362037) true = box27031_1_gram50_right := by decide +kernel

private def box27031_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram50_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_1_gram51_run0 : Option (Grid 12) := box27031_1_gram51_run0Rows.map Grid.ofRows
private theorem box27031_1_gram51_run0_eq : (box27031_1_gram50_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_1_gram51_run0 := by decide +kernel

private theorem box27031_1_gram51_run : box27031_1_gram50_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_1_gram51_run0 :=
  box27031_1_gram51_run0_eq

def box27031_1_gram51 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_1_gram51_checked : box27031_1_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram51_run (by decide +kernel)

private def box27031_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram52_run0 : Option (Grid 12) := box27031_1_gram52_run0Rows.map Grid.ofRows
private theorem box27031_1_gram52_run0_eq : (box27031_1_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram52_run0 := by decide +kernel

private theorem box27031_1_gram52_run : box27031_1_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram52_run0 :=
  box27031_1_gram52_run0_eq

def box27031_1_gram52 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram52_checked : box27031_1_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram52_run (by decide +kernel)

def box27031_1_gram50 : Tree 12 := .split 0 0x0 4 7 (-180796002362037) box27031_1_gram51 box27031_1_gram52
private theorem box27031_1_gram50_checked : box27031_1_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram50_run box27031_1_gram50_left_eq box27031_1_gram50_right_eq box27031_1_gram51_checked box27031_1_gram52_checked

private def box27031_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram49_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_1_gram53_run0 : Option (Grid 12) := box27031_1_gram53_run0Rows.map Grid.ofRows
private theorem box27031_1_gram53_run0_eq : (box27031_1_gram49_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_1_gram53_run0 := by decide +kernel

private theorem box27031_1_gram53_run : box27031_1_gram49_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_1_gram53_run0 :=
  box27031_1_gram53_run0_eq

private def box27031_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram53_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram53_left : Option (Grid 12) := box27031_1_gram53_leftRows.map Grid.ofRows
private theorem box27031_1_gram53_left_eq : splitChild? row27031Orientation.signs box27031_1_gram53_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram53_left := by decide +kernel

private def box27031_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram53_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram53_right : Option (Grid 12) := box27031_1_gram53_rightRows.map Grid.ofRows
private theorem box27031_1_gram53_right_eq : splitChild? row27031Orientation.signs box27031_1_gram53_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram53_right := by decide +kernel

private def box27031_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram53_left.bind (run row27031Orientation.signs 12 0x913093109074907292a1a971907193417140719491747140))).map Grid.toRows)
private def box27031_1_gram54_run0 : Option (Grid 12) := box27031_1_gram54_run0Rows.map Grid.ofRows
private theorem box27031_1_gram54_run0_eq : (box27031_1_gram53_left.bind (run row27031Orientation.signs 12 0x913093109074907292a1a971907193417140719491747140)) = box27031_1_gram54_run0 := by decide +kernel

private theorem box27031_1_gram54_run : box27031_1_gram53_left.bind (run row27031Orientation.signs 12 0x913093109074907292a1a971907193417140719491747140) = box27031_1_gram54_run0 :=
  box27031_1_gram54_run0_eq

def box27031_1_gram54 : Tree 12 := .close 12 0x913093109074907292a1a971907193417140719491747140
private theorem box27031_1_gram54_checked : box27031_1_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram54_run (by decide +kernel)

private def box27031_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram53_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_1_gram55_run0 : Option (Grid 12) := box27031_1_gram55_run0Rows.map Grid.ofRows
private theorem box27031_1_gram55_run0_eq : (box27031_1_gram53_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_1_gram55_run0 := by decide +kernel

private theorem box27031_1_gram55_run : box27031_1_gram53_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_1_gram55_run0 :=
  box27031_1_gram55_run0_eq

def box27031_1_gram55 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_1_gram55_checked : box27031_1_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram55_run (by decide +kernel)

def box27031_1_gram53 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-180796002362037) box27031_1_gram54 box27031_1_gram55
private theorem box27031_1_gram53_checked : box27031_1_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram49_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram53_run box27031_1_gram53_left_eq box27031_1_gram53_right_eq box27031_1_gram54_checked box27031_1_gram55_checked

def box27031_1_gram49 : Tree 12 := .split 2 0xa340a130 0 7 (85872992000666) box27031_1_gram50 box27031_1_gram53
private theorem box27031_1_gram49_checked : box27031_1_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram49_run box27031_1_gram49_left_eq box27031_1_gram49_right_eq box27031_1_gram50_checked box27031_1_gram53_checked

def box27031_1_gram41 : Tree 12 := .split 2 0xa4977194 0 10 (-132842849551421) box27031_1_gram42 box27031_1_gram49
private theorem box27031_1_gram41_checked : box27031_1_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram41_run box27031_1_gram41_left_eq box27031_1_gram41_right_eq box27031_1_gram42_checked box27031_1_gram49_checked

private theorem box27031_1_gram56_run : box27031_1_gram40_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram40_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram40_right

private def box27031_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram40_right 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram56_left : Option (Grid 12) := box27031_1_gram56_leftRows.map Grid.ofRows
private theorem box27031_1_gram56_left_eq : splitChild? row27031Orientation.signs box27031_1_gram40_right 0 0 0 10 (-132842849551421) false = box27031_1_gram56_left := by decide +kernel

private def box27031_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram40_right 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram56_right : Option (Grid 12) := box27031_1_gram56_rightRows.map Grid.ofRows
private theorem box27031_1_gram56_right_eq : splitChild? row27031Orientation.signs box27031_1_gram40_right 0 0 0 10 (-132842849551421) true = box27031_1_gram56_right := by decide +kernel

private def box27031_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram56_left.bind (run row27031Orientation.signs 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310))).map Grid.toRows)
private def box27031_1_gram57_run0 : Option (Grid 12) := box27031_1_gram57_run0Rows.map Grid.ofRows
private theorem box27031_1_gram57_run0_eq : (box27031_1_gram56_left.bind (run row27031Orientation.signs 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310)) = box27031_1_gram57_run0 := by decide +kernel

private theorem box27031_1_gram57_run : box27031_1_gram56_left.bind (run row27031Orientation.signs 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310) = box27031_1_gram57_run0 :=
  box27031_1_gram57_run0_eq

def box27031_1_gram57 : Tree 12 := .close 14 0x43214270214042a74231a47042302130a42042a732a0a270a410a310
private theorem box27031_1_gram57_checked : box27031_1_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram57_run (by decide +kernel)

private def box27031_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram56_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_1_gram58_run0 : Option (Grid 12) := box27031_1_gram58_run0Rows.map Grid.ofRows
private theorem box27031_1_gram58_run0_eq : (box27031_1_gram56_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_1_gram58_run0 := by decide +kernel

private theorem box27031_1_gram58_run : box27031_1_gram56_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_1_gram58_run0 :=
  box27031_1_gram58_run0_eq

private def box27031_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram58_run0 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27031_1_gram58_left : Option (Grid 12) := box27031_1_gram58_leftRows.map Grid.ofRows
private theorem box27031_1_gram58_left_eq : splitChild? row27031Orientation.signs box27031_1_gram58_run0 0 0 0 7 (85872992000666) false = box27031_1_gram58_left := by decide +kernel

private def box27031_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram58_run0 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27031_1_gram58_right : Option (Grid 12) := box27031_1_gram58_rightRows.map Grid.ofRows
private theorem box27031_1_gram58_right_eq : splitChild? row27031Orientation.signs box27031_1_gram58_run0 0 0 0 7 (85872992000666) true = box27031_1_gram58_right := by decide +kernel

private def box27031_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram58_left.bind (run row27031Orientation.signs 9 0x423187a07130213042a773a032a0a2704270))).map Grid.toRows)
private def box27031_1_gram59_run0 : Option (Grid 12) := box27031_1_gram59_run0Rows.map Grid.ofRows
private theorem box27031_1_gram59_run0_eq : (box27031_1_gram58_left.bind (run row27031Orientation.signs 9 0x423187a07130213042a773a032a0a2704270)) = box27031_1_gram59_run0 := by decide +kernel

private theorem box27031_1_gram59_run : box27031_1_gram58_left.bind (run row27031Orientation.signs 9 0x423187a07130213042a773a032a0a2704270) = box27031_1_gram59_run0 :=
  box27031_1_gram59_run0_eq

private def box27031_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram59_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram59_left : Option (Grid 12) := box27031_1_gram59_leftRows.map Grid.ofRows
private theorem box27031_1_gram59_left_eq : splitChild? row27031Orientation.signs box27031_1_gram59_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram59_left := by decide +kernel

private def box27031_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram59_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram59_right : Option (Grid 12) := box27031_1_gram59_rightRows.map Grid.ofRows
private theorem box27031_1_gram59_right_eq : splitChild? row27031Orientation.signs box27031_1_gram59_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram59_right := by decide +kernel

private def box27031_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram59_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_1_gram60_run0 : Option (Grid 12) := box27031_1_gram60_run0Rows.map Grid.ofRows
private theorem box27031_1_gram60_run0_eq : (box27031_1_gram59_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_1_gram60_run0 := by decide +kernel

private theorem box27031_1_gram60_run : box27031_1_gram59_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_1_gram60_run0 :=
  box27031_1_gram60_run0_eq

def box27031_1_gram60 : Tree 12 := .close 3 0x429792744270
private theorem box27031_1_gram60_checked : box27031_1_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram60_run (by decide +kernel)

private def box27031_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram59_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140))).map Grid.toRows)
private def box27031_1_gram61_run0 : Option (Grid 12) := box27031_1_gram61_run0Rows.map Grid.ofRows
private theorem box27031_1_gram61_run0_eq : (box27031_1_gram59_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140)) = box27031_1_gram61_run0 := by decide +kernel

private theorem box27031_1_gram61_run : box27031_1_gram59_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140) = box27031_1_gram61_run0 :=
  box27031_1_gram61_run0_eq

def box27031_1_gram61 : Tree 12 := .close 4 0x874184a0a4707140
private theorem box27031_1_gram61_checked : box27031_1_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram61_run (by decide +kernel)

def box27031_1_gram59 : Tree 12 := .split 9 0x423187a07130213042a773a032a0a2704270 4 7 (-133334497181353) box27031_1_gram60 box27031_1_gram61
private theorem box27031_1_gram59_checked : box27031_1_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram59_run box27031_1_gram59_left_eq box27031_1_gram59_right_eq box27031_1_gram60_checked box27031_1_gram61_checked

private def box27031_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram58_right.bind (run row27031Orientation.signs 15 0x109491749074907292a1a97174a0a470a1409174a471a270714071307320))).map Grid.toRows)
private def box27031_1_gram62_run0 : Option (Grid 12) := box27031_1_gram62_run0Rows.map Grid.ofRows
private theorem box27031_1_gram62_run0_eq : (box27031_1_gram58_right.bind (run row27031Orientation.signs 15 0x109491749074907292a1a97174a0a470a1409174a471a270714071307320)) = box27031_1_gram62_run0 := by decide +kernel

private theorem box27031_1_gram62_run : box27031_1_gram58_right.bind (run row27031Orientation.signs 15 0x109491749074907292a1a97174a0a470a1409174a471a270714071307320) = box27031_1_gram62_run0 :=
  box27031_1_gram62_run0_eq

def box27031_1_gram62 : Tree 12 := .close 15 0x109491749074907292a1a97174a0a470a1409174a471a270714071307320
private theorem box27031_1_gram62_checked : box27031_1_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram62_run (by decide +kernel)

def box27031_1_gram58 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (85872992000666) box27031_1_gram59 box27031_1_gram62
private theorem box27031_1_gram58_checked : box27031_1_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram56_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram58_run box27031_1_gram58_left_eq box27031_1_gram58_right_eq box27031_1_gram59_checked box27031_1_gram62_checked

def box27031_1_gram56 : Tree 12 := .split 0 0x0 0 10 (-132842849551421) box27031_1_gram57 box27031_1_gram58
private theorem box27031_1_gram56_checked : box27031_1_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram56_run box27031_1_gram56_left_eq box27031_1_gram56_right_eq box27031_1_gram57_checked box27031_1_gram58_checked

def box27031_1_gram40 : Tree 12 := .split 2 0x42707320 4 7 (-157065249771695) box27031_1_gram41 box27031_1_gram56
private theorem box27031_1_gram40_checked : box27031_1_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram40_run box27031_1_gram40_left_eq box27031_1_gram40_right_eq box27031_1_gram41_checked box27031_1_gram56_checked

def box27031_1_gram22 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27031_1_gram23 box27031_1_gram40
private theorem box27031_1_gram22_checked : box27031_1_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram22_run box27031_1_gram22_left_eq box27031_1_gram22_right_eq box27031_1_gram23_checked box27031_1_gram40_checked

def box27031_1_gram4 : Tree 12 := .split 0 0x0 0 10 (-156737484685074) box27031_1_gram5 box27031_1_gram22
private theorem box27031_1_gram4_checked : box27031_1_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram4_run box27031_1_gram4_left_eq box27031_1_gram4_right_eq box27031_1_gram5_checked box27031_1_gram22_checked

private theorem box27031_1_gram63_run : box27031_1_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram3_right

private def box27031_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram3_right 0 0 0 10 (-156737484685074) false).map Grid.toRows)
private def box27031_1_gram63_left : Option (Grid 12) := box27031_1_gram63_leftRows.map Grid.ofRows
private theorem box27031_1_gram63_left_eq : splitChild? row27031Orientation.signs box27031_1_gram3_right 0 0 0 10 (-156737484685074) false = box27031_1_gram63_left := by decide +kernel

private def box27031_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram3_right 0 0 0 10 (-156737484685074) true).map Grid.toRows)
private def box27031_1_gram63_right : Option (Grid 12) := box27031_1_gram63_rightRows.map Grid.ofRows
private theorem box27031_1_gram63_right_eq : splitChild? row27031Orientation.signs box27031_1_gram3_right 0 0 0 10 (-156737484685074) true = box27031_1_gram63_right := by decide +kernel

private def box27031_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram63_left.bind (run row27031Orientation.signs 13 0x7120423142302130325052a77540541050a1a270a130a320a410))).map Grid.toRows)
private def box27031_1_gram64_run0 : Option (Grid 12) := box27031_1_gram64_run0Rows.map Grid.ofRows
private theorem box27031_1_gram64_run0_eq : (box27031_1_gram63_left.bind (run row27031Orientation.signs 13 0x7120423142302130325052a77540541050a1a270a130a320a410)) = box27031_1_gram64_run0 := by decide +kernel

private theorem box27031_1_gram64_run : box27031_1_gram63_left.bind (run row27031Orientation.signs 13 0x7120423142302130325052a77540541050a1a270a130a320a410) = box27031_1_gram64_run0 :=
  box27031_1_gram64_run0_eq

private def box27031_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram64_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram64_left : Option (Grid 12) := box27031_1_gram64_leftRows.map Grid.ofRows
private theorem box27031_1_gram64_left_eq : splitChild? row27031Orientation.signs box27031_1_gram64_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram64_left := by decide +kernel

private def box27031_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram64_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram64_right : Option (Grid 12) := box27031_1_gram64_rightRows.map Grid.ofRows
private theorem box27031_1_gram64_right_eq : splitChild? row27031Orientation.signs box27031_1_gram64_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram64_right := by decide +kernel

private def box27031_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram64_left.bind (run row27031Orientation.signs 4 0x43213240214042a7))).map Grid.toRows)
private def box27031_1_gram65_run0 : Option (Grid 12) := box27031_1_gram65_run0Rows.map Grid.ofRows
private theorem box27031_1_gram65_run0_eq : (box27031_1_gram64_left.bind (run row27031Orientation.signs 4 0x43213240214042a7)) = box27031_1_gram65_run0 := by decide +kernel

private theorem box27031_1_gram65_run : box27031_1_gram64_left.bind (run row27031Orientation.signs 4 0x43213240214042a7) = box27031_1_gram65_run0 :=
  box27031_1_gram65_run0_eq

def box27031_1_gram65 : Tree 12 := .close 4 0x43213240214042a7
private theorem box27031_1_gram65_checked : box27031_1_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram65_run (by decide +kernel)

private def box27031_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram64_right.bind (run row27031Orientation.signs 3 0x42a7a4717140))).map Grid.toRows)
private def box27031_1_gram66_run0 : Option (Grid 12) := box27031_1_gram66_run0Rows.map Grid.ofRows
private theorem box27031_1_gram66_run0_eq : (box27031_1_gram64_right.bind (run row27031Orientation.signs 3 0x42a7a4717140)) = box27031_1_gram66_run0 := by decide +kernel

private theorem box27031_1_gram66_run : box27031_1_gram64_right.bind (run row27031Orientation.signs 3 0x42a7a4717140) = box27031_1_gram66_run0 :=
  box27031_1_gram66_run0_eq

def box27031_1_gram66 : Tree 12 := .close 3 0x42a7a4717140
private theorem box27031_1_gram66_checked : box27031_1_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram66_run (by decide +kernel)

def box27031_1_gram64 : Tree 12 := .split 13 0x7120423142302130325052a77540541050a1a270a130a320a410 4 7 (-62142239410325) box27031_1_gram65 box27031_1_gram66
private theorem box27031_1_gram64_checked : box27031_1_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram64_run box27031_1_gram64_left_eq box27031_1_gram64_right_eq box27031_1_gram65_checked box27031_1_gram66_checked

private def box27031_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram63_right.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_1_gram67_run0 : Option (Grid 12) := box27031_1_gram67_run0Rows.map Grid.ofRows
private theorem box27031_1_gram67_run0_eq : (box27031_1_gram63_right.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_1_gram67_run0 := by decide +kernel

private theorem box27031_1_gram67_run : box27031_1_gram63_right.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_1_gram67_run0 :=
  box27031_1_gram67_run0_eq

private def box27031_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram67_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram67_left : Option (Grid 12) := box27031_1_gram67_leftRows.map Grid.ofRows
private theorem box27031_1_gram67_left_eq : splitChild? row27031Orientation.signs box27031_1_gram67_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram67_left := by decide +kernel

private def box27031_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram67_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram67_right : Option (Grid 12) := box27031_1_gram67_rightRows.map Grid.ofRows
private theorem box27031_1_gram67_right_eq : splitChild? row27031Orientation.signs box27031_1_gram67_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram67_right := by decide +kernel

private theorem box27031_1_gram68_run : box27031_1_gram67_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram67_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram67_left

private def box27031_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram67_left 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27031_1_gram68_left : Option (Grid 12) := box27031_1_gram68_leftRows.map Grid.ofRows
private theorem box27031_1_gram68_left_eq : splitChild? row27031Orientation.signs box27031_1_gram67_left 0 0 0 7 (62142239410324) false = box27031_1_gram68_left := by decide +kernel

private def box27031_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram67_left 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27031_1_gram68_right : Option (Grid 12) := box27031_1_gram68_rightRows.map Grid.ofRows
private theorem box27031_1_gram68_right_eq : splitChild? row27031Orientation.signs box27031_1_gram67_left 0 0 0 7 (62142239410324) true = box27031_1_gram68_right := by decide +kernel

private def box27031_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram68_left.bind (run row27031Orientation.signs 7 0x40a7a47171407130734173a07140))).map Grid.toRows)
private def box27031_1_gram69_run0 : Option (Grid 12) := box27031_1_gram69_run0Rows.map Grid.ofRows
private theorem box27031_1_gram69_run0_eq : (box27031_1_gram68_left.bind (run row27031Orientation.signs 7 0x40a7a47171407130734173a07140)) = box27031_1_gram69_run0 := by decide +kernel

private theorem box27031_1_gram69_run : box27031_1_gram68_left.bind (run row27031Orientation.signs 7 0x40a7a47171407130734173a07140) = box27031_1_gram69_run0 :=
  box27031_1_gram69_run0_eq

def box27031_1_gram69 : Tree 12 := .close 7 0x40a7a47171407130734173a07140
private theorem box27031_1_gram69_checked : box27031_1_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram69_run (by decide +kernel)

private def box27031_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram68_right.bind (run row27031Orientation.signs 9 0x1073714373417340713073a0a340a4707140))).map Grid.toRows)
private def box27031_1_gram70_run0 : Option (Grid 12) := box27031_1_gram70_run0Rows.map Grid.ofRows
private theorem box27031_1_gram70_run0_eq : (box27031_1_gram68_right.bind (run row27031Orientation.signs 9 0x1073714373417340713073a0a340a4707140)) = box27031_1_gram70_run0 := by decide +kernel

private theorem box27031_1_gram70_run : box27031_1_gram68_right.bind (run row27031Orientation.signs 9 0x1073714373417340713073a0a340a4707140) = box27031_1_gram70_run0 :=
  box27031_1_gram70_run0_eq

def box27031_1_gram70 : Tree 12 := .close 9 0x1073714373417340713073a0a340a4707140
private theorem box27031_1_gram70_checked : box27031_1_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram70_run (by decide +kernel)

def box27031_1_gram68 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27031_1_gram69 box27031_1_gram70
private theorem box27031_1_gram68_checked : box27031_1_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram68_run box27031_1_gram68_left_eq box27031_1_gram68_right_eq box27031_1_gram69_checked box27031_1_gram70_checked

private def box27031_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram67_right.bind (run row27031Orientation.signs 10 0x7043734173a0a370a340714071307341a4707140))).map Grid.toRows)
private def box27031_1_gram71_run0 : Option (Grid 12) := box27031_1_gram71_run0Rows.map Grid.ofRows
private theorem box27031_1_gram71_run0_eq : (box27031_1_gram67_right.bind (run row27031Orientation.signs 10 0x7043734173a0a370a340714071307341a4707140)) = box27031_1_gram71_run0 := by decide +kernel

private theorem box27031_1_gram71_run : box27031_1_gram67_right.bind (run row27031Orientation.signs 10 0x7043734173a0a370a340714071307341a4707140) = box27031_1_gram71_run0 :=
  box27031_1_gram71_run0_eq

def box27031_1_gram71 : Tree 12 := .close 10 0x7043734173a0a370a340714071307341a4707140
private theorem box27031_1_gram71_checked : box27031_1_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram67_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram71_run (by decide +kernel)

def box27031_1_gram67 : Tree 12 := .split 3 0x73a0a130a410 4 7 (-62142239410325) box27031_1_gram68 box27031_1_gram71
private theorem box27031_1_gram67_checked : box27031_1_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram67_run box27031_1_gram67_left_eq box27031_1_gram67_right_eq box27031_1_gram68_checked box27031_1_gram71_checked

def box27031_1_gram63 : Tree 12 := .split 0 0x0 0 10 (-156737484685074) box27031_1_gram64 box27031_1_gram67
private theorem box27031_1_gram63_checked : box27031_1_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram63_run box27031_1_gram63_left_eq box27031_1_gram63_right_eq box27031_1_gram64_checked box27031_1_gram67_checked

def box27031_1_gram3 : Tree 12 := .split 1 0x7120 4 7 (-109603744591010) box27031_1_gram4 box27031_1_gram63
theorem box27031_1_gram3_checked : box27031_1_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram3_run box27031_1_gram3_left_eq box27031_1_gram3_right_eq box27031_1_gram4_checked box27031_1_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
