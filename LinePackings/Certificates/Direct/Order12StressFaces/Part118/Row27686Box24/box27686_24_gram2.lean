module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_24_gram2_run0 : Option (Grid 12) := box27686_24_gram2_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2_run0_eq : (box27686_24_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_24_gram2_run0 := by decide +kernel

private theorem box27686_24_gram2_run : box27686_24_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_24_gram2_run0 :=
  box27686_24_gram2_run0_eq

private def box27686_24_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2_run0 0 0 1 7 (-117496996729816) false).map Grid.toRows)
private def box27686_24_gram2_left : Option (Grid 12) := box27686_24_gram2_leftRows.map Grid.ofRows
private theorem box27686_24_gram2_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2_run0 0 0 1 7 (-117496996729816) false = box27686_24_gram2_left := by decide +kernel

private def box27686_24_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2_run0 0 0 1 7 (-117496996729816) true).map Grid.toRows)
private def box27686_24_gram2_right : Option (Grid 12) := box27686_24_gram2_rightRows.map Grid.ofRows
private theorem box27686_24_gram2_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2_run0 0 0 1 7 (-117496996729816) true = box27686_24_gram2_right := by decide +kernel

private def box27686_24_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_24_gram3_run0 : Option (Grid 12) := box27686_24_gram3_run0Rows.map Grid.ofRows
private theorem box27686_24_gram3_run0_eq : (box27686_24_gram2_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_24_gram3_run0 := by decide +kernel

private theorem box27686_24_gram3_run : box27686_24_gram2_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_24_gram3_run0 :=
  box27686_24_gram3_run0_eq

private def box27686_24_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram3_run0 0 0 1 10 (117496996729815) false).map Grid.toRows)
private def box27686_24_gram3_left : Option (Grid 12) := box27686_24_gram3_leftRows.map Grid.ofRows
private theorem box27686_24_gram3_left_eq : splitChild? row27686Orientation.signs box27686_24_gram3_run0 0 0 1 10 (117496996729815) false = box27686_24_gram3_left := by decide +kernel

private def box27686_24_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram3_run0 0 0 1 10 (117496996729815) true).map Grid.toRows)
private def box27686_24_gram3_right : Option (Grid 12) := box27686_24_gram3_rightRows.map Grid.ofRows
private theorem box27686_24_gram3_right_eq : splitChild? row27686Orientation.signs box27686_24_gram3_run0 0 0 1 10 (117496996729815) true = box27686_24_gram3_right := by decide +kernel

private theorem box27686_24_gram4_run : box27686_24_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram3_left

private def box27686_24_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram3_left 0 0 1 7 (-162951414352495) false).map Grid.toRows)
private def box27686_24_gram4_left : Option (Grid 12) := box27686_24_gram4_leftRows.map Grid.ofRows
private theorem box27686_24_gram4_left_eq : splitChild? row27686Orientation.signs box27686_24_gram3_left 0 0 1 7 (-162951414352495) false = box27686_24_gram4_left := by decide +kernel

private def box27686_24_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram3_left 0 0 1 7 (-162951414352495) true).map Grid.toRows)
private def box27686_24_gram4_right : Option (Grid 12) := box27686_24_gram4_rightRows.map Grid.ofRows
private theorem box27686_24_gram4_right_eq : splitChild? row27686Orientation.signs box27686_24_gram3_left 0 0 1 7 (-162951414352495) true = box27686_24_gram4_right := by decide +kernel

private def box27686_24_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031))).map Grid.toRows)
private def box27686_24_gram5_run0 : Option (Grid 12) := box27686_24_gram5_run0Rows.map Grid.ofRows
private theorem box27686_24_gram5_run0_eq : (box27686_24_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031)) = box27686_24_gram5_run0 := by decide +kernel

private theorem box27686_24_gram5_run : box27686_24_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031) = box27686_24_gram5_run0 :=
  box27686_24_gram5_run0_eq

def box27686_24_gram5 : Tree 12 := .close 12 0x107371434371734171304397734170319740713073417031
private theorem box27686_24_gram5_checked : box27686_24_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram5_run (by decide +kernel)

private theorem box27686_24_gram6_run : box27686_24_gram4_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram4_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram4_right

private def box27686_24_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram4_right 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram6_left : Option (Grid 12) := box27686_24_gram6_leftRows.map Grid.ofRows
private theorem box27686_24_gram6_left_eq : splitChild? row27686Orientation.signs box27686_24_gram4_right 0 0 1 10 (72042579107136) false = box27686_24_gram6_left := by decide +kernel

private def box27686_24_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram4_right 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram6_right : Option (Grid 12) := box27686_24_gram6_rightRows.map Grid.ofRows
private theorem box27686_24_gram6_right_eq : splitChild? row27686Orientation.signs box27686_24_gram4_right 0 0 1 10 (72042579107136) true = box27686_24_gram6_right := by decide +kernel

private def box27686_24_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram6_left.bind (run row27686Orientation.signs 3 0x734143a7a471))).map Grid.toRows)
private def box27686_24_gram7_run0 : Option (Grid 12) := box27686_24_gram7_run0Rows.map Grid.ofRows
private theorem box27686_24_gram7_run0_eq : (box27686_24_gram6_left.bind (run row27686Orientation.signs 3 0x734143a7a471)) = box27686_24_gram7_run0 := by decide +kernel

private theorem box27686_24_gram7_run : box27686_24_gram6_left.bind (run row27686Orientation.signs 3 0x734143a7a471) = box27686_24_gram7_run0 :=
  box27686_24_gram7_run0_eq

def box27686_24_gram7 : Tree 12 := .close 3 0x734143a7a471
private theorem box27686_24_gram7_checked : box27686_24_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram6_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram7_run (by decide +kernel)

private def box27686_24_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram6_right.bind (run row27686Orientation.signs 11 0x73944391974091749741973170319173734143a7a471))).map Grid.toRows)
private def box27686_24_gram8_run0 : Option (Grid 12) := box27686_24_gram8_run0Rows.map Grid.ofRows
private theorem box27686_24_gram8_run0_eq : (box27686_24_gram6_right.bind (run row27686Orientation.signs 11 0x73944391974091749741973170319173734143a7a471)) = box27686_24_gram8_run0 := by decide +kernel

private theorem box27686_24_gram8_run : box27686_24_gram6_right.bind (run row27686Orientation.signs 11 0x73944391974091749741973170319173734143a7a471) = box27686_24_gram8_run0 :=
  box27686_24_gram8_run0_eq

def box27686_24_gram8 : Tree 12 := .close 11 0x73944391974091749741973170319173734143a7a471
private theorem box27686_24_gram8_checked : box27686_24_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram6_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram8_run (by decide +kernel)

def box27686_24_gram6 : Tree 12 := .split 0 0x0 1 10 (72042579107136) box27686_24_gram7 box27686_24_gram8
private theorem box27686_24_gram6_checked : box27686_24_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram4_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram6_run box27686_24_gram6_left_eq box27686_24_gram6_right_eq box27686_24_gram7_checked box27686_24_gram8_checked

def box27686_24_gram4 : Tree 12 := .split 0 0x0 1 7 (-162951414352495) box27686_24_gram5 box27686_24_gram6
private theorem box27686_24_gram4_checked : box27686_24_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram4_run box27686_24_gram4_left_eq box27686_24_gram4_right_eq box27686_24_gram5_checked box27686_24_gram6_checked

private theorem box27686_24_gram9_run : box27686_24_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram3_right

private def box27686_24_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram3_right 0 0 1 10 (162951414352494) false).map Grid.toRows)
private def box27686_24_gram9_left : Option (Grid 12) := box27686_24_gram9_leftRows.map Grid.ofRows
private theorem box27686_24_gram9_left_eq : splitChild? row27686Orientation.signs box27686_24_gram3_right 0 0 1 10 (162951414352494) false = box27686_24_gram9_left := by decide +kernel

private def box27686_24_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram3_right 0 0 1 10 (162951414352494) true).map Grid.toRows)
private def box27686_24_gram9_right : Option (Grid 12) := box27686_24_gram9_rightRows.map Grid.ofRows
private theorem box27686_24_gram9_right_eq : splitChild? row27686Orientation.signs box27686_24_gram3_right 0 0 1 10 (162951414352494) true = box27686_24_gram9_right := by decide +kernel

private def box27686_24_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram9_left.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram10_run0 : Option (Grid 12) := box27686_24_gram10_run0Rows.map Grid.ofRows
private theorem box27686_24_gram10_run0_eq : (box27686_24_gram9_left.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram10_run0 := by decide +kernel

private theorem box27686_24_gram10_run : box27686_24_gram9_left.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram10_run0 :=
  box27686_24_gram10_run0_eq

private def box27686_24_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram10_run0 0 0 1 7 (-162951414352495) false).map Grid.toRows)
private def box27686_24_gram10_left : Option (Grid 12) := box27686_24_gram10_leftRows.map Grid.ofRows
private theorem box27686_24_gram10_left_eq : splitChild? row27686Orientation.signs box27686_24_gram10_run0 0 0 1 7 (-162951414352495) false = box27686_24_gram10_left := by decide +kernel

private def box27686_24_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram10_run0 0 0 1 7 (-162951414352495) true).map Grid.toRows)
private def box27686_24_gram10_right : Option (Grid 12) := box27686_24_gram10_rightRows.map Grid.ofRows
private theorem box27686_24_gram10_right_eq : splitChild? row27686Orientation.signs box27686_24_gram10_run0 0 0 1 7 (-162951414352495) true = box27686_24_gram10_right := by decide +kernel

private def box27686_24_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram10_left.bind (run row27686Orientation.signs 16 0x743143a0a470a3707130a0737341a0417031a470713043a7a073a47173417031))).map Grid.toRows)
private def box27686_24_gram11_run0 : Option (Grid 12) := box27686_24_gram11_run0Rows.map Grid.ofRows
private theorem box27686_24_gram11_run0_eq : (box27686_24_gram10_left.bind (run row27686Orientation.signs 16 0x743143a0a470a3707130a0737341a0417031a470713043a7a073a47173417031)) = box27686_24_gram11_run0 := by decide +kernel

private theorem box27686_24_gram11_run : box27686_24_gram10_left.bind (run row27686Orientation.signs 16 0x743143a0a470a3707130a0737341a0417031a470713043a7a073a47173417031) = box27686_24_gram11_run0 :=
  box27686_24_gram11_run0_eq

def box27686_24_gram11 : Tree 12 := .close 16 0x743143a0a470a3707130a0737341a0417031a470713043a7a073a47173417031
private theorem box27686_24_gram11_checked : box27686_24_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram10_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram11_run (by decide +kernel)

private def box27686_24_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram10_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341))).map Grid.toRows)
private def box27686_24_gram12_run0 : Option (Grid 12) := box27686_24_gram12_run0Rows.map Grid.ofRows
private theorem box27686_24_gram12_run0_eq : (box27686_24_gram10_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341)) = box27686_24_gram12_run0 := by decide +kernel

private theorem box27686_24_gram12_run : box27686_24_gram10_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341) = box27686_24_gram12_run0 :=
  box27686_24_gram12_run0_eq

def box27686_24_gram12 : Tree 12 := .close 6 0x7341437575a154a1a4717341
private theorem box27686_24_gram12_checked : box27686_24_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram10_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram12_run (by decide +kernel)

def box27686_24_gram10 : Tree 12 := .split 1 0xa031 1 7 (-162951414352495) box27686_24_gram11 box27686_24_gram12
private theorem box27686_24_gram10_checked : box27686_24_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram9_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram10_run box27686_24_gram10_left_eq box27686_24_gram10_right_eq box27686_24_gram11_checked box27686_24_gram12_checked

private def box27686_24_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram9_right.bind (run row27686Orientation.signs 2 0x721071a3))).map Grid.toRows)
private def box27686_24_gram13_run0 : Option (Grid 12) := box27686_24_gram13_run0Rows.map Grid.ofRows
private theorem box27686_24_gram13_run0_eq : (box27686_24_gram9_right.bind (run row27686Orientation.signs 2 0x721071a3)) = box27686_24_gram13_run0 := by decide +kernel

private theorem box27686_24_gram13_run : box27686_24_gram9_right.bind (run row27686Orientation.signs 2 0x721071a3) = box27686_24_gram13_run0 :=
  box27686_24_gram13_run0_eq

def box27686_24_gram13 : Tree 12 := .close 2 0x721071a3
private theorem box27686_24_gram13_checked : box27686_24_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram9_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram13_run (by decide +kernel)

def box27686_24_gram9 : Tree 12 := .split 0 0x0 1 10 (162951414352494) box27686_24_gram10 box27686_24_gram13
private theorem box27686_24_gram9_checked : box27686_24_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram9_run box27686_24_gram9_left_eq box27686_24_gram9_right_eq box27686_24_gram10_checked box27686_24_gram13_checked

def box27686_24_gram3 : Tree 12 := .split 1 0x9174 1 10 (117496996729815) box27686_24_gram4 box27686_24_gram9
private theorem box27686_24_gram3_checked : box27686_24_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram3_run box27686_24_gram3_left_eq box27686_24_gram3_right_eq box27686_24_gram4_checked box27686_24_gram9_checked

private theorem box27686_24_gram14_run : box27686_24_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2_right

private def box27686_24_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2_right 0 0 1 10 (117496996729815) false).map Grid.toRows)
private def box27686_24_gram14_left : Option (Grid 12) := box27686_24_gram14_leftRows.map Grid.ofRows
private theorem box27686_24_gram14_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2_right 0 0 1 10 (117496996729815) false = box27686_24_gram14_left := by decide +kernel

private def box27686_24_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2_right 0 0 1 10 (117496996729815) true).map Grid.toRows)
private def box27686_24_gram14_right : Option (Grid 12) := box27686_24_gram14_rightRows.map Grid.ofRows
private theorem box27686_24_gram14_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2_right 0 0 1 10 (117496996729815) true = box27686_24_gram14_right := by decide +kernel

private theorem box27686_24_gram15_run : box27686_24_gram14_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram14_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram14_left

private def box27686_24_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram14_left 0 0 3 7 (-121501433268970) false).map Grid.toRows)
private def box27686_24_gram15_left : Option (Grid 12) := box27686_24_gram15_leftRows.map Grid.ofRows
private theorem box27686_24_gram15_left_eq : splitChild? row27686Orientation.signs box27686_24_gram14_left 0 0 3 7 (-121501433268970) false = box27686_24_gram15_left := by decide +kernel

private def box27686_24_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram14_left 0 0 3 7 (-121501433268970) true).map Grid.toRows)
private def box27686_24_gram15_right : Option (Grid 12) := box27686_24_gram15_rightRows.map Grid.ofRows
private theorem box27686_24_gram15_right_eq : splitChild? row27686Orientation.signs box27686_24_gram14_left 0 0 3 7 (-121501433268970) true = box27686_24_gram15_right := by decide +kernel

private def box27686_24_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram15_left.bind (run row27686Orientation.signs 2 0x73417183))).map Grid.toRows)
private def box27686_24_gram16_run0 : Option (Grid 12) := box27686_24_gram16_run0Rows.map Grid.ofRows
private theorem box27686_24_gram16_run0_eq : (box27686_24_gram15_left.bind (run row27686Orientation.signs 2 0x73417183)) = box27686_24_gram16_run0 := by decide +kernel

private theorem box27686_24_gram16_run : box27686_24_gram15_left.bind (run row27686Orientation.signs 2 0x73417183) = box27686_24_gram16_run0 :=
  box27686_24_gram16_run0_eq

def box27686_24_gram16 : Tree 12 := .close 2 0x73417183
private theorem box27686_24_gram16_checked : box27686_24_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram15_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram16_run (by decide +kernel)

private theorem box27686_24_gram17_run : box27686_24_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram15_right

private def box27686_24_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram15_right 0 0 1 7 (-72042579107137) false).map Grid.toRows)
private def box27686_24_gram17_left : Option (Grid 12) := box27686_24_gram17_leftRows.map Grid.ofRows
private theorem box27686_24_gram17_left_eq : splitChild? row27686Orientation.signs box27686_24_gram15_right 0 0 1 7 (-72042579107137) false = box27686_24_gram17_left := by decide +kernel

private def box27686_24_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram15_right 0 0 1 7 (-72042579107137) true).map Grid.toRows)
private def box27686_24_gram17_right : Option (Grid 12) := box27686_24_gram17_rightRows.map Grid.ofRows
private theorem box27686_24_gram17_right_eq : splitChild? row27686Orientation.signs box27686_24_gram15_right 0 0 1 7 (-72042579107137) true = box27686_24_gram17_right := by decide +kernel

private theorem box27686_24_gram18_run : box27686_24_gram17_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram17_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram17_left

private def box27686_24_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram17_left 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram18_left : Option (Grid 12) := box27686_24_gram18_leftRows.map Grid.ofRows
private theorem box27686_24_gram18_left_eq : splitChild? row27686Orientation.signs box27686_24_gram17_left 0 0 1 10 (72042579107136) false = box27686_24_gram18_left := by decide +kernel

private def box27686_24_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram17_left 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram18_right : Option (Grid 12) := box27686_24_gram18_rightRows.map Grid.ofRows
private theorem box27686_24_gram18_right_eq : splitChild? row27686Orientation.signs box27686_24_gram17_left 0 0 1 10 (72042579107136) true = box27686_24_gram18_right := by decide +kernel

private def box27686_24_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram18_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471))).map Grid.toRows)
private def box27686_24_gram19_run0 : Option (Grid 12) := box27686_24_gram19_run0Rows.map Grid.ofRows
private theorem box27686_24_gram19_run0_eq : (box27686_24_gram18_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471)) = box27686_24_gram19_run0 := by decide +kernel

private theorem box27686_24_gram19_run : box27686_24_gram18_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471) = box27686_24_gram19_run0 :=
  box27686_24_gram19_run0_eq

def box27686_24_gram19 : Tree 12 := .close 6 0x734143919173734143a7a471
private theorem box27686_24_gram19_checked : box27686_24_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram18_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram19_run (by decide +kernel)

private def box27686_24_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram18_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram20_run0 : Option (Grid 12) := box27686_24_gram20_run0Rows.map Grid.ofRows
private theorem box27686_24_gram20_run0_eq : (box27686_24_gram18_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram20_run0 := by decide +kernel

private theorem box27686_24_gram20_run : box27686_24_gram18_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram20_run0 :=
  box27686_24_gram20_run0_eq

private def box27686_24_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram20_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram20_left : Option (Grid 12) := box27686_24_gram20_leftRows.map Grid.ofRows
private theorem box27686_24_gram20_left_eq : splitChild? row27686Orientation.signs box27686_24_gram20_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram20_left := by decide +kernel

private def box27686_24_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram20_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram20_right : Option (Grid 12) := box27686_24_gram20_rightRows.map Grid.ofRows
private theorem box27686_24_gram20_right_eq : splitChild? row27686Orientation.signs box27686_24_gram20_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram20_right := by decide +kernel

private def box27686_24_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram20_left.bind (run row27686Orientation.signs 6 0x754375a15471537143717341))).map Grid.toRows)
private def box27686_24_gram21_run0 : Option (Grid 12) := box27686_24_gram21_run0Rows.map Grid.ofRows
private theorem box27686_24_gram21_run0_eq : (box27686_24_gram20_left.bind (run row27686Orientation.signs 6 0x754375a15471537143717341)) = box27686_24_gram21_run0 := by decide +kernel

private theorem box27686_24_gram21_run : box27686_24_gram20_left.bind (run row27686Orientation.signs 6 0x754375a15471537143717341) = box27686_24_gram21_run0 :=
  box27686_24_gram21_run0_eq

def box27686_24_gram21 : Tree 12 := .close 6 0x754375a15471537143717341
private theorem box27686_24_gram21_checked : box27686_24_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram20_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram21_run (by decide +kernel)

private def box27686_24_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram20_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341))).map Grid.toRows)
private def box27686_24_gram22_run0 : Option (Grid 12) := box27686_24_gram22_run0Rows.map Grid.ofRows
private theorem box27686_24_gram22_run0_eq : (box27686_24_gram20_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341)) = box27686_24_gram22_run0 := by decide +kernel

private theorem box27686_24_gram22_run : box27686_24_gram20_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341) = box27686_24_gram22_run0 :=
  box27686_24_gram22_run0_eq

def box27686_24_gram22 : Tree 12 := .close 5 0x754375a1547143717341
private theorem box27686_24_gram22_checked : box27686_24_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram20_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram22_run (by decide +kernel)

def box27686_24_gram20 : Tree 12 := .split 1 0x75a1 1 7 (-94769787918477) box27686_24_gram21 box27686_24_gram22
private theorem box27686_24_gram20_checked : box27686_24_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram18_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram20_run box27686_24_gram20_left_eq box27686_24_gram20_right_eq box27686_24_gram21_checked box27686_24_gram22_checked

def box27686_24_gram18 : Tree 12 := .split 0 0x0 1 10 (72042579107136) box27686_24_gram19 box27686_24_gram20
private theorem box27686_24_gram18_checked : box27686_24_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram17_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram18_run box27686_24_gram18_left_eq box27686_24_gram18_right_eq box27686_24_gram19_checked box27686_24_gram20_checked

private def box27686_24_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram17_right.bind (run row27686Orientation.signs 4 0x2130327043717031))).map Grid.toRows)
private def box27686_24_gram23_run0 : Option (Grid 12) := box27686_24_gram23_run0Rows.map Grid.ofRows
private theorem box27686_24_gram23_run0_eq : (box27686_24_gram17_right.bind (run row27686Orientation.signs 4 0x2130327043717031)) = box27686_24_gram23_run0 := by decide +kernel

private theorem box27686_24_gram23_run : box27686_24_gram17_right.bind (run row27686Orientation.signs 4 0x2130327043717031) = box27686_24_gram23_run0 :=
  box27686_24_gram23_run0_eq

private def box27686_24_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram23_run0 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram23_left : Option (Grid 12) := box27686_24_gram23_leftRows.map Grid.ofRows
private theorem box27686_24_gram23_left_eq : splitChild? row27686Orientation.signs box27686_24_gram23_run0 0 0 1 10 (72042579107136) false = box27686_24_gram23_left := by decide +kernel

private def box27686_24_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram23_run0 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram23_right : Option (Grid 12) := box27686_24_gram23_rightRows.map Grid.ofRows
private theorem box27686_24_gram23_right_eq : splitChild? row27686Orientation.signs box27686_24_gram23_run0 0 0 1 10 (72042579107136) true = box27686_24_gram23_right := by decide +kernel

private def box27686_24_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram23_left.bind (run row27686Orientation.signs 19 0x734173212130321021a7a253713273412130321021a7a2537132213032102130321021a7a371))).map Grid.toRows)
private def box27686_24_gram24_run0 : Option (Grid 12) := box27686_24_gram24_run0Rows.map Grid.ofRows
private theorem box27686_24_gram24_run0_eq : (box27686_24_gram23_left.bind (run row27686Orientation.signs 19 0x734173212130321021a7a253713273412130321021a7a2537132213032102130321021a7a371)) = box27686_24_gram24_run0 := by decide +kernel

private theorem box27686_24_gram24_run : box27686_24_gram23_left.bind (run row27686Orientation.signs 19 0x734173212130321021a7a253713273412130321021a7a2537132213032102130321021a7a371) = box27686_24_gram24_run0 :=
  box27686_24_gram24_run0_eq

def box27686_24_gram24 : Tree 12 := .close 19 0x734173212130321021a7a253713273412130321021a7a2537132213032102130321021a7a371
private theorem box27686_24_gram24_checked : box27686_24_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram24_run (by decide +kernel)

private theorem box27686_24_gram25_run : box27686_24_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram23_right

private def box27686_24_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram23_right 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram25_left : Option (Grid 12) := box27686_24_gram25_leftRows.map Grid.ofRows
private theorem box27686_24_gram25_left_eq : splitChild? row27686Orientation.signs box27686_24_gram23_right 0 0 1 10 (94769787918475) false = box27686_24_gram25_left := by decide +kernel

private def box27686_24_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram23_right 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram25_right : Option (Grid 12) := box27686_24_gram25_rightRows.map Grid.ofRows
private theorem box27686_24_gram25_right_eq : splitChild? row27686Orientation.signs box27686_24_gram23_right 0 0 1 10 (94769787918475) true = box27686_24_gram25_right := by decide +kernel

private def box27686_24_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram25_left.bind (run row27686Orientation.signs 28 0x734173212130321021737132734121303210217371322130321021732130321021a7a25373412130321021a7a2532130321021a771a3a371))).map Grid.toRows)
private def box27686_24_gram26_run0 : Option (Grid 12) := box27686_24_gram26_run0Rows.map Grid.ofRows
private theorem box27686_24_gram26_run0_eq : (box27686_24_gram25_left.bind (run row27686Orientation.signs 28 0x734173212130321021737132734121303210217371322130321021732130321021a7a25373412130321021a7a2532130321021a771a3a371)) = box27686_24_gram26_run0 := by decide +kernel

private theorem box27686_24_gram26_run : box27686_24_gram25_left.bind (run row27686Orientation.signs 28 0x734173212130321021737132734121303210217371322130321021732130321021a7a25373412130321021a7a2532130321021a771a3a371) = box27686_24_gram26_run0 :=
  box27686_24_gram26_run0_eq

def box27686_24_gram26 : Tree 12 := .close 28 0x734173212130321021737132734121303210217371322130321021732130321021a7a25373412130321021a7a2532130321021a771a3a371
private theorem box27686_24_gram26_checked : box27686_24_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram26_run (by decide +kernel)

private def box27686_24_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram25_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_24_gram27_run0 : Option (Grid 12) := box27686_24_gram27_run0Rows.map Grid.ofRows
private theorem box27686_24_gram27_run0_eq : (box27686_24_gram25_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_24_gram27_run0 := by decide +kernel

private theorem box27686_24_gram27_run : box27686_24_gram25_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_24_gram27_run0 :=
  box27686_24_gram27_run0_eq

def box27686_24_gram27 : Tree 12 := .close 2 0x734171a3
private theorem box27686_24_gram27_checked : box27686_24_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram25_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram27_run (by decide +kernel)

def box27686_24_gram25 : Tree 12 := .split 0 0x0 1 10 (94769787918475) box27686_24_gram26 box27686_24_gram27
private theorem box27686_24_gram25_checked : box27686_24_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram25_run box27686_24_gram25_left_eq box27686_24_gram25_right_eq box27686_24_gram26_checked box27686_24_gram27_checked

def box27686_24_gram23 : Tree 12 := .split 4 0x2130327043717031 1 10 (72042579107136) box27686_24_gram24 box27686_24_gram25
private theorem box27686_24_gram23_checked : box27686_24_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram23_run box27686_24_gram23_left_eq box27686_24_gram23_right_eq box27686_24_gram24_checked box27686_24_gram25_checked

def box27686_24_gram17 : Tree 12 := .split 0 0x0 1 7 (-72042579107137) box27686_24_gram18 box27686_24_gram23
private theorem box27686_24_gram17_checked : box27686_24_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram17_run box27686_24_gram17_left_eq box27686_24_gram17_right_eq box27686_24_gram18_checked box27686_24_gram23_checked

def box27686_24_gram15 : Tree 12 := .split 0 0x0 3 7 (-121501433268970) box27686_24_gram16 box27686_24_gram17
private theorem box27686_24_gram15_checked : box27686_24_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram14_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram15_run box27686_24_gram15_left_eq box27686_24_gram15_right_eq box27686_24_gram16_checked box27686_24_gram17_checked

private def box27686_24_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram14_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3))).map Grid.toRows)
private def box27686_24_gram28_run0 : Option (Grid 12) := box27686_24_gram28_run0Rows.map Grid.ofRows
private theorem box27686_24_gram28_run0_eq : (box27686_24_gram14_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3)) = box27686_24_gram28_run0 := by decide +kernel

private theorem box27686_24_gram28_run : box27686_24_gram14_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3) = box27686_24_gram28_run0 :=
  box27686_24_gram28_run0_eq

def box27686_24_gram28 : Tree 12 := .close 6 0x9173974391434371734171a3
private theorem box27686_24_gram28_checked : box27686_24_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram14_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram28_run (by decide +kernel)

def box27686_24_gram14 : Tree 12 := .split 0 0x0 1 10 (117496996729815) box27686_24_gram15 box27686_24_gram28
private theorem box27686_24_gram14_checked : box27686_24_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram14_run box27686_24_gram14_left_eq box27686_24_gram14_right_eq box27686_24_gram15_checked box27686_24_gram28_checked

def box27686_24_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-117496996729816) box27686_24_gram3 box27686_24_gram14
theorem box27686_24_gram2_checked : box27686_24_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2_run box27686_24_gram2_left_eq box27686_24_gram2_right_eq box27686_24_gram3_checked box27686_24_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
