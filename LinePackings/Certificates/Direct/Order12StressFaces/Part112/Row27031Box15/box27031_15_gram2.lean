module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_15_gram2_run : box27031_15_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram1_left

private def box27031_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram1_left 0 0 0 7 (119787614801520) false).map Grid.toRows)
private def box27031_15_gram2_left : Option (Grid 12) := box27031_15_gram2_leftRows.map Grid.ofRows
private theorem box27031_15_gram2_left_eq : splitChild? row27031Orientation.signs box27031_15_gram1_left 0 0 0 7 (119787614801520) false = box27031_15_gram2_left := by decide +kernel

private def box27031_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram1_left 0 0 0 7 (119787614801520) true).map Grid.toRows)
private def box27031_15_gram2_right : Option (Grid 12) := box27031_15_gram2_rightRows.map Grid.ofRows
private theorem box27031_15_gram2_right_eq : splitChild? row27031Orientation.signs box27031_15_gram1_left 0 0 0 7 (119787614801520) true = box27031_15_gram2_right := by decide +kernel

private def box27031_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_15_gram3_run0 : Option (Grid 12) := box27031_15_gram3_run0Rows.map Grid.ofRows
private theorem box27031_15_gram3_run0_eq : (box27031_15_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_15_gram3_run0 := by decide +kernel

private theorem box27031_15_gram3_run : box27031_15_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_15_gram3_run0 :=
  box27031_15_gram3_run0_eq

private def box27031_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram3_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box27031_15_gram3_left : Option (Grid 12) := box27031_15_gram3_leftRows.map Grid.ofRows
private theorem box27031_15_gram3_left_eq : splitChild? row27031Orientation.signs box27031_15_gram3_run0 0 0 4 7 (-119787614801521) false = box27031_15_gram3_left := by decide +kernel

private def box27031_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram3_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box27031_15_gram3_right : Option (Grid 12) := box27031_15_gram3_rightRows.map Grid.ofRows
private theorem box27031_15_gram3_right_eq : splitChild? row27031Orientation.signs box27031_15_gram3_run0 0 0 4 7 (-119787614801521) true = box27031_15_gram3_right := by decide +kernel

private def box27031_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram3_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_15_gram4_run0 : Option (Grid 12) := box27031_15_gram4_run0Rows.map Grid.ofRows
private theorem box27031_15_gram4_run0_eq : (box27031_15_gram3_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_15_gram4_run0 := by decide +kernel

private theorem box27031_15_gram4_run : box27031_15_gram3_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_15_gram4_run0 :=
  box27031_15_gram4_run0_eq

private def box27031_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram4_run0 0 0 0 10 (-163348515599411) false).map Grid.toRows)
private def box27031_15_gram4_left : Option (Grid 12) := box27031_15_gram4_leftRows.map Grid.ofRows
private theorem box27031_15_gram4_left_eq : splitChild? row27031Orientation.signs box27031_15_gram4_run0 0 0 0 10 (-163348515599411) false = box27031_15_gram4_left := by decide +kernel

private def box27031_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram4_run0 0 0 0 10 (-163348515599411) true).map Grid.toRows)
private def box27031_15_gram4_right : Option (Grid 12) := box27031_15_gram4_rightRows.map Grid.ofRows
private theorem box27031_15_gram4_right_eq : splitChild? row27031Orientation.signs box27031_15_gram4_run0 0 0 0 10 (-163348515599411) true = box27031_15_gram4_right := by decide +kernel

private def box27031_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram4_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_15_gram5_run0 : Option (Grid 12) := box27031_15_gram5_run0Rows.map Grid.ofRows
private theorem box27031_15_gram5_run0_eq : (box27031_15_gram4_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_15_gram5_run0 := by decide +kernel

private theorem box27031_15_gram5_run : box27031_15_gram4_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_15_gram5_run0 :=
  box27031_15_gram5_run0_eq

def box27031_15_gram5 : Tree 12 := .close 1 0xa150
private theorem box27031_15_gram5_checked : box27031_15_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram5_run (by decide +kernel)

private theorem box27031_15_gram6_run : box27031_15_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram4_right

private def box27031_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram4_right 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram6_left : Option (Grid 12) := box27031_15_gram6_leftRows.map Grid.ofRows
private theorem box27031_15_gram6_left_eq : splitChild? row27031Orientation.signs box27031_15_gram4_right 0 0 0 7 (74831993377561) false = box27031_15_gram6_left := by decide +kernel

private def box27031_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram4_right 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram6_right : Option (Grid 12) := box27031_15_gram6_rightRows.map Grid.ofRows
private theorem box27031_15_gram6_right_eq : splitChild? row27031Orientation.signs box27031_15_gram4_right 0 0 0 7 (74831993377561) true = box27031_15_gram6_right := by decide +kernel

private theorem box27031_15_gram7_run : box27031_15_gram6_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram6_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram6_left

private def box27031_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram6_left 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram7_left : Option (Grid 12) := box27031_15_gram7_leftRows.map Grid.ofRows
private theorem box27031_15_gram7_left_eq : splitChild? row27031Orientation.signs box27031_15_gram6_left 0 0 4 7 (-164743236225480) false = box27031_15_gram7_left := by decide +kernel

private def box27031_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram6_left 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram7_right : Option (Grid 12) := box27031_15_gram7_rightRows.map Grid.ofRows
private theorem box27031_15_gram7_right_eq : splitChild? row27031Orientation.signs box27031_15_gram6_left 0 0 4 7 (-164743236225480) true = box27031_15_gram7_right := by decide +kernel

private def box27031_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_15_gram8_run0 : Option (Grid 12) := box27031_15_gram8_run0Rows.map Grid.ofRows
private theorem box27031_15_gram8_run0_eq : (box27031_15_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_15_gram8_run0 := by decide +kernel

private theorem box27031_15_gram8_run : box27031_15_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_15_gram8_run0 :=
  box27031_15_gram8_run0_eq

private def box27031_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram8_run0 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram8_left : Option (Grid 12) := box27031_15_gram8_leftRows.map Grid.ofRows
private theorem box27031_15_gram8_left_eq : splitChild? row27031Orientation.signs box27031_15_gram8_run0 0 0 0 10 (-140173344574397) false = box27031_15_gram8_left := by decide +kernel

private def box27031_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram8_run0 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram8_right : Option (Grid 12) := box27031_15_gram8_rightRows.map Grid.ofRows
private theorem box27031_15_gram8_right_eq : splitChild? row27031Orientation.signs box27031_15_gram8_run0 0 0 0 10 (-140173344574397) true = box27031_15_gram8_right := by decide +kernel

private def box27031_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram8_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_15_gram9_run0 : Option (Grid 12) := box27031_15_gram9_run0Rows.map Grid.ofRows
private theorem box27031_15_gram9_run0_eq : (box27031_15_gram8_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_15_gram9_run0 := by decide +kernel

private theorem box27031_15_gram9_run : box27031_15_gram8_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_15_gram9_run0 :=
  box27031_15_gram9_run0_eq

private def box27031_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram9_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27031_15_gram9_left : Option (Grid 12) := box27031_15_gram9_leftRows.map Grid.ofRows
private theorem box27031_15_gram9_left_eq : splitChild? row27031Orientation.signs box27031_15_gram9_run0 0 0 0 7 (52354182665581) false = box27031_15_gram9_left := by decide +kernel

private def box27031_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram9_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27031_15_gram9_right : Option (Grid 12) := box27031_15_gram9_rightRows.map Grid.ofRows
private theorem box27031_15_gram9_right_eq : splitChild? row27031Orientation.signs box27031_15_gram9_run0 0 0 0 7 (52354182665581) true = box27031_15_gram9_right := by decide +kernel

private def box27031_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270))).map Grid.toRows)
private def box27031_15_gram10_run0 : Option (Grid 12) := box27031_15_gram10_run0Rows.map Grid.ofRows
private theorem box27031_15_gram10_run0_eq : (box27031_15_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270)) = box27031_15_gram10_run0 := by decide +kernel

private theorem box27031_15_gram10_run : box27031_15_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270) = box27031_15_gram10_run0 :=
  box27031_15_gram10_run0_eq

def box27031_15_gram10 : Tree 12 := .close 2 0xa052a270
private theorem box27031_15_gram10_checked : box27031_15_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram10_run (by decide +kernel)

private def box27031_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram9_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram11_run0 : Option (Grid 12) := box27031_15_gram11_run0Rows.map Grid.ofRows
private theorem box27031_15_gram11_run0_eq : (box27031_15_gram9_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram11_run0 := by decide +kernel

private theorem box27031_15_gram11_run : box27031_15_gram9_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram11_run0 :=
  box27031_15_gram11_run0_eq

private def box27031_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram11_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram11_left : Option (Grid 12) := box27031_15_gram11_leftRows.map Grid.ofRows
private theorem box27031_15_gram11_left_eq : splitChild? row27031Orientation.signs box27031_15_gram11_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram11_left := by decide +kernel

private def box27031_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram11_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram11_right : Option (Grid 12) := box27031_15_gram11_rightRows.map Grid.ofRows
private theorem box27031_15_gram11_right_eq : splitChild? row27031Orientation.signs box27031_15_gram11_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram11_right := by decide +kernel

private def box27031_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194))).map Grid.toRows)
private def box27031_15_gram12_run0 : Option (Grid 12) := box27031_15_gram12_run0Rows.map Grid.ofRows
private theorem box27031_15_gram12_run0_eq : (box27031_15_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194)) = box27031_15_gram12_run0 := by decide +kernel

private theorem box27031_15_gram12_run : box27031_15_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194) = box27031_15_gram12_run0 :=
  box27031_15_gram12_run0_eq

def box27031_15_gram12 : Tree 12 := .close 7 0xa752754154a0a4707140a4977194
private theorem box27031_15_gram12_checked : box27031_15_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram12_run (by decide +kernel)

private def box27031_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_15_gram13_run0 : Option (Grid 12) := box27031_15_gram13_run0Rows.map Grid.ofRows
private theorem box27031_15_gram13_run0_eq : (box27031_15_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_15_gram13_run0 := by decide +kernel

private theorem box27031_15_gram13_run : box27031_15_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_15_gram13_run0 :=
  box27031_15_gram13_run0_eq

def box27031_15_gram13 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_15_gram13_checked : box27031_15_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram13_run (by decide +kernel)

def box27031_15_gram11 : Tree 12 := .split 1 0xa270 4 7 (-187221046937460) box27031_15_gram12 box27031_15_gram13
private theorem box27031_15_gram11_checked : box27031_15_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram11_run box27031_15_gram11_left_eq box27031_15_gram11_right_eq box27031_15_gram12_checked box27031_15_gram13_checked

def box27031_15_gram9 : Tree 12 := .split 1 0xa130 0 7 (52354182665581) box27031_15_gram10 box27031_15_gram11
private theorem box27031_15_gram9_checked : box27031_15_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram9_run box27031_15_gram9_left_eq box27031_15_gram9_right_eq box27031_15_gram10_checked box27031_15_gram11_checked

private def box27031_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram8_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_15_gram14_run0 : Option (Grid 12) := box27031_15_gram14_run0Rows.map Grid.ofRows
private theorem box27031_15_gram14_run0_eq : (box27031_15_gram8_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_15_gram14_run0 := by decide +kernel

private theorem box27031_15_gram14_run : box27031_15_gram8_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_15_gram14_run0 :=
  box27031_15_gram14_run0_eq

private def box27031_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram14_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27031_15_gram14_left : Option (Grid 12) := box27031_15_gram14_leftRows.map Grid.ofRows
private theorem box27031_15_gram14_left_eq : splitChild? row27031Orientation.signs box27031_15_gram14_run0 0 0 0 7 (52354182665581) false = box27031_15_gram14_left := by decide +kernel

private def box27031_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram14_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27031_15_gram14_right : Option (Grid 12) := box27031_15_gram14_rightRows.map Grid.ofRows
private theorem box27031_15_gram14_right_eq : splitChild? row27031Orientation.signs box27031_15_gram14_run0 0 0 0 7 (52354182665581) true = box27031_15_gram14_right := by decide +kernel

private theorem box27031_15_gram15_run : box27031_15_gram14_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram14_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram14_left

private def box27031_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram14_left 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram15_left : Option (Grid 12) := box27031_15_gram15_leftRows.map Grid.ofRows
private theorem box27031_15_gram15_left_eq : splitChild? row27031Orientation.signs box27031_15_gram14_left 0 0 4 7 (-187221046937460) false = box27031_15_gram15_left := by decide +kernel

private def box27031_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram14_left 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram15_right : Option (Grid 12) := box27031_15_gram15_rightRows.map Grid.ofRows
private theorem box27031_15_gram15_right_eq : splitChild? row27031Orientation.signs box27031_15_gram14_left 0 0 4 7 (-187221046937460) true = box27031_15_gram15_right := by decide +kernel

private def box27031_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_15_gram16_run0 : Option (Grid 12) := box27031_15_gram16_run0Rows.map Grid.ofRows
private theorem box27031_15_gram16_run0_eq : (box27031_15_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_15_gram16_run0 := by decide +kernel

private theorem box27031_15_gram16_run : box27031_15_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_15_gram16_run0 :=
  box27031_15_gram16_run0_eq

def box27031_15_gram16 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_15_gram16_checked : box27031_15_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram16_run (by decide +kernel)

private def box27031_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_15_gram17_run0 : Option (Grid 12) := box27031_15_gram17_run0Rows.map Grid.ofRows
private theorem box27031_15_gram17_run0_eq : (box27031_15_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_15_gram17_run0 := by decide +kernel

private theorem box27031_15_gram17_run : box27031_15_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_15_gram17_run0 :=
  box27031_15_gram17_run0_eq

def box27031_15_gram17 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_15_gram17_checked : box27031_15_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram17_run (by decide +kernel)

def box27031_15_gram15 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram16 box27031_15_gram17
private theorem box27031_15_gram15_checked : box27031_15_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram15_run box27031_15_gram15_left_eq box27031_15_gram15_right_eq box27031_15_gram16_checked box27031_15_gram17_checked

private theorem box27031_15_gram18_run : box27031_15_gram14_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram14_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram14_right

private def box27031_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram14_right 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram18_left : Option (Grid 12) := box27031_15_gram18_leftRows.map Grid.ofRows
private theorem box27031_15_gram18_left_eq : splitChild? row27031Orientation.signs box27031_15_gram14_right 0 0 4 7 (-187221046937460) false = box27031_15_gram18_left := by decide +kernel

private def box27031_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram14_right 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram18_right : Option (Grid 12) := box27031_15_gram18_rightRows.map Grid.ofRows
private theorem box27031_15_gram18_right_eq : splitChild? row27031Orientation.signs box27031_15_gram14_right 0 0 4 7 (-187221046937460) true = box27031_15_gram18_right := by decide +kernel

private def box27031_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram18_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_15_gram19_run0 : Option (Grid 12) := box27031_15_gram19_run0Rows.map Grid.ofRows
private theorem box27031_15_gram19_run0_eq : (box27031_15_gram18_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_15_gram19_run0 := by decide +kernel

private theorem box27031_15_gram19_run : box27031_15_gram18_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_15_gram19_run0 :=
  box27031_15_gram19_run0_eq

def box27031_15_gram19 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_15_gram19_checked : box27031_15_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram19_run (by decide +kernel)

private def box27031_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_15_gram20_run0 : Option (Grid 12) := box27031_15_gram20_run0Rows.map Grid.ofRows
private theorem box27031_15_gram20_run0_eq : (box27031_15_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_15_gram20_run0 := by decide +kernel

private theorem box27031_15_gram20_run : box27031_15_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_15_gram20_run0 :=
  box27031_15_gram20_run0_eq

def box27031_15_gram20 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_15_gram20_checked : box27031_15_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram20_run (by decide +kernel)

def box27031_15_gram18 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram19 box27031_15_gram20
private theorem box27031_15_gram18_checked : box27031_15_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram18_run box27031_15_gram18_left_eq box27031_15_gram18_right_eq box27031_15_gram19_checked box27031_15_gram20_checked

def box27031_15_gram14 : Tree 12 := .split 1 0xa130 0 7 (52354182665581) box27031_15_gram15 box27031_15_gram18
private theorem box27031_15_gram14_checked : box27031_15_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram14_run box27031_15_gram14_left_eq box27031_15_gram14_right_eq box27031_15_gram15_checked box27031_15_gram18_checked

def box27031_15_gram8 : Tree 12 := .split 2 0xa4977194 0 10 (-140173344574397) box27031_15_gram9 box27031_15_gram14
private theorem box27031_15_gram8_checked : box27031_15_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram8_run box27031_15_gram8_left_eq box27031_15_gram8_right_eq box27031_15_gram9_checked box27031_15_gram14_checked

private def box27031_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram7_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_15_gram21_run0 : Option (Grid 12) := box27031_15_gram21_run0Rows.map Grid.ofRows
private theorem box27031_15_gram21_run0_eq : (box27031_15_gram7_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_15_gram21_run0 := by decide +kernel

private theorem box27031_15_gram21_run : box27031_15_gram7_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_15_gram21_run0 :=
  box27031_15_gram21_run0_eq

private def box27031_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram21_run0 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram21_left : Option (Grid 12) := box27031_15_gram21_leftRows.map Grid.ofRows
private theorem box27031_15_gram21_left_eq : splitChild? row27031Orientation.signs box27031_15_gram21_run0 0 0 0 10 (-140173344574397) false = box27031_15_gram21_left := by decide +kernel

private def box27031_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram21_run0 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram21_right : Option (Grid 12) := box27031_15_gram21_rightRows.map Grid.ofRows
private theorem box27031_15_gram21_right_eq : splitChild? row27031Orientation.signs box27031_15_gram21_run0 0 0 0 10 (-140173344574397) true = box27031_15_gram21_right := by decide +kernel

private def box27031_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram21_left.bind (run row27031Orientation.signs 12 0x714071307143734173a0a34071a471a0a470a430a130a410))).map Grid.toRows)
private def box27031_15_gram22_run0 : Option (Grid 12) := box27031_15_gram22_run0Rows.map Grid.ofRows
private theorem box27031_15_gram22_run0_eq : (box27031_15_gram21_left.bind (run row27031Orientation.signs 12 0x714071307143734173a0a34071a471a0a470a430a130a410)) = box27031_15_gram22_run0 := by decide +kernel

private theorem box27031_15_gram22_run : box27031_15_gram21_left.bind (run row27031Orientation.signs 12 0x714071307143734173a0a34071a471a0a470a430a130a410) = box27031_15_gram22_run0 :=
  box27031_15_gram22_run0_eq

def box27031_15_gram22 : Tree 12 := .close 12 0x714071307143734173a0a34071a471a0a470a430a130a410
private theorem box27031_15_gram22_checked : box27031_15_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram22_run (by decide +kernel)

private def box27031_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram21_right.bind (run row27031Orientation.signs 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410))).map Grid.toRows)
private def box27031_15_gram23_run0 : Option (Grid 12) := box27031_15_gram23_run0Rows.map Grid.ofRows
private theorem box27031_15_gram23_run0_eq : (box27031_15_gram21_right.bind (run row27031Orientation.signs 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410)) = box27031_15_gram23_run0 := by decide +kernel

private theorem box27031_15_gram23_run : box27031_15_gram21_right.bind (run row27031Orientation.signs 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410) = box27031_15_gram23_run0 :=
  box27031_15_gram23_run0_eq

def box27031_15_gram23 : Tree 12 := .close 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410
private theorem box27031_15_gram23_checked : box27031_15_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram23_run (by decide +kernel)

def box27031_15_gram21 : Tree 12 := .split 1 0x4270 0 10 (-140173344574397) box27031_15_gram22 box27031_15_gram23
private theorem box27031_15_gram21_checked : box27031_15_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram21_run box27031_15_gram21_left_eq box27031_15_gram21_right_eq box27031_15_gram22_checked box27031_15_gram23_checked

def box27031_15_gram7 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram8 box27031_15_gram21
private theorem box27031_15_gram7_checked : box27031_15_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram7_run box27031_15_gram7_left_eq box27031_15_gram7_right_eq box27031_15_gram8_checked box27031_15_gram21_checked

private theorem box27031_15_gram24_run : box27031_15_gram6_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram6_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram6_right

private def box27031_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram6_right 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram24_left : Option (Grid 12) := box27031_15_gram24_leftRows.map Grid.ofRows
private theorem box27031_15_gram24_left_eq : splitChild? row27031Orientation.signs box27031_15_gram6_right 0 0 4 7 (-164743236225480) false = box27031_15_gram24_left := by decide +kernel

private def box27031_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram6_right 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram24_right : Option (Grid 12) := box27031_15_gram24_rightRows.map Grid.ofRows
private theorem box27031_15_gram24_right_eq : splitChild? row27031Orientation.signs box27031_15_gram6_right 0 0 4 7 (-164743236225480) true = box27031_15_gram24_right := by decide +kernel

private def box27031_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram24_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_15_gram25_run0 : Option (Grid 12) := box27031_15_gram25_run0Rows.map Grid.ofRows
private theorem box27031_15_gram25_run0_eq : (box27031_15_gram24_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_15_gram25_run0 := by decide +kernel

private theorem box27031_15_gram25_run : box27031_15_gram24_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_15_gram25_run0 :=
  box27031_15_gram25_run0_eq

private def box27031_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram25_run0 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram25_left : Option (Grid 12) := box27031_15_gram25_leftRows.map Grid.ofRows
private theorem box27031_15_gram25_left_eq : splitChild? row27031Orientation.signs box27031_15_gram25_run0 0 0 0 10 (-140173344574397) false = box27031_15_gram25_left := by decide +kernel

private def box27031_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram25_run0 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram25_right : Option (Grid 12) := box27031_15_gram25_rightRows.map Grid.ofRows
private theorem box27031_15_gram25_right_eq : splitChild? row27031Orientation.signs box27031_15_gram25_run0 0 0 0 10 (-140173344574397) true = box27031_15_gram25_right := by decide +kernel

private def box27031_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram25_left.bind (run row27031Orientation.signs 3 0xa130a410a310))).map Grid.toRows)
private def box27031_15_gram26_run0 : Option (Grid 12) := box27031_15_gram26_run0Rows.map Grid.ofRows
private theorem box27031_15_gram26_run0_eq : (box27031_15_gram25_left.bind (run row27031Orientation.signs 3 0xa130a410a310)) = box27031_15_gram26_run0 := by decide +kernel

private theorem box27031_15_gram26_run : box27031_15_gram25_left.bind (run row27031Orientation.signs 3 0xa130a410a310) = box27031_15_gram26_run0 :=
  box27031_15_gram26_run0_eq

private def box27031_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram26_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram26_left : Option (Grid 12) := box27031_15_gram26_leftRows.map Grid.ofRows
private theorem box27031_15_gram26_left_eq : splitChild? row27031Orientation.signs box27031_15_gram26_run0 0 0 0 7 (97309804089540) false = box27031_15_gram26_left := by decide +kernel

private def box27031_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram26_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram26_right : Option (Grid 12) := box27031_15_gram26_rightRows.map Grid.ofRows
private theorem box27031_15_gram26_right_eq : splitChild? row27031Orientation.signs box27031_15_gram26_run0 0 0 0 7 (97309804089540) true = box27031_15_gram26_right := by decide +kernel

private theorem box27031_15_gram27_run : box27031_15_gram26_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram26_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram26_left

private def box27031_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram26_left 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram27_left : Option (Grid 12) := box27031_15_gram27_leftRows.map Grid.ofRows
private theorem box27031_15_gram27_left_eq : splitChild? row27031Orientation.signs box27031_15_gram26_left 0 0 4 7 (-187221046937460) false = box27031_15_gram27_left := by decide +kernel

private def box27031_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram26_left 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram27_right : Option (Grid 12) := box27031_15_gram27_rightRows.map Grid.ofRows
private theorem box27031_15_gram27_right_eq : splitChild? row27031Orientation.signs box27031_15_gram26_left 0 0 4 7 (-187221046937460) true = box27031_15_gram27_right := by decide +kernel

private def box27031_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram27_left.bind (run row27031Orientation.signs 16 0x70949074905350a1957195419341904191a790a79174a9717140719491747140))).map Grid.toRows)
private def box27031_15_gram28_run0 : Option (Grid 12) := box27031_15_gram28_run0Rows.map Grid.ofRows
private theorem box27031_15_gram28_run0_eq : (box27031_15_gram27_left.bind (run row27031Orientation.signs 16 0x70949074905350a1957195419341904191a790a79174a9717140719491747140)) = box27031_15_gram28_run0 := by decide +kernel

private theorem box27031_15_gram28_run : box27031_15_gram27_left.bind (run row27031Orientation.signs 16 0x70949074905350a1957195419341904191a790a79174a9717140719491747140) = box27031_15_gram28_run0 :=
  box27031_15_gram28_run0_eq

def box27031_15_gram28 : Tree 12 := .close 16 0x70949074905350a1957195419341904191a790a79174a9717140719491747140
private theorem box27031_15_gram28_checked : box27031_15_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram28_run (by decide +kernel)

private def box27031_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_15_gram29_run0 : Option (Grid 12) := box27031_15_gram29_run0Rows.map Grid.ofRows
private theorem box27031_15_gram29_run0_eq : (box27031_15_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_15_gram29_run0 := by decide +kernel

private theorem box27031_15_gram29_run : box27031_15_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_15_gram29_run0 :=
  box27031_15_gram29_run0_eq

def box27031_15_gram29 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_15_gram29_checked : box27031_15_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram29_run (by decide +kernel)

def box27031_15_gram27 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram28 box27031_15_gram29
private theorem box27031_15_gram27_checked : box27031_15_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram27_run box27031_15_gram27_left_eq box27031_15_gram27_right_eq box27031_15_gram28_checked box27031_15_gram29_checked

private def box27031_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram26_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_15_gram30_run0 : Option (Grid 12) := box27031_15_gram30_run0Rows.map Grid.ofRows
private theorem box27031_15_gram30_run0_eq : (box27031_15_gram26_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_15_gram30_run0 := by decide +kernel

private theorem box27031_15_gram30_run : box27031_15_gram26_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_15_gram30_run0 :=
  box27031_15_gram30_run0_eq

private def box27031_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram30_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram30_left : Option (Grid 12) := box27031_15_gram30_leftRows.map Grid.ofRows
private theorem box27031_15_gram30_left_eq : splitChild? row27031Orientation.signs box27031_15_gram30_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram30_left := by decide +kernel

private def box27031_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram30_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram30_right : Option (Grid 12) := box27031_15_gram30_rightRows.map Grid.ofRows
private theorem box27031_15_gram30_right_eq : splitChild? row27031Orientation.signs box27031_15_gram30_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram30_right := by decide +kernel

private def box27031_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram30_left.bind (run row27031Orientation.signs 16 0x91409130931090439310907292a1a97193419031917490719341719491747140))).map Grid.toRows)
private def box27031_15_gram31_run0 : Option (Grid 12) := box27031_15_gram31_run0Rows.map Grid.ofRows
private theorem box27031_15_gram31_run0_eq : (box27031_15_gram30_left.bind (run row27031Orientation.signs 16 0x91409130931090439310907292a1a97193419031917490719341719491747140)) = box27031_15_gram31_run0 := by decide +kernel

private theorem box27031_15_gram31_run : box27031_15_gram30_left.bind (run row27031Orientation.signs 16 0x91409130931090439310907292a1a97193419031917490719341719491747140) = box27031_15_gram31_run0 :=
  box27031_15_gram31_run0_eq

def box27031_15_gram31 : Tree 12 := .close 16 0x91409130931090439310907292a1a97193419031917490719341719491747140
private theorem box27031_15_gram31_checked : box27031_15_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram31_run (by decide +kernel)

private def box27031_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram30_right.bind (run row27031Orientation.signs 4 0xa041a470a4717140))).map Grid.toRows)
private def box27031_15_gram32_run0 : Option (Grid 12) := box27031_15_gram32_run0Rows.map Grid.ofRows
private theorem box27031_15_gram32_run0_eq : (box27031_15_gram30_right.bind (run row27031Orientation.signs 4 0xa041a470a4717140)) = box27031_15_gram32_run0 := by decide +kernel

private theorem box27031_15_gram32_run : box27031_15_gram30_right.bind (run row27031Orientation.signs 4 0xa041a470a4717140) = box27031_15_gram32_run0 :=
  box27031_15_gram32_run0_eq

def box27031_15_gram32 : Tree 12 := .close 4 0xa041a470a4717140
private theorem box27031_15_gram32_checked : box27031_15_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram32_run (by decide +kernel)

def box27031_15_gram30 : Tree 12 := .split 5 0x213032a0a130a320a270 4 7 (-187221046937460) box27031_15_gram31 box27031_15_gram32
private theorem box27031_15_gram30_checked : box27031_15_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram30_run box27031_15_gram30_left_eq box27031_15_gram30_right_eq box27031_15_gram31_checked box27031_15_gram32_checked

def box27031_15_gram26 : Tree 12 := .split 3 0xa130a410a310 0 7 (97309804089540) box27031_15_gram27 box27031_15_gram30
private theorem box27031_15_gram26_checked : box27031_15_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram26_run box27031_15_gram26_left_eq box27031_15_gram26_right_eq box27031_15_gram27_checked box27031_15_gram30_checked

private def box27031_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram25_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_15_gram33_run0 : Option (Grid 12) := box27031_15_gram33_run0Rows.map Grid.ofRows
private theorem box27031_15_gram33_run0_eq : (box27031_15_gram25_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_15_gram33_run0 := by decide +kernel

private theorem box27031_15_gram33_run : box27031_15_gram25_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_15_gram33_run0 :=
  box27031_15_gram33_run0_eq

private def box27031_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram33_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram33_left : Option (Grid 12) := box27031_15_gram33_leftRows.map Grid.ofRows
private theorem box27031_15_gram33_left_eq : splitChild? row27031Orientation.signs box27031_15_gram33_run0 0 0 0 7 (97309804089540) false = box27031_15_gram33_left := by decide +kernel

private def box27031_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram33_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram33_right : Option (Grid 12) := box27031_15_gram33_rightRows.map Grid.ofRows
private theorem box27031_15_gram33_right_eq : splitChild? row27031Orientation.signs box27031_15_gram33_run0 0 0 0 7 (97309804089540) true = box27031_15_gram33_right := by decide +kernel

private theorem box27031_15_gram34_run : box27031_15_gram33_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram33_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram33_left

private def box27031_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram33_left 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram34_left : Option (Grid 12) := box27031_15_gram34_leftRows.map Grid.ofRows
private theorem box27031_15_gram34_left_eq : splitChild? row27031Orientation.signs box27031_15_gram33_left 0 0 4 7 (-187221046937460) false = box27031_15_gram34_left := by decide +kernel

private def box27031_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram33_left 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram34_right : Option (Grid 12) := box27031_15_gram34_rightRows.map Grid.ofRows
private theorem box27031_15_gram34_right_eq : splitChild? row27031Orientation.signs box27031_15_gram33_left 0 0 4 7 (-187221046937460) true = box27031_15_gram34_right := by decide +kernel

private def box27031_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram34_left.bind (run row27031Orientation.signs 10 0x70949074903190a7a97193419041917471947140))).map Grid.toRows)
private def box27031_15_gram35_run0 : Option (Grid 12) := box27031_15_gram35_run0Rows.map Grid.ofRows
private theorem box27031_15_gram35_run0_eq : (box27031_15_gram34_left.bind (run row27031Orientation.signs 10 0x70949074903190a7a97193419041917471947140)) = box27031_15_gram35_run0 := by decide +kernel

private theorem box27031_15_gram35_run : box27031_15_gram34_left.bind (run row27031Orientation.signs 10 0x70949074903190a7a97193419041917471947140) = box27031_15_gram35_run0 :=
  box27031_15_gram35_run0_eq

def box27031_15_gram35 : Tree 12 := .close 10 0x70949074903190a7a97193419041917471947140
private theorem box27031_15_gram35_checked : box27031_15_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram35_run (by decide +kernel)

private def box27031_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram34_right.bind (run row27031Orientation.signs 7 0x9074907190a7a9749174a4717140))).map Grid.toRows)
private def box27031_15_gram36_run0 : Option (Grid 12) := box27031_15_gram36_run0Rows.map Grid.ofRows
private theorem box27031_15_gram36_run0_eq : (box27031_15_gram34_right.bind (run row27031Orientation.signs 7 0x9074907190a7a9749174a4717140)) = box27031_15_gram36_run0 := by decide +kernel

private theorem box27031_15_gram36_run : box27031_15_gram34_right.bind (run row27031Orientation.signs 7 0x9074907190a7a9749174a4717140) = box27031_15_gram36_run0 :=
  box27031_15_gram36_run0_eq

def box27031_15_gram36 : Tree 12 := .close 7 0x9074907190a7a9749174a4717140
private theorem box27031_15_gram36_checked : box27031_15_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram36_run (by decide +kernel)

def box27031_15_gram34 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram35 box27031_15_gram36
private theorem box27031_15_gram34_checked : box27031_15_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram34_run box27031_15_gram34_left_eq box27031_15_gram34_right_eq box27031_15_gram35_checked box27031_15_gram36_checked

private def box27031_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram33_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270))).map Grid.toRows)
private def box27031_15_gram37_run0 : Option (Grid 12) := box27031_15_gram37_run0Rows.map Grid.ofRows
private theorem box27031_15_gram37_run0_eq : (box27031_15_gram33_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270)) = box27031_15_gram37_run0 := by decide +kernel

private theorem box27031_15_gram37_run : box27031_15_gram33_right.bind (run row27031Orientation.signs 4 0x2130a32032a0a270) = box27031_15_gram37_run0 :=
  box27031_15_gram37_run0_eq

private def box27031_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram37_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram37_left : Option (Grid 12) := box27031_15_gram37_leftRows.map Grid.ofRows
private theorem box27031_15_gram37_left_eq : splitChild? row27031Orientation.signs box27031_15_gram37_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram37_left := by decide +kernel

private def box27031_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram37_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram37_right : Option (Grid 12) := box27031_15_gram37_rightRows.map Grid.ofRows
private theorem box27031_15_gram37_right_eq : splitChild? row27031Orientation.signs box27031_15_gram37_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram37_right := by decide +kernel

private def box27031_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram37_left.bind (run row27031Orientation.signs 20 0x97407094904390319310907292a1a97193419031213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_15_gram38_run0 : Option (Grid 12) := box27031_15_gram38_run0Rows.map Grid.ofRows
private theorem box27031_15_gram38_run0_eq : (box27031_15_gram37_left.bind (run row27031Orientation.signs 20 0x97407094904390319310907292a1a97193419031213091749071934132a0a340a497719491747140)) = box27031_15_gram38_run0 := by decide +kernel

private theorem box27031_15_gram38_run : box27031_15_gram37_left.bind (run row27031Orientation.signs 20 0x97407094904390319310907292a1a97193419031213091749071934132a0a340a497719491747140) = box27031_15_gram38_run0 :=
  box27031_15_gram38_run0_eq

def box27031_15_gram38 : Tree 12 := .close 20 0x97407094904390319310907292a1a97193419031213091749071934132a0a340a497719491747140
private theorem box27031_15_gram38_checked : box27031_15_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram38_run (by decide +kernel)

private def box27031_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram37_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_15_gram39_run0 : Option (Grid 12) := box27031_15_gram39_run0Rows.map Grid.ofRows
private theorem box27031_15_gram39_run0_eq : (box27031_15_gram37_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_15_gram39_run0 := by decide +kernel

private theorem box27031_15_gram39_run : box27031_15_gram37_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_15_gram39_run0 :=
  box27031_15_gram39_run0_eq

def box27031_15_gram39 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_15_gram39_checked : box27031_15_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram39_run (by decide +kernel)

def box27031_15_gram37 : Tree 12 := .split 4 0x2130a32032a0a270 4 7 (-187221046937460) box27031_15_gram38 box27031_15_gram39
private theorem box27031_15_gram37_checked : box27031_15_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram37_run box27031_15_gram37_left_eq box27031_15_gram37_right_eq box27031_15_gram38_checked box27031_15_gram39_checked

def box27031_15_gram33 : Tree 12 := .split 2 0xa340a130 0 7 (97309804089540) box27031_15_gram34 box27031_15_gram37
private theorem box27031_15_gram33_checked : box27031_15_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram33_run box27031_15_gram33_left_eq box27031_15_gram33_right_eq box27031_15_gram34_checked box27031_15_gram37_checked

def box27031_15_gram25 : Tree 12 := .split 2 0xa4977194 0 10 (-140173344574397) box27031_15_gram26 box27031_15_gram33
private theorem box27031_15_gram25_checked : box27031_15_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram25_run box27031_15_gram25_left_eq box27031_15_gram25_right_eq box27031_15_gram26_checked box27031_15_gram33_checked

private theorem box27031_15_gram40_run : box27031_15_gram24_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram24_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram24_right

private def box27031_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram24_right 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram40_left : Option (Grid 12) := box27031_15_gram40_leftRows.map Grid.ofRows
private theorem box27031_15_gram40_left_eq : splitChild? row27031Orientation.signs box27031_15_gram24_right 0 0 0 10 (-140173344574397) false = box27031_15_gram40_left := by decide +kernel

private def box27031_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram24_right 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram40_right : Option (Grid 12) := box27031_15_gram40_rightRows.map Grid.ofRows
private theorem box27031_15_gram40_right_eq : splitChild? row27031Orientation.signs box27031_15_gram24_right 0 0 0 10 (-140173344574397) true = box27031_15_gram40_right := by decide +kernel

private def box27031_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram40_left.bind (run row27031Orientation.signs 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310))).map Grid.toRows)
private def box27031_15_gram41_run0 : Option (Grid 12) := box27031_15_gram41_run0Rows.map Grid.ofRows
private theorem box27031_15_gram41_run0_eq : (box27031_15_gram40_left.bind (run row27031Orientation.signs 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310)) = box27031_15_gram41_run0 := by decide +kernel

private theorem box27031_15_gram41_run : box27031_15_gram40_left.bind (run row27031Orientation.signs 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310) = box27031_15_gram41_run0 :=
  box27031_15_gram41_run0_eq

def box27031_15_gram41 : Tree 12 := .close 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310
private theorem box27031_15_gram41_checked : box27031_15_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram41_run (by decide +kernel)

private def box27031_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram40_right.bind (run row27031Orientation.signs 8 0x4230213032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_15_gram42_run0 : Option (Grid 12) := box27031_15_gram42_run0Rows.map Grid.ofRows
private theorem box27031_15_gram42_run0_eq : (box27031_15_gram40_right.bind (run row27031Orientation.signs 8 0x4230213032a0a270a430a130a410a310)) = box27031_15_gram42_run0 := by decide +kernel

private theorem box27031_15_gram42_run : box27031_15_gram40_right.bind (run row27031Orientation.signs 8 0x4230213032a0a270a430a130a410a310) = box27031_15_gram42_run0 :=
  box27031_15_gram42_run0_eq

private def box27031_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram42_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram42_left : Option (Grid 12) := box27031_15_gram42_leftRows.map Grid.ofRows
private theorem box27031_15_gram42_left_eq : splitChild? row27031Orientation.signs box27031_15_gram42_run0 0 0 0 7 (97309804089540) false = box27031_15_gram42_left := by decide +kernel

private def box27031_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram42_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram42_right : Option (Grid 12) := box27031_15_gram42_rightRows.map Grid.ofRows
private theorem box27031_15_gram42_right_eq : splitChild? row27031Orientation.signs box27031_15_gram42_run0 0 0 0 7 (97309804089540) true = box27031_15_gram42_right := by decide +kernel

private def box27031_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram42_left.bind (run row27031Orientation.signs 9 0x71407420712042a721a771a44231a470a270))).map Grid.toRows)
private def box27031_15_gram43_run0 : Option (Grid 12) := box27031_15_gram43_run0Rows.map Grid.ofRows
private theorem box27031_15_gram43_run0_eq : (box27031_15_gram42_left.bind (run row27031Orientation.signs 9 0x71407420712042a721a771a44231a470a270)) = box27031_15_gram43_run0 := by decide +kernel

private theorem box27031_15_gram43_run : box27031_15_gram42_left.bind (run row27031Orientation.signs 9 0x71407420712042a721a771a44231a470a270) = box27031_15_gram43_run0 :=
  box27031_15_gram43_run0_eq

def box27031_15_gram43 : Tree 12 := .close 9 0x71407420712042a721a771a44231a470a270
private theorem box27031_15_gram43_checked : box27031_15_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram43_run (by decide +kernel)

private def box27031_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram42_right.bind (run row27031Orientation.signs 3 0x713073a07320))).map Grid.toRows)
private def box27031_15_gram44_run0 : Option (Grid 12) := box27031_15_gram44_run0Rows.map Grid.ofRows
private theorem box27031_15_gram44_run0_eq : (box27031_15_gram42_right.bind (run row27031Orientation.signs 3 0x713073a07320)) = box27031_15_gram44_run0 := by decide +kernel

private theorem box27031_15_gram44_run : box27031_15_gram42_right.bind (run row27031Orientation.signs 3 0x713073a07320) = box27031_15_gram44_run0 :=
  box27031_15_gram44_run0_eq

private def box27031_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram44_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram44_left : Option (Grid 12) := box27031_15_gram44_leftRows.map Grid.ofRows
private theorem box27031_15_gram44_left_eq : splitChild? row27031Orientation.signs box27031_15_gram44_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram44_left := by decide +kernel

private def box27031_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram44_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram44_right : Option (Grid 12) := box27031_15_gram44_rightRows.map Grid.ofRows
private theorem box27031_15_gram44_right_eq : splitChild? row27031Orientation.signs box27031_15_gram44_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram44_right := by decide +kernel

private def box27031_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram44_left.bind (run row27031Orientation.signs 4 0xa074a47171407194))).map Grid.toRows)
private def box27031_15_gram45_run0 : Option (Grid 12) := box27031_15_gram45_run0Rows.map Grid.ofRows
private theorem box27031_15_gram45_run0_eq : (box27031_15_gram44_left.bind (run row27031Orientation.signs 4 0xa074a47171407194)) = box27031_15_gram45_run0 := by decide +kernel

private theorem box27031_15_gram45_run : box27031_15_gram44_left.bind (run row27031Orientation.signs 4 0xa074a47171407194) = box27031_15_gram45_run0 :=
  box27031_15_gram45_run0_eq

def box27031_15_gram45 : Tree 12 := .close 4 0xa074a47171407194
private theorem box27031_15_gram45_checked : box27031_15_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram45_run (by decide +kernel)

private def box27031_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_15_gram46_run0 : Option (Grid 12) := box27031_15_gram46_run0Rows.map Grid.ofRows
private theorem box27031_15_gram46_run0_eq : (box27031_15_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_15_gram46_run0 := by decide +kernel

private theorem box27031_15_gram46_run : box27031_15_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_15_gram46_run0 :=
  box27031_15_gram46_run0_eq

def box27031_15_gram46 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_15_gram46_checked : box27031_15_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram46_run (by decide +kernel)

def box27031_15_gram44 : Tree 12 := .split 3 0x713073a07320 4 7 (-142265425513501) box27031_15_gram45 box27031_15_gram46
private theorem box27031_15_gram44_checked : box27031_15_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram44_run box27031_15_gram44_left_eq box27031_15_gram44_right_eq box27031_15_gram45_checked box27031_15_gram46_checked

def box27031_15_gram42 : Tree 12 := .split 8 0x4230213032a0a270a430a130a410a310 0 7 (97309804089540) box27031_15_gram43 box27031_15_gram44
private theorem box27031_15_gram42_checked : box27031_15_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram42_run box27031_15_gram42_left_eq box27031_15_gram42_right_eq box27031_15_gram43_checked box27031_15_gram44_checked

def box27031_15_gram40 : Tree 12 := .split 0 0x0 0 10 (-140173344574397) box27031_15_gram41 box27031_15_gram42
private theorem box27031_15_gram40_checked : box27031_15_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram40_run box27031_15_gram40_left_eq box27031_15_gram40_right_eq box27031_15_gram41_checked box27031_15_gram42_checked

def box27031_15_gram24 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram25 box27031_15_gram40
private theorem box27031_15_gram24_checked : box27031_15_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram24_run box27031_15_gram24_left_eq box27031_15_gram24_right_eq box27031_15_gram25_checked box27031_15_gram40_checked

def box27031_15_gram6 : Tree 12 := .split 0 0x0 0 7 (74831993377561) box27031_15_gram7 box27031_15_gram24
private theorem box27031_15_gram6_checked : box27031_15_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram6_run box27031_15_gram6_left_eq box27031_15_gram6_right_eq box27031_15_gram7_checked box27031_15_gram24_checked

def box27031_15_gram4 : Tree 12 := .split 1 0x7194 0 10 (-163348515599411) box27031_15_gram5 box27031_15_gram6
private theorem box27031_15_gram4_checked : box27031_15_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram4_run box27031_15_gram4_left_eq box27031_15_gram4_right_eq box27031_15_gram5_checked box27031_15_gram6_checked

private theorem box27031_15_gram47_run : box27031_15_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram3_right

private def box27031_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram3_right 0 0 0 10 (-163348515599411) false).map Grid.toRows)
private def box27031_15_gram47_left : Option (Grid 12) := box27031_15_gram47_leftRows.map Grid.ofRows
private theorem box27031_15_gram47_left_eq : splitChild? row27031Orientation.signs box27031_15_gram3_right 0 0 0 10 (-163348515599411) false = box27031_15_gram47_left := by decide +kernel

private def box27031_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram3_right 0 0 0 10 (-163348515599411) true).map Grid.toRows)
private def box27031_15_gram47_right : Option (Grid 12) := box27031_15_gram47_rightRows.map Grid.ofRows
private theorem box27031_15_gram47_right_eq : splitChild? row27031Orientation.signs box27031_15_gram3_right 0 0 0 10 (-163348515599411) true = box27031_15_gram47_right := by decide +kernel

private def box27031_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram47_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_15_gram48_run0 : Option (Grid 12) := box27031_15_gram48_run0Rows.map Grid.ofRows
private theorem box27031_15_gram48_run0_eq : (box27031_15_gram47_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_15_gram48_run0 := by decide +kernel

private theorem box27031_15_gram48_run : box27031_15_gram47_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_15_gram48_run0 :=
  box27031_15_gram48_run0_eq

def box27031_15_gram48 : Tree 12 := .close 1 0xa150
private theorem box27031_15_gram48_checked : box27031_15_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram48_run (by decide +kernel)

private def box27031_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram47_right.bind (run row27031Orientation.signs 4 0x73a0a341a130a410))).map Grid.toRows)
private def box27031_15_gram49_run0 : Option (Grid 12) := box27031_15_gram49_run0Rows.map Grid.ofRows
private theorem box27031_15_gram49_run0_eq : (box27031_15_gram47_right.bind (run row27031Orientation.signs 4 0x73a0a341a130a410)) = box27031_15_gram49_run0 := by decide +kernel

private theorem box27031_15_gram49_run : box27031_15_gram47_right.bind (run row27031Orientation.signs 4 0x73a0a341a130a410) = box27031_15_gram49_run0 :=
  box27031_15_gram49_run0_eq

private def box27031_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram49_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram49_left : Option (Grid 12) := box27031_15_gram49_leftRows.map Grid.ofRows
private theorem box27031_15_gram49_left_eq : splitChild? row27031Orientation.signs box27031_15_gram49_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram49_left := by decide +kernel

private def box27031_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram49_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram49_right : Option (Grid 12) := box27031_15_gram49_rightRows.map Grid.ofRows
private theorem box27031_15_gram49_right_eq : splitChild? row27031Orientation.signs box27031_15_gram49_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram49_right := by decide +kernel

private theorem box27031_15_gram50_run : box27031_15_gram49_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram49_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram49_left

private def box27031_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram49_left 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram50_left : Option (Grid 12) := box27031_15_gram50_leftRows.map Grid.ofRows
private theorem box27031_15_gram50_left_eq : splitChild? row27031Orientation.signs box27031_15_gram49_left 0 0 0 7 (74831993377561) false = box27031_15_gram50_left := by decide +kernel

private def box27031_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram49_left 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram50_right : Option (Grid 12) := box27031_15_gram50_rightRows.map Grid.ofRows
private theorem box27031_15_gram50_right_eq : splitChild? row27031Orientation.signs box27031_15_gram49_left 0 0 0 7 (74831993377561) true = box27031_15_gram50_right := by decide +kernel

private def box27031_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram50_left.bind (run row27031Orientation.signs 8 0xa47171407130734173a0a47071407120))).map Grid.toRows)
private def box27031_15_gram51_run0 : Option (Grid 12) := box27031_15_gram51_run0Rows.map Grid.ofRows
private theorem box27031_15_gram51_run0_eq : (box27031_15_gram50_left.bind (run row27031Orientation.signs 8 0xa47171407130734173a0a47071407120)) = box27031_15_gram51_run0 := by decide +kernel

private theorem box27031_15_gram51_run : box27031_15_gram50_left.bind (run row27031Orientation.signs 8 0xa47171407130734173a0a47071407120) = box27031_15_gram51_run0 :=
  box27031_15_gram51_run0_eq

def box27031_15_gram51 : Tree 12 := .close 8 0xa47171407130734173a0a47071407120
private theorem box27031_15_gram51_checked : box27031_15_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram51_run (by decide +kernel)

private def box27031_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram50_right.bind (run row27031Orientation.signs 6 0x423032a0a34042a7a470a270))).map Grid.toRows)
private def box27031_15_gram52_run0 : Option (Grid 12) := box27031_15_gram52_run0Rows.map Grid.ofRows
private theorem box27031_15_gram52_run0_eq : (box27031_15_gram50_right.bind (run row27031Orientation.signs 6 0x423032a0a34042a7a470a270)) = box27031_15_gram52_run0 := by decide +kernel

private theorem box27031_15_gram52_run : box27031_15_gram50_right.bind (run row27031Orientation.signs 6 0x423032a0a34042a7a470a270) = box27031_15_gram52_run0 :=
  box27031_15_gram52_run0_eq

private def box27031_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram52_run0 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram52_left : Option (Grid 12) := box27031_15_gram52_leftRows.map Grid.ofRows
private theorem box27031_15_gram52_left_eq : splitChild? row27031Orientation.signs box27031_15_gram52_run0 0 0 0 10 (-140173344574397) false = box27031_15_gram52_left := by decide +kernel

private def box27031_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram52_run0 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram52_right : Option (Grid 12) := box27031_15_gram52_rightRows.map Grid.ofRows
private theorem box27031_15_gram52_right_eq : splitChild? row27031Orientation.signs box27031_15_gram52_run0 0 0 0 10 (-140173344574397) true = box27031_15_gram52_right := by decide +kernel

private def box27031_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram52_left.bind (run row27031Orientation.signs 11 0x7042423132a02140a2304230213042a732a0a270a430))).map Grid.toRows)
private def box27031_15_gram53_run0 : Option (Grid 12) := box27031_15_gram53_run0Rows.map Grid.ofRows
private theorem box27031_15_gram53_run0_eq : (box27031_15_gram52_left.bind (run row27031Orientation.signs 11 0x7042423132a02140a2304230213042a732a0a270a430)) = box27031_15_gram53_run0 := by decide +kernel

private theorem box27031_15_gram53_run : box27031_15_gram52_left.bind (run row27031Orientation.signs 11 0x7042423132a02140a2304230213042a732a0a270a430) = box27031_15_gram53_run0 :=
  box27031_15_gram53_run0_eq

def box27031_15_gram53 : Tree 12 := .close 11 0x7042423132a02140a2304230213042a732a0a270a430
private theorem box27031_15_gram53_checked : box27031_15_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram53_run (by decide +kernel)

private def box27031_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram52_right.bind (run row27031Orientation.signs 9 0x432121404230213042a7214332a0a270a430))).map Grid.toRows)
private def box27031_15_gram54_run0 : Option (Grid 12) := box27031_15_gram54_run0Rows.map Grid.ofRows
private theorem box27031_15_gram54_run0_eq : (box27031_15_gram52_right.bind (run row27031Orientation.signs 9 0x432121404230213042a7214332a0a270a430)) = box27031_15_gram54_run0 := by decide +kernel

private theorem box27031_15_gram54_run : box27031_15_gram52_right.bind (run row27031Orientation.signs 9 0x432121404230213042a7214332a0a270a430) = box27031_15_gram54_run0 :=
  box27031_15_gram54_run0_eq

def box27031_15_gram54 : Tree 12 := .close 9 0x432121404230213042a7214332a0a270a430
private theorem box27031_15_gram54_checked : box27031_15_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram54_run (by decide +kernel)

def box27031_15_gram52 : Tree 12 := .split 6 0x423032a0a34042a7a470a270 0 10 (-140173344574397) box27031_15_gram53 box27031_15_gram54
private theorem box27031_15_gram52_checked : box27031_15_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram52_run box27031_15_gram52_left_eq box27031_15_gram52_right_eq box27031_15_gram53_checked box27031_15_gram54_checked

def box27031_15_gram50 : Tree 12 := .split 0 0x0 0 7 (74831993377561) box27031_15_gram51 box27031_15_gram52
private theorem box27031_15_gram50_checked : box27031_15_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram50_run box27031_15_gram50_left_eq box27031_15_gram50_right_eq box27031_15_gram51_checked box27031_15_gram52_checked

private def box27031_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram49_right.bind (run row27031Orientation.signs 12 0xa07474a1a47171407130734173a07130a3417341a4707140))).map Grid.toRows)
private def box27031_15_gram55_run0 : Option (Grid 12) := box27031_15_gram55_run0Rows.map Grid.ofRows
private theorem box27031_15_gram55_run0_eq : (box27031_15_gram49_right.bind (run row27031Orientation.signs 12 0xa07474a1a47171407130734173a07130a3417341a4707140)) = box27031_15_gram55_run0 := by decide +kernel

private theorem box27031_15_gram55_run : box27031_15_gram49_right.bind (run row27031Orientation.signs 12 0xa07474a1a47171407130734173a07130a3417341a4707140) = box27031_15_gram55_run0 :=
  box27031_15_gram55_run0_eq

def box27031_15_gram55 : Tree 12 := .close 12 0xa07474a1a47171407130734173a07130a3417341a4707140
private theorem box27031_15_gram55_checked : box27031_15_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram55_run (by decide +kernel)

def box27031_15_gram49 : Tree 12 := .split 4 0x73a0a341a130a410 4 7 (-74831993377562) box27031_15_gram50 box27031_15_gram55
private theorem box27031_15_gram49_checked : box27031_15_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram49_run box27031_15_gram49_left_eq box27031_15_gram49_right_eq box27031_15_gram50_checked box27031_15_gram55_checked

def box27031_15_gram47 : Tree 12 := .split 0 0x0 0 10 (-163348515599411) box27031_15_gram48 box27031_15_gram49
private theorem box27031_15_gram47_checked : box27031_15_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram47_run box27031_15_gram47_left_eq box27031_15_gram47_right_eq box27031_15_gram48_checked box27031_15_gram49_checked

def box27031_15_gram3 : Tree 12 := .split 1 0x7120 4 7 (-119787614801521) box27031_15_gram4 box27031_15_gram47
private theorem box27031_15_gram3_checked : box27031_15_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram3_run box27031_15_gram3_left_eq box27031_15_gram3_right_eq box27031_15_gram4_checked box27031_15_gram47_checked

private def box27031_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_15_gram56_run0 : Option (Grid 12) := box27031_15_gram56_run0Rows.map Grid.ofRows
private theorem box27031_15_gram56_run0_eq : (box27031_15_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_15_gram56_run0 := by decide +kernel

private theorem box27031_15_gram56_run : box27031_15_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_15_gram56_run0 :=
  box27031_15_gram56_run0_eq

private def box27031_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram56_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box27031_15_gram56_left : Option (Grid 12) := box27031_15_gram56_leftRows.map Grid.ofRows
private theorem box27031_15_gram56_left_eq : splitChild? row27031Orientation.signs box27031_15_gram56_run0 0 0 4 7 (-119787614801521) false = box27031_15_gram56_left := by decide +kernel

private def box27031_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram56_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box27031_15_gram56_right : Option (Grid 12) := box27031_15_gram56_rightRows.map Grid.ofRows
private theorem box27031_15_gram56_right_eq : splitChild? row27031Orientation.signs box27031_15_gram56_run0 0 0 4 7 (-119787614801521) true = box27031_15_gram56_right := by decide +kernel

private def box27031_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram56_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_15_gram57_run0 : Option (Grid 12) := box27031_15_gram57_run0Rows.map Grid.ofRows
private theorem box27031_15_gram57_run0_eq : (box27031_15_gram56_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_15_gram57_run0 := by decide +kernel

private theorem box27031_15_gram57_run : box27031_15_gram56_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_15_gram57_run0 :=
  box27031_15_gram57_run0_eq

private def box27031_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram57_run0 0 0 0 10 (-163348515599411) false).map Grid.toRows)
private def box27031_15_gram57_left : Option (Grid 12) := box27031_15_gram57_leftRows.map Grid.ofRows
private theorem box27031_15_gram57_left_eq : splitChild? row27031Orientation.signs box27031_15_gram57_run0 0 0 0 10 (-163348515599411) false = box27031_15_gram57_left := by decide +kernel

private def box27031_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram57_run0 0 0 0 10 (-163348515599411) true).map Grid.toRows)
private def box27031_15_gram57_right : Option (Grid 12) := box27031_15_gram57_rightRows.map Grid.ofRows
private theorem box27031_15_gram57_right_eq : splitChild? row27031Orientation.signs box27031_15_gram57_run0 0 0 0 10 (-163348515599411) true = box27031_15_gram57_right := by decide +kernel

private def box27031_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram57_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_15_gram58_run0 : Option (Grid 12) := box27031_15_gram58_run0Rows.map Grid.ofRows
private theorem box27031_15_gram58_run0_eq : (box27031_15_gram57_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_15_gram58_run0 := by decide +kernel

private theorem box27031_15_gram58_run : box27031_15_gram57_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_15_gram58_run0 :=
  box27031_15_gram58_run0_eq

def box27031_15_gram58 : Tree 12 := .close 1 0xa150
private theorem box27031_15_gram58_checked : box27031_15_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram58_run (by decide +kernel)

private theorem box27031_15_gram59_run : box27031_15_gram57_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram57_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram57_right

private def box27031_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram57_right 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27031_15_gram59_left : Option (Grid 12) := box27031_15_gram59_leftRows.map Grid.ofRows
private theorem box27031_15_gram59_left_eq : splitChild? row27031Orientation.signs box27031_15_gram57_right 0 0 0 7 (164743236225479) false = box27031_15_gram59_left := by decide +kernel

private def box27031_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram57_right 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27031_15_gram59_right : Option (Grid 12) := box27031_15_gram59_rightRows.map Grid.ofRows
private theorem box27031_15_gram59_right_eq : splitChild? row27031Orientation.signs box27031_15_gram57_right 0 0 0 7 (164743236225479) true = box27031_15_gram59_right := by decide +kernel

private theorem box27031_15_gram60_run : box27031_15_gram59_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram59_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram59_left

private def box27031_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram59_left 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram60_left : Option (Grid 12) := box27031_15_gram60_leftRows.map Grid.ofRows
private theorem box27031_15_gram60_left_eq : splitChild? row27031Orientation.signs box27031_15_gram59_left 0 0 4 7 (-164743236225480) false = box27031_15_gram60_left := by decide +kernel

private def box27031_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram59_left 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram60_right : Option (Grid 12) := box27031_15_gram60_rightRows.map Grid.ofRows
private theorem box27031_15_gram60_right_eq : splitChild? row27031Orientation.signs box27031_15_gram59_left 0 0 4 7 (-164743236225480) true = box27031_15_gram60_right := by decide +kernel

private def box27031_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram60_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_15_gram61_run0 : Option (Grid 12) := box27031_15_gram61_run0Rows.map Grid.ofRows
private theorem box27031_15_gram61_run0_eq : (box27031_15_gram60_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_15_gram61_run0 := by decide +kernel

private theorem box27031_15_gram61_run : box27031_15_gram60_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_15_gram61_run0 :=
  box27031_15_gram61_run0_eq

private def box27031_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram61_run0 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram61_left : Option (Grid 12) := box27031_15_gram61_leftRows.map Grid.ofRows
private theorem box27031_15_gram61_left_eq : splitChild? row27031Orientation.signs box27031_15_gram61_run0 0 0 0 10 (-140173344574397) false = box27031_15_gram61_left := by decide +kernel

private def box27031_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram61_run0 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram61_right : Option (Grid 12) := box27031_15_gram61_rightRows.map Grid.ofRows
private theorem box27031_15_gram61_right_eq : splitChild? row27031Orientation.signs box27031_15_gram61_run0 0 0 0 10 (-140173344574397) true = box27031_15_gram61_right := by decide +kernel

private def box27031_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram61_left.bind (run row27031Orientation.signs 6 0xa130a320a270a230a410a310))).map Grid.toRows)
private def box27031_15_gram62_run0 : Option (Grid 12) := box27031_15_gram62_run0Rows.map Grid.ofRows
private theorem box27031_15_gram62_run0_eq : (box27031_15_gram61_left.bind (run row27031Orientation.signs 6 0xa130a320a270a230a410a310)) = box27031_15_gram62_run0 := by decide +kernel

private theorem box27031_15_gram62_run : box27031_15_gram61_left.bind (run row27031Orientation.signs 6 0xa130a320a270a230a410a310) = box27031_15_gram62_run0 :=
  box27031_15_gram62_run0_eq

private def box27031_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram62_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram62_left : Option (Grid 12) := box27031_15_gram62_leftRows.map Grid.ofRows
private theorem box27031_15_gram62_left_eq : splitChild? row27031Orientation.signs box27031_15_gram62_run0 0 0 0 7 (142265425513499) false = box27031_15_gram62_left := by decide +kernel

private def box27031_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram62_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram62_right : Option (Grid 12) := box27031_15_gram62_rightRows.map Grid.ofRows
private theorem box27031_15_gram62_right_eq : splitChild? row27031Orientation.signs box27031_15_gram62_run0 0 0 0 7 (142265425513499) true = box27031_15_gram62_right := by decide +kernel

private def box27031_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram62_left.bind (run row27031Orientation.signs 25 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a0a430a130a320a270))).map Grid.toRows)
private def box27031_15_gram63_run0 : Option (Grid 12) := box27031_15_gram63_run0Rows.map Grid.ofRows
private theorem box27031_15_gram63_run0_eq : (box27031_15_gram62_left.bind (run row27031Orientation.signs 25 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a0a430a130a320a270)) = box27031_15_gram63_run0 := by decide +kernel

private theorem box27031_15_gram63_run : box27031_15_gram62_left.bind (run row27031Orientation.signs 25 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a0a430a130a320a270) = box27031_15_gram63_run0 :=
  box27031_15_gram63_run0_eq

def box27031_15_gram63 : Tree 12 := .close 25 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a0a430a130a320a270
private theorem box27031_15_gram63_checked : box27031_15_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram63_run (by decide +kernel)

private def box27031_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram62_right.bind (run row27031Orientation.signs 23 0x93419340914090439372907292a1a9719071934132a0a1302130a32091a4a971a43132a0a370a270734071407320))).map Grid.toRows)
private def box27031_15_gram64_run0 : Option (Grid 12) := box27031_15_gram64_run0Rows.map Grid.ofRows
private theorem box27031_15_gram64_run0_eq : (box27031_15_gram62_right.bind (run row27031Orientation.signs 23 0x93419340914090439372907292a1a9719071934132a0a1302130a32091a4a971a43132a0a370a270734071407320)) = box27031_15_gram64_run0 := by decide +kernel

private theorem box27031_15_gram64_run : box27031_15_gram62_right.bind (run row27031Orientation.signs 23 0x93419340914090439372907292a1a9719071934132a0a1302130a32091a4a971a43132a0a370a270734071407320) = box27031_15_gram64_run0 :=
  box27031_15_gram64_run0_eq

def box27031_15_gram64 : Tree 12 := .close 23 0x93419340914090439372907292a1a9719071934132a0a1302130a32091a4a971a43132a0a370a270734071407320
private theorem box27031_15_gram64_checked : box27031_15_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram64_run (by decide +kernel)

def box27031_15_gram62 : Tree 12 := .split 6 0xa130a320a270a230a410a310 0 7 (142265425513499) box27031_15_gram63 box27031_15_gram64
private theorem box27031_15_gram62_checked : box27031_15_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram62_run box27031_15_gram62_left_eq box27031_15_gram62_right_eq box27031_15_gram63_checked box27031_15_gram64_checked

private def box27031_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram61_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_15_gram65_run0 : Option (Grid 12) := box27031_15_gram65_run0Rows.map Grid.ofRows
private theorem box27031_15_gram65_run0_eq : (box27031_15_gram61_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_15_gram65_run0 := by decide +kernel

private theorem box27031_15_gram65_run : box27031_15_gram61_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_15_gram65_run0 :=
  box27031_15_gram65_run0_eq

private def box27031_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram65_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram65_left : Option (Grid 12) := box27031_15_gram65_leftRows.map Grid.ofRows
private theorem box27031_15_gram65_left_eq : splitChild? row27031Orientation.signs box27031_15_gram65_run0 0 0 0 7 (142265425513499) false = box27031_15_gram65_left := by decide +kernel

private def box27031_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram65_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram65_right : Option (Grid 12) := box27031_15_gram65_rightRows.map Grid.ofRows
private theorem box27031_15_gram65_right_eq : splitChild? row27031Orientation.signs box27031_15_gram65_run0 0 0 0 7 (142265425513499) true = box27031_15_gram65_right := by decide +kernel

private def box27031_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram65_left.bind (run row27031Orientation.signs 15 0x91a4a97191a4a971423132a0a430a1302130a320429732a0a370a2707140))).map Grid.toRows)
private def box27031_15_gram66_run0 : Option (Grid 12) := box27031_15_gram66_run0Rows.map Grid.ofRows
private theorem box27031_15_gram66_run0_eq : (box27031_15_gram65_left.bind (run row27031Orientation.signs 15 0x91a4a97191a4a971423132a0a430a1302130a320429732a0a370a2707140)) = box27031_15_gram66_run0 := by decide +kernel

private theorem box27031_15_gram66_run : box27031_15_gram65_left.bind (run row27031Orientation.signs 15 0x91a4a97191a4a971423132a0a430a1302130a320429732a0a370a2707140) = box27031_15_gram66_run0 :=
  box27031_15_gram66_run0_eq

private def box27031_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram66_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram66_left : Option (Grid 12) := box27031_15_gram66_leftRows.map Grid.ofRows
private theorem box27031_15_gram66_left_eq : splitChild? row27031Orientation.signs box27031_15_gram66_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram66_left := by decide +kernel

private def box27031_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram66_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram66_right : Option (Grid 12) := box27031_15_gram66_rightRows.map Grid.ofRows
private theorem box27031_15_gram66_right_eq : splitChild? row27031Orientation.signs box27031_15_gram66_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram66_right := by decide +kernel

private def box27031_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram66_left.bind (run row27031Orientation.signs 14 0x93419170934090439372907292a1a971907193417194917473407140))).map Grid.toRows)
private def box27031_15_gram67_run0 : Option (Grid 12) := box27031_15_gram67_run0Rows.map Grid.ofRows
private theorem box27031_15_gram67_run0_eq : (box27031_15_gram66_left.bind (run row27031Orientation.signs 14 0x93419170934090439372907292a1a971907193417194917473407140)) = box27031_15_gram67_run0 := by decide +kernel

private theorem box27031_15_gram67_run : box27031_15_gram66_left.bind (run row27031Orientation.signs 14 0x93419170934090439372907292a1a971907193417194917473407140) = box27031_15_gram67_run0 :=
  box27031_15_gram67_run0_eq

def box27031_15_gram67 : Tree 12 := .close 14 0x93419170934090439372907292a1a971907193417194917473407140
private theorem box27031_15_gram67_checked : box27031_15_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram67_run (by decide +kernel)

private def box27031_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram66_right.bind (run row27031Orientation.signs 11 0x214042104297214392a132404297917492a1a9717140))).map Grid.toRows)
private def box27031_15_gram68_run0 : Option (Grid 12) := box27031_15_gram68_run0Rows.map Grid.ofRows
private theorem box27031_15_gram68_run0_eq : (box27031_15_gram66_right.bind (run row27031Orientation.signs 11 0x214042104297214392a132404297917492a1a9717140)) = box27031_15_gram68_run0 := by decide +kernel

private theorem box27031_15_gram68_run : box27031_15_gram66_right.bind (run row27031Orientation.signs 11 0x214042104297214392a132404297917492a1a9717140) = box27031_15_gram68_run0 :=
  box27031_15_gram68_run0_eq

def box27031_15_gram68 : Tree 12 := .close 11 0x214042104297214392a132404297917492a1a9717140
private theorem box27031_15_gram68_checked : box27031_15_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram68_run (by decide +kernel)

def box27031_15_gram66 : Tree 12 := .split 15 0x91a4a97191a4a971423132a0a430a1302130a320429732a0a370a2707140 4 7 (-187221046937460) box27031_15_gram67 box27031_15_gram68
private theorem box27031_15_gram66_checked : box27031_15_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram66_run box27031_15_gram66_left_eq box27031_15_gram66_right_eq box27031_15_gram67_checked box27031_15_gram68_checked

private def box27031_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram65_right.bind (run row27031Orientation.signs 21 0x93419340914090439372907292a19071934191a4a97132a0a430a13071302130a320a270327073407320))).map Grid.toRows)
private def box27031_15_gram69_run0 : Option (Grid 12) := box27031_15_gram69_run0Rows.map Grid.ofRows
private theorem box27031_15_gram69_run0_eq : (box27031_15_gram65_right.bind (run row27031Orientation.signs 21 0x93419340914090439372907292a19071934191a4a97132a0a430a13071302130a320a270327073407320)) = box27031_15_gram69_run0 := by decide +kernel

private theorem box27031_15_gram69_run : box27031_15_gram65_right.bind (run row27031Orientation.signs 21 0x93419340914090439372907292a19071934191a4a97132a0a430a13071302130a320a270327073407320) = box27031_15_gram69_run0 :=
  box27031_15_gram69_run0_eq

def box27031_15_gram69 : Tree 12 := .close 21 0x93419340914090439372907292a19071934191a4a97132a0a430a13071302130a320a270327073407320
private theorem box27031_15_gram69_checked : box27031_15_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram69_run (by decide +kernel)

def box27031_15_gram65 : Tree 12 := .split 1 0xa340 0 7 (142265425513499) box27031_15_gram66 box27031_15_gram69
private theorem box27031_15_gram65_checked : box27031_15_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram65_run box27031_15_gram65_left_eq box27031_15_gram65_right_eq box27031_15_gram66_checked box27031_15_gram69_checked

def box27031_15_gram61 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-140173344574397) box27031_15_gram62 box27031_15_gram65
private theorem box27031_15_gram61_checked : box27031_15_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram61_run box27031_15_gram61_left_eq box27031_15_gram61_right_eq box27031_15_gram62_checked box27031_15_gram65_checked

private theorem box27031_15_gram70_run : box27031_15_gram60_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram60_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram60_right

private def box27031_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram60_right 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram70_left : Option (Grid 12) := box27031_15_gram70_leftRows.map Grid.ofRows
private theorem box27031_15_gram70_left_eq : splitChild? row27031Orientation.signs box27031_15_gram60_right 0 0 0 10 (-140173344574397) false = box27031_15_gram70_left := by decide +kernel

private def box27031_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram60_right 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram70_right : Option (Grid 12) := box27031_15_gram70_rightRows.map Grid.ofRows
private theorem box27031_15_gram70_right_eq : splitChild? row27031Orientation.signs box27031_15_gram60_right 0 0 0 10 (-140173344574397) true = box27031_15_gram70_right := by decide +kernel

private def box27031_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram70_left.bind (run row27031Orientation.signs 11 0x423132a0a43042302130a32032a0a270a230a410a310))).map Grid.toRows)
private def box27031_15_gram71_run0 : Option (Grid 12) := box27031_15_gram71_run0Rows.map Grid.ofRows
private theorem box27031_15_gram71_run0_eq : (box27031_15_gram70_left.bind (run row27031Orientation.signs 11 0x423132a0a43042302130a32032a0a270a230a410a310)) = box27031_15_gram71_run0 := by decide +kernel

private theorem box27031_15_gram71_run : box27031_15_gram70_left.bind (run row27031Orientation.signs 11 0x423132a0a43042302130a32032a0a270a230a410a310) = box27031_15_gram71_run0 :=
  box27031_15_gram71_run0_eq

private def box27031_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram71_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram71_left : Option (Grid 12) := box27031_15_gram71_leftRows.map Grid.ofRows
private theorem box27031_15_gram71_left_eq : splitChild? row27031Orientation.signs box27031_15_gram71_run0 0 0 0 7 (142265425513499) false = box27031_15_gram71_left := by decide +kernel

private def box27031_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram71_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram71_right : Option (Grid 12) := box27031_15_gram71_rightRows.map Grid.ofRows
private theorem box27031_15_gram71_right_eq : splitChild? row27031Orientation.signs box27031_15_gram71_run0 0 0 0 7 (142265425513499) true = box27031_15_gram71_right := by decide +kernel

private def box27031_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram71_left.bind (run row27031Orientation.signs 3 0x42a7a4704270))).map Grid.toRows)
private def box27031_15_gram72_run0 : Option (Grid 12) := box27031_15_gram72_run0Rows.map Grid.ofRows
private theorem box27031_15_gram72_run0_eq : (box27031_15_gram71_left.bind (run row27031Orientation.signs 3 0x42a7a4704270)) = box27031_15_gram72_run0 := by decide +kernel

private theorem box27031_15_gram72_run : box27031_15_gram71_left.bind (run row27031Orientation.signs 3 0x42a7a4704270) = box27031_15_gram72_run0 :=
  box27031_15_gram72_run0_eq

def box27031_15_gram72 : Tree 12 := .close 3 0x42a7a4704270
private theorem box27031_15_gram72_checked : box27031_15_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram72_run (by decide +kernel)

private def box27031_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram71_right.bind (run row27031Orientation.signs 21 0x2140429792a492a1a971423121a0a430a1302130a32042a79174713273a032a0a370a270714021307320))).map Grid.toRows)
private def box27031_15_gram73_run0 : Option (Grid 12) := box27031_15_gram73_run0Rows.map Grid.ofRows
private theorem box27031_15_gram73_run0_eq : (box27031_15_gram71_right.bind (run row27031Orientation.signs 21 0x2140429792a492a1a971423121a0a430a1302130a32042a79174713273a032a0a370a270714021307320)) = box27031_15_gram73_run0 := by decide +kernel

private theorem box27031_15_gram73_run : box27031_15_gram71_right.bind (run row27031Orientation.signs 21 0x2140429792a492a1a971423121a0a430a1302130a32042a79174713273a032a0a370a270714021307320) = box27031_15_gram73_run0 :=
  box27031_15_gram73_run0_eq

def box27031_15_gram73 : Tree 12 := .close 21 0x2140429792a492a1a971423121a0a430a1302130a32042a79174713273a032a0a370a270714021307320
private theorem box27031_15_gram73_checked : box27031_15_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram73_run (by decide +kernel)

def box27031_15_gram71 : Tree 12 := .split 11 0x423132a0a43042302130a32032a0a270a230a410a310 0 7 (142265425513499) box27031_15_gram72 box27031_15_gram73
private theorem box27031_15_gram71_checked : box27031_15_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram71_run box27031_15_gram71_left_eq box27031_15_gram71_right_eq box27031_15_gram72_checked box27031_15_gram73_checked

private def box27031_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram70_right.bind (run row27031Orientation.signs 4 0x423032a0a410a310))).map Grid.toRows)
private def box27031_15_gram74_run0 : Option (Grid 12) := box27031_15_gram74_run0Rows.map Grid.ofRows
private theorem box27031_15_gram74_run0_eq : (box27031_15_gram70_right.bind (run row27031Orientation.signs 4 0x423032a0a410a310)) = box27031_15_gram74_run0 := by decide +kernel

private theorem box27031_15_gram74_run : box27031_15_gram70_right.bind (run row27031Orientation.signs 4 0x423032a0a410a310) = box27031_15_gram74_run0 :=
  box27031_15_gram74_run0_eq

private def box27031_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram74_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram74_left : Option (Grid 12) := box27031_15_gram74_leftRows.map Grid.ofRows
private theorem box27031_15_gram74_left_eq : splitChild? row27031Orientation.signs box27031_15_gram74_run0 0 0 0 7 (142265425513499) false = box27031_15_gram74_left := by decide +kernel

private def box27031_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram74_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram74_right : Option (Grid 12) := box27031_15_gram74_rightRows.map Grid.ofRows
private theorem box27031_15_gram74_right_eq : splitChild? row27031Orientation.signs box27031_15_gram74_run0 0 0 0 7 (142265425513499) true = box27031_15_gram74_right := by decide +kernel

private def box27031_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram74_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram75_run0 : Option (Grid 12) := box27031_15_gram75_run0Rows.map Grid.ofRows
private theorem box27031_15_gram75_run0_eq : (box27031_15_gram74_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram75_run0 := by decide +kernel

private theorem box27031_15_gram75_run : box27031_15_gram74_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram75_run0 :=
  box27031_15_gram75_run0_eq

private def box27031_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram75_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram75_left : Option (Grid 12) := box27031_15_gram75_leftRows.map Grid.ofRows
private theorem box27031_15_gram75_left_eq : splitChild? row27031Orientation.signs box27031_15_gram75_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram75_left := by decide +kernel

private def box27031_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram75_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram75_right : Option (Grid 12) := box27031_15_gram75_rightRows.map Grid.ofRows
private theorem box27031_15_gram75_right_eq : splitChild? row27031Orientation.signs box27031_15_gram75_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram75_right := by decide +kernel

private def box27031_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram75_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140))).map Grid.toRows)
private def box27031_15_gram76_run0 : Option (Grid 12) := box27031_15_gram76_run0Rows.map Grid.ofRows
private theorem box27031_15_gram76_run0_eq : (box27031_15_gram75_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140)) = box27031_15_gram76_run0 := by decide +kernel

private theorem box27031_15_gram76_run : box27031_15_gram75_left.bind (run row27031Orientation.signs 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140) = box27031_15_gram76_run0 :=
  box27031_15_gram76_run0_eq

def box27031_15_gram76 : Tree 12 := .close 16 0xa094a9749074907292a1a971a470a430a13071302130917432a0a37073407140
private theorem box27031_15_gram76_checked : box27031_15_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram76_run (by decide +kernel)

private def box27031_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_15_gram77_run0 : Option (Grid 12) := box27031_15_gram77_run0Rows.map Grid.ofRows
private theorem box27031_15_gram77_run0_eq : (box27031_15_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_15_gram77_run0 := by decide +kernel

private theorem box27031_15_gram77_run : box27031_15_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_15_gram77_run0 :=
  box27031_15_gram77_run0_eq

def box27031_15_gram77 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_15_gram77_checked : box27031_15_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram77_run (by decide +kernel)

def box27031_15_gram75 : Tree 12 := .split 1 0xa270 4 7 (-142265425513501) box27031_15_gram76 box27031_15_gram77
private theorem box27031_15_gram75_checked : box27031_15_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram75_run box27031_15_gram75_left_eq box27031_15_gram75_right_eq box27031_15_gram76_checked box27031_15_gram77_checked

private def box27031_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram74_right.bind (run row27031Orientation.signs 12 0x2130423132a0a1302130a320917432a0a370a27071407320))).map Grid.toRows)
private def box27031_15_gram78_run0 : Option (Grid 12) := box27031_15_gram78_run0Rows.map Grid.ofRows
private theorem box27031_15_gram78_run0_eq : (box27031_15_gram74_right.bind (run row27031Orientation.signs 12 0x2130423132a0a1302130a320917432a0a370a27071407320)) = box27031_15_gram78_run0 := by decide +kernel

private theorem box27031_15_gram78_run : box27031_15_gram74_right.bind (run row27031Orientation.signs 12 0x2130423132a0a1302130a320917432a0a370a27071407320) = box27031_15_gram78_run0 :=
  box27031_15_gram78_run0_eq

private def box27031_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram78_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram78_left : Option (Grid 12) := box27031_15_gram78_leftRows.map Grid.ofRows
private theorem box27031_15_gram78_left_eq : splitChild? row27031Orientation.signs box27031_15_gram78_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram78_left := by decide +kernel

private def box27031_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram78_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram78_right : Option (Grid 12) := box27031_15_gram78_rightRows.map Grid.ofRows
private theorem box27031_15_gram78_right_eq : splitChild? row27031Orientation.signs box27031_15_gram78_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram78_right := by decide +kernel

private def box27031_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram78_left.bind (run row27031Orientation.signs 8 0x7240429792a1a9717194917442707140))).map Grid.toRows)
private def box27031_15_gram79_run0 : Option (Grid 12) := box27031_15_gram79_run0Rows.map Grid.ofRows
private theorem box27031_15_gram79_run0_eq : (box27031_15_gram78_left.bind (run row27031Orientation.signs 8 0x7240429792a1a9717194917442707140)) = box27031_15_gram79_run0 := by decide +kernel

private theorem box27031_15_gram79_run : box27031_15_gram78_left.bind (run row27031Orientation.signs 8 0x7240429792a1a9717194917442707140) = box27031_15_gram79_run0 :=
  box27031_15_gram79_run0_eq

def box27031_15_gram79 : Tree 12 := .close 8 0x7240429792a1a9717194917442707140
private theorem box27031_15_gram79_checked : box27031_15_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram79_run (by decide +kernel)

private def box27031_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram78_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140))).map Grid.toRows)
private def box27031_15_gram80_run0 : Option (Grid 12) := box27031_15_gram80_run0Rows.map Grid.ofRows
private theorem box27031_15_gram80_run0_eq : (box27031_15_gram78_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140)) = box27031_15_gram80_run0 := by decide +kernel

private theorem box27031_15_gram80_run : box27031_15_gram78_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140) = box27031_15_gram80_run0 :=
  box27031_15_gram80_run0_eq

def box27031_15_gram80 : Tree 12 := .close 6 0x7420429792a1a97142707140
private theorem box27031_15_gram80_checked : box27031_15_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram80_run (by decide +kernel)

def box27031_15_gram78 : Tree 12 := .split 12 0x2130423132a0a1302130a320917432a0a370a27071407320 4 7 (-142265425513501) box27031_15_gram79 box27031_15_gram80
private theorem box27031_15_gram78_checked : box27031_15_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram78_run box27031_15_gram78_left_eq box27031_15_gram78_right_eq box27031_15_gram79_checked box27031_15_gram80_checked

def box27031_15_gram74 : Tree 12 := .split 4 0x423032a0a410a310 0 7 (142265425513499) box27031_15_gram75 box27031_15_gram78
private theorem box27031_15_gram74_checked : box27031_15_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram74_run box27031_15_gram74_left_eq box27031_15_gram74_right_eq box27031_15_gram75_checked box27031_15_gram78_checked

def box27031_15_gram70 : Tree 12 := .split 0 0x0 0 10 (-140173344574397) box27031_15_gram71 box27031_15_gram74
private theorem box27031_15_gram70_checked : box27031_15_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram70_run box27031_15_gram70_left_eq box27031_15_gram70_right_eq box27031_15_gram71_checked box27031_15_gram74_checked

def box27031_15_gram60 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram61 box27031_15_gram70
private theorem box27031_15_gram60_checked : box27031_15_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram60_run box27031_15_gram60_left_eq box27031_15_gram60_right_eq box27031_15_gram61_checked box27031_15_gram70_checked

private def box27031_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram59_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_15_gram81_run0 : Option (Grid 12) := box27031_15_gram81_run0Rows.map Grid.ofRows
private theorem box27031_15_gram81_run0_eq : (box27031_15_gram59_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_15_gram81_run0 := by decide +kernel

private theorem box27031_15_gram81_run : box27031_15_gram59_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_15_gram81_run0 :=
  box27031_15_gram81_run0_eq

private def box27031_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram81_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram81_left : Option (Grid 12) := box27031_15_gram81_leftRows.map Grid.ofRows
private theorem box27031_15_gram81_left_eq : splitChild? row27031Orientation.signs box27031_15_gram81_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram81_left := by decide +kernel

private def box27031_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram81_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram81_right : Option (Grid 12) := box27031_15_gram81_rightRows.map Grid.ofRows
private theorem box27031_15_gram81_right_eq : splitChild? row27031Orientation.signs box27031_15_gram81_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram81_right := by decide +kernel

private def box27031_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram81_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_15_gram82_run0 : Option (Grid 12) := box27031_15_gram82_run0Rows.map Grid.ofRows
private theorem box27031_15_gram82_run0_eq : (box27031_15_gram81_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_15_gram82_run0 := by decide +kernel

private theorem box27031_15_gram82_run : box27031_15_gram81_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_15_gram82_run0 :=
  box27031_15_gram82_run0_eq

def box27031_15_gram82 : Tree 12 := .close 1 0x7043
private theorem box27031_15_gram82_checked : box27031_15_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram82_run (by decide +kernel)

private theorem box27031_15_gram83_run : box27031_15_gram81_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram81_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram81_right

private def box27031_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram81_right 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram83_left : Option (Grid 12) := box27031_15_gram83_leftRows.map Grid.ofRows
private theorem box27031_15_gram83_left_eq : splitChild? row27031Orientation.signs box27031_15_gram81_right 0 0 0 10 (-140173344574397) false = box27031_15_gram83_left := by decide +kernel

private def box27031_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram81_right 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram83_right : Option (Grid 12) := box27031_15_gram83_rightRows.map Grid.ofRows
private theorem box27031_15_gram83_right_eq : splitChild? row27031Orientation.signs box27031_15_gram81_right 0 0 0 10 (-140173344574397) true = box27031_15_gram83_right := by decide +kernel

private def box27031_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram83_left.bind (run row27031Orientation.signs 22 0x21404210429792a1423121a0a1302130421091a4a974a273a37273a032a0a430a230a130a320a270a410a310))).map Grid.toRows)
private def box27031_15_gram84_run0 : Option (Grid 12) := box27031_15_gram84_run0Rows.map Grid.ofRows
private theorem box27031_15_gram84_run0_eq : (box27031_15_gram83_left.bind (run row27031Orientation.signs 22 0x21404210429792a1423121a0a1302130421091a4a974a273a37273a032a0a430a230a130a320a270a410a310)) = box27031_15_gram84_run0 := by decide +kernel

private theorem box27031_15_gram84_run : box27031_15_gram83_left.bind (run row27031Orientation.signs 22 0x21404210429792a1423121a0a1302130421091a4a974a273a37273a032a0a430a230a130a320a270a410a310) = box27031_15_gram84_run0 :=
  box27031_15_gram84_run0_eq

def box27031_15_gram84 : Tree 12 := .close 22 0x21404210429792a1423121a0a1302130421091a4a974a273a37273a032a0a430a230a130a320a270a410a310
private theorem box27031_15_gram84_checked : box27031_15_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram84_run (by decide +kernel)

private def box27031_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310))).map Grid.toRows)
private def box27031_15_gram85_run0 : Option (Grid 12) := box27031_15_gram85_run0Rows.map Grid.ofRows
private theorem box27031_15_gram85_run0_eq : (box27031_15_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310)) = box27031_15_gram85_run0 := by decide +kernel

private theorem box27031_15_gram85_run : box27031_15_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310) = box27031_15_gram85_run0 :=
  box27031_15_gram85_run0_eq

private def box27031_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram85_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram85_left : Option (Grid 12) := box27031_15_gram85_leftRows.map Grid.ofRows
private theorem box27031_15_gram85_left_eq : splitChild? row27031Orientation.signs box27031_15_gram85_run0 0 0 0 7 (187221046937459) false = box27031_15_gram85_left := by decide +kernel

private def box27031_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram85_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram85_right : Option (Grid 12) := box27031_15_gram85_rightRows.map Grid.ofRows
private theorem box27031_15_gram85_right_eq : splitChild? row27031Orientation.signs box27031_15_gram85_run0 0 0 0 7 (187221046937459) true = box27031_15_gram85_right := by decide +kernel

private def box27031_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram85_left.bind (run row27031Orientation.signs 13 0x423142a032a021a0a430a1302130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_15_gram86_run0 : Option (Grid 12) := box27031_15_gram86_run0Rows.map Grid.ofRows
private theorem box27031_15_gram86_run0_eq : (box27031_15_gram85_left.bind (run row27031Orientation.signs 13 0x423142a032a021a0a430a1302130a320917432a0a370a2707140)) = box27031_15_gram86_run0 := by decide +kernel

private theorem box27031_15_gram86_run : box27031_15_gram85_left.bind (run row27031Orientation.signs 13 0x423142a032a021a0a430a1302130a320917432a0a370a2707140) = box27031_15_gram86_run0 :=
  box27031_15_gram86_run0_eq

private def box27031_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram86_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram86_left : Option (Grid 12) := box27031_15_gram86_leftRows.map Grid.ofRows
private theorem box27031_15_gram86_left_eq : splitChild? row27031Orientation.signs box27031_15_gram86_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram86_left := by decide +kernel

private def box27031_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram86_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram86_right : Option (Grid 12) := box27031_15_gram86_rightRows.map Grid.ofRows
private theorem box27031_15_gram86_right_eq : splitChild? row27031Orientation.signs box27031_15_gram86_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram86_right := by decide +kernel

private def box27031_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram86_left.bind (run row27031Orientation.signs 12 0x42104297219792a49174a97142977194917492a1a9717140))).map Grid.toRows)
private def box27031_15_gram87_run0 : Option (Grid 12) := box27031_15_gram87_run0Rows.map Grid.ofRows
private theorem box27031_15_gram87_run0_eq : (box27031_15_gram86_left.bind (run row27031Orientation.signs 12 0x42104297219792a49174a97142977194917492a1a9717140)) = box27031_15_gram87_run0 := by decide +kernel

private theorem box27031_15_gram87_run : box27031_15_gram86_left.bind (run row27031Orientation.signs 12 0x42104297219792a49174a97142977194917492a1a9717140) = box27031_15_gram87_run0 :=
  box27031_15_gram87_run0_eq

def box27031_15_gram87 : Tree 12 := .close 12 0x42104297219792a49174a97142977194917492a1a9717140
private theorem box27031_15_gram87_checked : box27031_15_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram86_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram87_run (by decide +kernel)

private def box27031_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram86_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97491744270))).map Grid.toRows)
private def box27031_15_gram88_run0 : Option (Grid 12) := box27031_15_gram88_run0Rows.map Grid.ofRows
private theorem box27031_15_gram88_run0_eq : (box27031_15_gram86_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97491744270)) = box27031_15_gram88_run0 := by decide +kernel

private theorem box27031_15_gram88_run : box27031_15_gram86_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97491744270) = box27031_15_gram88_run0 :=
  box27031_15_gram88_run0_eq

def box27031_15_gram88 : Tree 12 := .close 6 0x7420429792a1a97491744270
private theorem box27031_15_gram88_checked : box27031_15_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram88_run (by decide +kernel)

def box27031_15_gram86 : Tree 12 := .split 13 0x423142a032a021a0a430a1302130a320917432a0a370a2707140 4 7 (-142265425513501) box27031_15_gram87 box27031_15_gram88
private theorem box27031_15_gram86_checked : box27031_15_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram86_run box27031_15_gram86_left_eq box27031_15_gram86_right_eq box27031_15_gram87_checked box27031_15_gram88_checked

private def box27031_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram85_right.bind (run row27031Orientation.signs 28 0x4210429792a4a9742143743242313240a430a4204210429792a1a97142317430a1302130a3204210917432a021a0a370a270734071307320))).map Grid.toRows)
private def box27031_15_gram89_run0 : Option (Grid 12) := box27031_15_gram89_run0Rows.map Grid.ofRows
private theorem box27031_15_gram89_run0_eq : (box27031_15_gram85_right.bind (run row27031Orientation.signs 28 0x4210429792a4a9742143743242313240a430a4204210429792a1a97142317430a1302130a3204210917432a021a0a370a270734071307320)) = box27031_15_gram89_run0 := by decide +kernel

private theorem box27031_15_gram89_run : box27031_15_gram85_right.bind (run row27031Orientation.signs 28 0x4210429792a4a9742143743242313240a430a4204210429792a1a97142317430a1302130a3204210917432a021a0a370a270734071307320) = box27031_15_gram89_run0 :=
  box27031_15_gram89_run0_eq

def box27031_15_gram89 : Tree 12 := .close 28 0x4210429792a4a9742143743242313240a430a4204210429792a1a97142317430a1302130a3204210917432a021a0a370a270734071307320
private theorem box27031_15_gram89_checked : box27031_15_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram89_run (by decide +kernel)

def box27031_15_gram85 : Tree 12 := .split 4 0x213032a0a410a310 0 7 (187221046937459) box27031_15_gram86 box27031_15_gram89
private theorem box27031_15_gram85_checked : box27031_15_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram85_run box27031_15_gram85_left_eq box27031_15_gram85_right_eq box27031_15_gram86_checked box27031_15_gram89_checked

def box27031_15_gram83 : Tree 12 := .split 0 0x0 0 10 (-140173344574397) box27031_15_gram84 box27031_15_gram85
private theorem box27031_15_gram83_checked : box27031_15_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram83_run box27031_15_gram83_left_eq box27031_15_gram83_right_eq box27031_15_gram84_checked box27031_15_gram85_checked

def box27031_15_gram81 : Tree 12 := .split 1 0x7320 4 7 (-164743236225480) box27031_15_gram82 box27031_15_gram83
private theorem box27031_15_gram81_checked : box27031_15_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram81_run box27031_15_gram81_left_eq box27031_15_gram81_right_eq box27031_15_gram82_checked box27031_15_gram83_checked

def box27031_15_gram59 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box27031_15_gram60 box27031_15_gram81
private theorem box27031_15_gram59_checked : box27031_15_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram59_run box27031_15_gram59_left_eq box27031_15_gram59_right_eq box27031_15_gram60_checked box27031_15_gram81_checked

def box27031_15_gram57 : Tree 12 := .split 1 0x7194 0 10 (-163348515599411) box27031_15_gram58 box27031_15_gram59
private theorem box27031_15_gram57_checked : box27031_15_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram57_run box27031_15_gram57_left_eq box27031_15_gram57_right_eq box27031_15_gram58_checked box27031_15_gram59_checked

private theorem box27031_15_gram90_run : box27031_15_gram56_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram56_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram56_right

private def box27031_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram56_right 0 0 0 10 (-163348515599411) false).map Grid.toRows)
private def box27031_15_gram90_left : Option (Grid 12) := box27031_15_gram90_leftRows.map Grid.ofRows
private theorem box27031_15_gram90_left_eq : splitChild? row27031Orientation.signs box27031_15_gram56_right 0 0 0 10 (-163348515599411) false = box27031_15_gram90_left := by decide +kernel

private def box27031_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram56_right 0 0 0 10 (-163348515599411) true).map Grid.toRows)
private def box27031_15_gram90_right : Option (Grid 12) := box27031_15_gram90_rightRows.map Grid.ofRows
private theorem box27031_15_gram90_right_eq : splitChild? row27031Orientation.signs box27031_15_gram56_right 0 0 0 10 (-163348515599411) true = box27031_15_gram90_right := by decide +kernel

private def box27031_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram90_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_15_gram91_run0 : Option (Grid 12) := box27031_15_gram91_run0Rows.map Grid.ofRows
private theorem box27031_15_gram91_run0_eq : (box27031_15_gram90_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_15_gram91_run0 := by decide +kernel

private theorem box27031_15_gram91_run : box27031_15_gram90_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_15_gram91_run0 :=
  box27031_15_gram91_run0_eq

def box27031_15_gram91 : Tree 12 := .close 1 0xa150
private theorem box27031_15_gram91_checked : box27031_15_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram91_run (by decide +kernel)

private def box27031_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram90_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_15_gram92_run0 : Option (Grid 12) := box27031_15_gram92_run0Rows.map Grid.ofRows
private theorem box27031_15_gram92_run0_eq : (box27031_15_gram90_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_15_gram92_run0 := by decide +kernel

private theorem box27031_15_gram92_run : box27031_15_gram90_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_15_gram92_run0 :=
  box27031_15_gram92_run0_eq

private def box27031_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram92_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27031_15_gram92_left : Option (Grid 12) := box27031_15_gram92_leftRows.map Grid.ofRows
private theorem box27031_15_gram92_left_eq : splitChild? row27031Orientation.signs box27031_15_gram92_run0 0 0 0 7 (164743236225479) false = box27031_15_gram92_left := by decide +kernel

private def box27031_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram92_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27031_15_gram92_right : Option (Grid 12) := box27031_15_gram92_rightRows.map Grid.ofRows
private theorem box27031_15_gram92_right_eq : splitChild? row27031Orientation.signs box27031_15_gram92_run0 0 0 0 7 (164743236225479) true = box27031_15_gram92_right := by decide +kernel

private def box27031_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_15_gram93_run0 : Option (Grid 12) := box27031_15_gram93_run0Rows.map Grid.ofRows
private theorem box27031_15_gram93_run0_eq : (box27031_15_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_15_gram93_run0 := by decide +kernel

private theorem box27031_15_gram93_run : box27031_15_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_15_gram93_run0 :=
  box27031_15_gram93_run0_eq

private def box27031_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram93_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram93_left : Option (Grid 12) := box27031_15_gram93_leftRows.map Grid.ofRows
private theorem box27031_15_gram93_left_eq : splitChild? row27031Orientation.signs box27031_15_gram93_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram93_left := by decide +kernel

private def box27031_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram93_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram93_right : Option (Grid 12) := box27031_15_gram93_rightRows.map Grid.ofRows
private theorem box27031_15_gram93_right_eq : splitChild? row27031Orientation.signs box27031_15_gram93_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram93_right := by decide +kernel

private theorem box27031_15_gram94_run : box27031_15_gram93_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram93_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram93_left

private def box27031_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram93_left 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram94_left : Option (Grid 12) := box27031_15_gram94_leftRows.map Grid.ofRows
private theorem box27031_15_gram94_left_eq : splitChild? row27031Orientation.signs box27031_15_gram93_left 0 0 0 10 (-140173344574397) false = box27031_15_gram94_left := by decide +kernel

private def box27031_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram93_left 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram94_right : Option (Grid 12) := box27031_15_gram94_rightRows.map Grid.ofRows
private theorem box27031_15_gram94_right_eq : splitChild? row27031Orientation.signs box27031_15_gram93_left 0 0 0 10 (-140173344574397) true = box27031_15_gram94_right := by decide +kernel

private def box27031_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310))).map Grid.toRows)
private def box27031_15_gram95_run0 : Option (Grid 12) := box27031_15_gram95_run0Rows.map Grid.ofRows
private theorem box27031_15_gram95_run0_eq : (box27031_15_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310)) = box27031_15_gram95_run0 := by decide +kernel

private theorem box27031_15_gram95_run : box27031_15_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310) = box27031_15_gram95_run0 :=
  box27031_15_gram95_run0_eq

def box27031_15_gram95 : Tree 12 := .close 11 0x432132a0427042302130a32042a732a0a470a230a310
private theorem box27031_15_gram95_checked : box27031_15_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram95_run (by decide +kernel)

private def box27031_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram94_right.bind (run row27031Orientation.signs 12 0x40727042423132a0a3404230213042a732a0a470a270a310))).map Grid.toRows)
private def box27031_15_gram96_run0 : Option (Grid 12) := box27031_15_gram96_run0Rows.map Grid.ofRows
private theorem box27031_15_gram96_run0_eq : (box27031_15_gram94_right.bind (run row27031Orientation.signs 12 0x40727042423132a0a3404230213042a732a0a470a270a310)) = box27031_15_gram96_run0 := by decide +kernel

private theorem box27031_15_gram96_run : box27031_15_gram94_right.bind (run row27031Orientation.signs 12 0x40727042423132a0a3404230213042a732a0a470a270a310) = box27031_15_gram96_run0 :=
  box27031_15_gram96_run0_eq

def box27031_15_gram96 : Tree 12 := .close 12 0x40727042423132a0a3404230213042a732a0a470a270a310
private theorem box27031_15_gram96_checked : box27031_15_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram96_run (by decide +kernel)

def box27031_15_gram94 : Tree 12 := .split 0 0x0 0 10 (-140173344574397) box27031_15_gram95 box27031_15_gram96
private theorem box27031_15_gram94_checked : box27031_15_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram94_run box27031_15_gram94_left_eq box27031_15_gram94_right_eq box27031_15_gram95_checked box27031_15_gram96_checked

private def box27031_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram93_right.bind (run row27031Orientation.signs 11 0x721021a7a173714370327340a23073a0a340a4707140))).map Grid.toRows)
private def box27031_15_gram97_run0 : Option (Grid 12) := box27031_15_gram97_run0Rows.map Grid.ofRows
private theorem box27031_15_gram97_run0_eq : (box27031_15_gram93_right.bind (run row27031Orientation.signs 11 0x721021a7a173714370327340a23073a0a340a4707140)) = box27031_15_gram97_run0 := by decide +kernel

private theorem box27031_15_gram97_run : box27031_15_gram93_right.bind (run row27031Orientation.signs 11 0x721021a7a173714370327340a23073a0a340a4707140) = box27031_15_gram97_run0 :=
  box27031_15_gram97_run0_eq

def box27031_15_gram97 : Tree 12 := .close 11 0x721021a7a173714370327340a23073a0a340a4707140
private theorem box27031_15_gram97_checked : box27031_15_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram97_run (by decide +kernel)

def box27031_15_gram93 : Tree 12 := .split 2 0x7120a270 4 7 (-74831993377562) box27031_15_gram94 box27031_15_gram97
private theorem box27031_15_gram93_checked : box27031_15_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram93_run box27031_15_gram93_left_eq box27031_15_gram93_right_eq box27031_15_gram94_checked box27031_15_gram97_checked

private def box27031_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram92_right.bind (run row27031Orientation.signs 7 0x4230213032a0a341a130a2707320))).map Grid.toRows)
private def box27031_15_gram98_run0 : Option (Grid 12) := box27031_15_gram98_run0Rows.map Grid.ofRows
private theorem box27031_15_gram98_run0_eq : (box27031_15_gram92_right.bind (run row27031Orientation.signs 7 0x4230213032a0a341a130a2707320)) = box27031_15_gram98_run0 := by decide +kernel

private theorem box27031_15_gram98_run : box27031_15_gram92_right.bind (run row27031Orientation.signs 7 0x4230213032a0a341a130a2707320) = box27031_15_gram98_run0 :=
  box27031_15_gram98_run0_eq

private def box27031_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram98_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram98_left : Option (Grid 12) := box27031_15_gram98_leftRows.map Grid.ofRows
private theorem box27031_15_gram98_left_eq : splitChild? row27031Orientation.signs box27031_15_gram98_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram98_left := by decide +kernel

private def box27031_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram98_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram98_right : Option (Grid 12) := box27031_15_gram98_rightRows.map Grid.ofRows
private theorem box27031_15_gram98_right_eq : splitChild? row27031Orientation.signs box27031_15_gram98_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram98_right := by decide +kernel

private theorem box27031_15_gram99_run : box27031_15_gram98_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram98_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram98_left

private def box27031_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram98_left 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram99_left : Option (Grid 12) := box27031_15_gram99_leftRows.map Grid.ofRows
private theorem box27031_15_gram99_left_eq : splitChild? row27031Orientation.signs box27031_15_gram98_left 0 0 0 10 (-140173344574397) false = box27031_15_gram99_left := by decide +kernel

private def box27031_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram98_left 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram99_right : Option (Grid 12) := box27031_15_gram99_rightRows.map Grid.ofRows
private theorem box27031_15_gram99_right_eq : splitChild? row27031Orientation.signs box27031_15_gram98_left 0 0 0 10 (-140173344574397) true = box27031_15_gram99_right := by decide +kernel

private def box27031_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram99_left.bind (run row27031Orientation.signs 17 0x21a0a2402140a43042a7a372423173a032a021a0a270a430a230a130a320a410a310))).map Grid.toRows)
private def box27031_15_gram100_run0 : Option (Grid 12) := box27031_15_gram100_run0Rows.map Grid.ofRows
private theorem box27031_15_gram100_run0_eq : (box27031_15_gram99_left.bind (run row27031Orientation.signs 17 0x21a0a2402140a43042a7a372423173a032a021a0a270a430a230a130a320a410a310)) = box27031_15_gram100_run0 := by decide +kernel

private theorem box27031_15_gram100_run : box27031_15_gram99_left.bind (run row27031Orientation.signs 17 0x21a0a2402140a43042a7a372423173a032a021a0a270a430a230a130a320a410a310) = box27031_15_gram100_run0 :=
  box27031_15_gram100_run0_eq

def box27031_15_gram100 : Tree 12 := .close 17 0x21a0a2402140a43042a7a372423173a032a021a0a270a430a230a130a320a410a310
private theorem box27031_15_gram100_checked : box27031_15_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram100_run (by decide +kernel)

private def box27031_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram99_right.bind (run row27031Orientation.signs 3 0x73a0a410a310))).map Grid.toRows)
private def box27031_15_gram101_run0 : Option (Grid 12) := box27031_15_gram101_run0Rows.map Grid.ofRows
private theorem box27031_15_gram101_run0_eq : (box27031_15_gram99_right.bind (run row27031Orientation.signs 3 0x73a0a410a310)) = box27031_15_gram101_run0 := by decide +kernel

private theorem box27031_15_gram101_run : box27031_15_gram99_right.bind (run row27031Orientation.signs 3 0x73a0a410a310) = box27031_15_gram101_run0 :=
  box27031_15_gram101_run0_eq

private def box27031_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram101_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram101_left : Option (Grid 12) := box27031_15_gram101_leftRows.map Grid.ofRows
private theorem box27031_15_gram101_left_eq : splitChild? row27031Orientation.signs box27031_15_gram101_run0 0 0 0 7 (187221046937459) false = box27031_15_gram101_left := by decide +kernel

private def box27031_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram101_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram101_right : Option (Grid 12) := box27031_15_gram101_rightRows.map Grid.ofRows
private theorem box27031_15_gram101_right_eq : splitChild? row27031Orientation.signs box27031_15_gram101_run0 0 0 0 7 (187221046937459) true = box27031_15_gram101_right := by decide +kernel

private def box27031_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram101_left.bind (run row27031Orientation.signs 19 0xa094a974907292a1a971a04174a0a470a430a13071302130917432a0a370a270734071407130))).map Grid.toRows)
private def box27031_15_gram102_run0 : Option (Grid 12) := box27031_15_gram102_run0Rows.map Grid.ofRows
private theorem box27031_15_gram102_run0_eq : (box27031_15_gram101_left.bind (run row27031Orientation.signs 19 0xa094a974907292a1a971a04174a0a470a430a13071302130917432a0a370a270734071407130)) = box27031_15_gram102_run0 := by decide +kernel

private theorem box27031_15_gram102_run : box27031_15_gram101_left.bind (run row27031Orientation.signs 19 0xa094a974907292a1a971a04174a0a470a430a13071302130917432a0a370a270734071407130) = box27031_15_gram102_run0 :=
  box27031_15_gram102_run0_eq

def box27031_15_gram102 : Tree 12 := .close 19 0xa094a974907292a1a971a04174a0a470a430a13071302130917432a0a370a270734071407130
private theorem box27031_15_gram102_checked : box27031_15_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram102_run (by decide +kernel)

private def box27031_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram101_right.bind (run row27031Orientation.signs 32 0x429792a1423132402140a13021307420a320421032104297a9749174214392a13240714021307420712042104297a97492a132a0a430a1302130a320a9749174423132a0a43071302130a32073a032a021a0a370a27071407320))).map Grid.toRows)
private def box27031_15_gram103_run0 : Option (Grid 12) := box27031_15_gram103_run0Rows.map Grid.ofRows
private theorem box27031_15_gram103_run0_eq : (box27031_15_gram101_right.bind (run row27031Orientation.signs 32 0x429792a1423132402140a13021307420a320421032104297a9749174214392a13240714021307420712042104297a97492a132a0a430a1302130a320a9749174423132a0a43071302130a32073a032a021a0a370a27071407320)) = box27031_15_gram103_run0 := by decide +kernel

private def box27031_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram103_run0.bind (run row27031Orientation.signs 13 0x429792a1423132402140a13021307420a320421032104297a974))).map Grid.toRows)
private def box27031_15_gram103_run32 : Option (Grid 12) := box27031_15_gram103_run32Rows.map Grid.ofRows
private theorem box27031_15_gram103_run32_eq : (box27031_15_gram103_run0.bind (run row27031Orientation.signs 13 0x429792a1423132402140a13021307420a320421032104297a974)) = box27031_15_gram103_run32 := by decide +kernel

private theorem box27031_15_gram103_run : box27031_15_gram101_right.bind (run row27031Orientation.signs 45 0x429792a1423132402140a13021307420a320421032104297a9749174214392a13240714021307420712042104297a97492a132a0a430a1302130a320a9749174423132a0a43071302130a32073a032a021a0a370a27071407320) = box27031_15_gram103_run32 :=
  run_from_eq row27031Orientation.signs 32 13 0x429792a1423132402140a13021307420a320421032104297a9749174214392a13240714021307420712042104297a97492a132a0a430a1302130a320a9749174423132a0a43071302130a32073a032a021a0a370a27071407320 box27031_15_gram103_run0_eq (box27031_15_gram103_run32_eq)

def box27031_15_gram103 : Tree 12 := .close 45 0x429792a1423132402140a13021307420a320421032104297a9749174214392a13240714021307420712042104297a97492a132a0a430a1302130a320a9749174423132a0a43071302130a32073a032a021a0a370a27071407320
private theorem box27031_15_gram103_checked : box27031_15_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram103_run (by decide +kernel)

def box27031_15_gram101 : Tree 12 := .split 3 0x73a0a410a310 0 7 (187221046937459) box27031_15_gram102 box27031_15_gram103
private theorem box27031_15_gram101_checked : box27031_15_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram101_run box27031_15_gram101_left_eq box27031_15_gram101_right_eq box27031_15_gram102_checked box27031_15_gram103_checked

def box27031_15_gram99 : Tree 12 := .split 0 0x0 0 10 (-140173344574397) box27031_15_gram100 box27031_15_gram101
private theorem box27031_15_gram99_checked : box27031_15_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram99_run box27031_15_gram99_left_eq box27031_15_gram99_right_eq box27031_15_gram100_checked box27031_15_gram101_checked

private theorem box27031_15_gram104_run : box27031_15_gram98_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram98_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram98_right

private def box27031_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram98_right 0 0 0 10 (-140173344574397) false).map Grid.toRows)
private def box27031_15_gram104_left : Option (Grid 12) := box27031_15_gram104_leftRows.map Grid.ofRows
private theorem box27031_15_gram104_left_eq : splitChild? row27031Orientation.signs box27031_15_gram98_right 0 0 0 10 (-140173344574397) false = box27031_15_gram104_left := by decide +kernel

private def box27031_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram98_right 0 0 0 10 (-140173344574397) true).map Grid.toRows)
private def box27031_15_gram104_right : Option (Grid 12) := box27031_15_gram104_rightRows.map Grid.ofRows
private theorem box27031_15_gram104_right_eq : splitChild? row27031Orientation.signs box27031_15_gram98_right 0 0 0 10 (-140173344574397) true = box27031_15_gram104_right := by decide +kernel

private def box27031_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram104_left.bind (run row27031Orientation.signs 10 0x42a7423121a0a470a270a430a230a130a320a310))).map Grid.toRows)
private def box27031_15_gram105_run0 : Option (Grid 12) := box27031_15_gram105_run0Rows.map Grid.ofRows
private theorem box27031_15_gram105_run0_eq : (box27031_15_gram104_left.bind (run row27031Orientation.signs 10 0x42a7423121a0a470a270a430a230a130a320a310)) = box27031_15_gram105_run0 := by decide +kernel

private theorem box27031_15_gram105_run : box27031_15_gram104_left.bind (run row27031Orientation.signs 10 0x42a7423121a0a470a270a430a230a130a320a310) = box27031_15_gram105_run0 :=
  box27031_15_gram105_run0_eq

def box27031_15_gram105 : Tree 12 := .close 10 0x42a7423121a0a470a270a430a230a130a320a310
private theorem box27031_15_gram105_checked : box27031_15_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram105_run (by decide +kernel)

private def box27031_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram104_right.bind (run row27031Orientation.signs 15 0x423132a0a3402140a2304230a32042a7a34132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_15_gram106_run0 : Option (Grid 12) := box27031_15_gram106_run0Rows.map Grid.ofRows
private theorem box27031_15_gram106_run0_eq : (box27031_15_gram104_right.bind (run row27031Orientation.signs 15 0x423132a0a3402140a2304230a32042a7a34132a0a470a270a130a410a310)) = box27031_15_gram106_run0 := by decide +kernel

private theorem box27031_15_gram106_run : box27031_15_gram104_right.bind (run row27031Orientation.signs 15 0x423132a0a3402140a2304230a32042a7a34132a0a470a270a130a410a310) = box27031_15_gram106_run0 :=
  box27031_15_gram106_run0_eq

def box27031_15_gram106 : Tree 12 := .close 15 0x423132a0a3402140a2304230a32042a7a34132a0a470a270a130a410a310
private theorem box27031_15_gram106_checked : box27031_15_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram106_run (by decide +kernel)

def box27031_15_gram104 : Tree 12 := .split 0 0x0 0 10 (-140173344574397) box27031_15_gram105 box27031_15_gram106
private theorem box27031_15_gram104_checked : box27031_15_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram104_run box27031_15_gram104_left_eq box27031_15_gram104_right_eq box27031_15_gram105_checked box27031_15_gram106_checked

def box27031_15_gram98 : Tree 12 := .split 7 0x4230213032a0a341a130a2707320 4 7 (-74831993377562) box27031_15_gram99 box27031_15_gram104
private theorem box27031_15_gram98_checked : box27031_15_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram98_run box27031_15_gram98_left_eq box27031_15_gram98_right_eq box27031_15_gram99_checked box27031_15_gram104_checked

def box27031_15_gram92 : Tree 12 := .split 1 0xa410 0 7 (164743236225479) box27031_15_gram93 box27031_15_gram98
private theorem box27031_15_gram92_checked : box27031_15_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram90_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram92_run box27031_15_gram92_left_eq box27031_15_gram92_right_eq box27031_15_gram93_checked box27031_15_gram98_checked

def box27031_15_gram90 : Tree 12 := .split 0 0x0 0 10 (-163348515599411) box27031_15_gram91 box27031_15_gram92
private theorem box27031_15_gram90_checked : box27031_15_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram90_run box27031_15_gram90_left_eq box27031_15_gram90_right_eq box27031_15_gram91_checked box27031_15_gram92_checked

def box27031_15_gram56 : Tree 12 := .split 1 0x7320 4 7 (-119787614801521) box27031_15_gram57 box27031_15_gram90
private theorem box27031_15_gram56_checked : box27031_15_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram56_run box27031_15_gram56_left_eq box27031_15_gram56_right_eq box27031_15_gram57_checked box27031_15_gram90_checked

def box27031_15_gram2 : Tree 12 := .split 0 0x0 0 7 (119787614801520) box27031_15_gram3 box27031_15_gram56
theorem box27031_15_gram2_checked : box27031_15_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram2_run box27031_15_gram2_left_eq box27031_15_gram2_right_eq box27031_15_gram3_checked box27031_15_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
