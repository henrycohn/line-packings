module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27677_2_start : Option (Grid 12) := box27677_2_startRows.map Grid.ofRows
private theorem box27677_2_start_eq : (some (angleStart row27677Pattern row27677Cuts (204526754952379, 204896190859312))) = box27677_2_start := by decide +kernel

private def box27677_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_start.bind (run row27677Orientation.signs 6 0xb2a7a2877182847243903280))).map Grid.toRows)
private def box27677_2_gram0_run0 : Option (Grid 12) := box27677_2_gram0_run0Rows.map Grid.ofRows
private theorem box27677_2_gram0_run0_eq : (box27677_2_start.bind (run row27677Orientation.signs 6 0xb2a7a2877182847243903280)) = box27677_2_gram0_run0 := by decide +kernel

private theorem box27677_2_gram0_run : box27677_2_start.bind (run row27677Orientation.signs 6 0xb2a7a2877182847243903280) = box27677_2_gram0_run0 :=
  box27677_2_gram0_run0_eq

private def box27677_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram0_run0 0 0 1 7 (-101566519638333) false).map Grid.toRows)
private def box27677_2_gram0_left : Option (Grid 12) := box27677_2_gram0_leftRows.map Grid.ofRows
private theorem box27677_2_gram0_left_eq : splitChild? row27677Orientation.signs box27677_2_gram0_run0 0 0 1 7 (-101566519638333) false = box27677_2_gram0_left := by decide +kernel

private def box27677_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram0_run0 0 0 1 7 (-101566519638333) true).map Grid.toRows)
private def box27677_2_gram0_right : Option (Grid 12) := box27677_2_gram0_rightRows.map Grid.ofRows
private theorem box27677_2_gram0_right_eq : splitChild? row27677Orientation.signs box27677_2_gram0_run0 0 0 1 7 (-101566519638333) true = box27677_2_gram0_right := by decide +kernel

private def box27677_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram0_left.bind (run row27677Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27677_2_gram1_run0 : Option (Grid 12) := box27677_2_gram1_run0Rows.map Grid.ofRows
private theorem box27677_2_gram1_run0_eq : (box27677_2_gram0_left.bind (run row27677Orientation.signs 1 0x9174)) = box27677_2_gram1_run0 := by decide +kernel

private theorem box27677_2_gram1_run : box27677_2_gram0_left.bind (run row27677Orientation.signs 1 0x9174) = box27677_2_gram1_run0 :=
  box27677_2_gram1_run0_eq

private def box27677_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram1_run0 0 0 3 4 (123574500143394) false).map Grid.toRows)
private def box27677_2_gram1_left : Option (Grid 12) := box27677_2_gram1_leftRows.map Grid.ofRows
private theorem box27677_2_gram1_left_eq : splitChild? row27677Orientation.signs box27677_2_gram1_run0 0 0 3 4 (123574500143394) false = box27677_2_gram1_left := by decide +kernel

private def box27677_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram1_run0 0 0 3 4 (123574500143394) true).map Grid.toRows)
private def box27677_2_gram1_right : Option (Grid 12) := box27677_2_gram1_rightRows.map Grid.ofRows
private theorem box27677_2_gram1_right_eq : splitChild? row27677Orientation.signs box27677_2_gram1_run0 0 0 3 4 (123574500143394) true = box27677_2_gram1_right := by decide +kernel

private def box27677_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram1_left.bind (run row27677Orientation.signs 29 0x5432547143717341524173212130321052b771942194927491749742753254329741754192319230213052b75243914354327541734154313240))).map Grid.toRows)
private def box27677_2_gram2_run0 : Option (Grid 12) := box27677_2_gram2_run0Rows.map Grid.ofRows
private theorem box27677_2_gram2_run0_eq : (box27677_2_gram1_left.bind (run row27677Orientation.signs 29 0x5432547143717341524173212130321052b771942194927491749742753254329741754192319230213052b75243914354327541734154313240)) = box27677_2_gram2_run0 := by decide +kernel

private theorem box27677_2_gram2_run : box27677_2_gram1_left.bind (run row27677Orientation.signs 29 0x5432547143717341524173212130321052b771942194927491749742753254329741754192319230213052b75243914354327541734154313240) = box27677_2_gram2_run0 :=
  box27677_2_gram2_run0_eq

def box27677_2_gram2 : Tree 12 := .close 29 0x5432547143717341524173212130321052b771942194927491749742753254329741754192319230213052b75243914354327541734154313240
private theorem box27677_2_gram2_checked : box27677_2_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27677_2_gram2_run (by decide +kernel)

private theorem box27677_2_gram3_run : box27677_2_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_2_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_2_gram1_right

private def box27677_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram1_right 0 0 1 7 (-144473014495557) false).map Grid.toRows)
private def box27677_2_gram3_left : Option (Grid 12) := box27677_2_gram3_leftRows.map Grid.ofRows
private theorem box27677_2_gram3_left_eq : splitChild? row27677Orientation.signs box27677_2_gram1_right 0 0 1 7 (-144473014495557) false = box27677_2_gram3_left := by decide +kernel

private def box27677_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram1_right 0 0 1 7 (-144473014495557) true).map Grid.toRows)
private def box27677_2_gram3_right : Option (Grid 12) := box27677_2_gram3_rightRows.map Grid.ofRows
private theorem box27677_2_gram3_right_eq : splitChild? row27677Orientation.signs box27677_2_gram1_right 0 0 1 7 (-144473014495557) true = box27677_2_gram3_right := by decide +kernel

private def box27677_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram3_left.bind (run row27677Orientation.signs 9 0x108381428042843280323241432132102174))).map Grid.toRows)
private def box27677_2_gram4_run0 : Option (Grid 12) := box27677_2_gram4_run0Rows.map Grid.ofRows
private theorem box27677_2_gram4_run0_eq : (box27677_2_gram3_left.bind (run row27677Orientation.signs 9 0x108381428042843280323241432132102174)) = box27677_2_gram4_run0 := by decide +kernel

private theorem box27677_2_gram4_run : box27677_2_gram3_left.bind (run row27677Orientation.signs 9 0x108381428042843280323241432132102174) = box27677_2_gram4_run0 :=
  box27677_2_gram4_run0_eq

def box27677_2_gram4 : Tree 12 := .close 9 0x108381428042843280323241432132102174
private theorem box27677_2_gram4_checked : box27677_2_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27677_2_gram4_run (by decide +kernel)

private def box27677_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram3_right.bind (run row27677Orientation.signs 4 0x3280213080428432))).map Grid.toRows)
private def box27677_2_gram5_run0 : Option (Grid 12) := box27677_2_gram5_run0Rows.map Grid.ofRows
private theorem box27677_2_gram5_run0_eq : (box27677_2_gram3_right.bind (run row27677Orientation.signs 4 0x3280213080428432)) = box27677_2_gram5_run0 := by decide +kernel

private theorem box27677_2_gram5_run : box27677_2_gram3_right.bind (run row27677Orientation.signs 4 0x3280213080428432) = box27677_2_gram5_run0 :=
  box27677_2_gram5_run0_eq

private def box27677_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram5_run0 0 0 3 4 (164235345501353) false).map Grid.toRows)
private def box27677_2_gram5_left : Option (Grid 12) := box27677_2_gram5_leftRows.map Grid.ofRows
private theorem box27677_2_gram5_left_eq : splitChild? row27677Orientation.signs box27677_2_gram5_run0 0 0 3 4 (164235345501353) false = box27677_2_gram5_left := by decide +kernel

private def box27677_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram5_run0 0 0 3 4 (164235345501353) true).map Grid.toRows)
private def box27677_2_gram5_right : Option (Grid 12) := box27677_2_gram5_rightRows.map Grid.ofRows
private theorem box27677_2_gram5_right_eq : splitChild? row27677Orientation.signs box27677_2_gram5_run0 0 0 3 4 (164235345501353) true = box27677_2_gram5_right := by decide +kernel

private def box27677_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram5_left.bind (run row27677Orientation.signs 5 0x42312173214373413240))).map Grid.toRows)
private def box27677_2_gram6_run0 : Option (Grid 12) := box27677_2_gram6_run0Rows.map Grid.ofRows
private theorem box27677_2_gram6_run0_eq : (box27677_2_gram5_left.bind (run row27677Orientation.signs 5 0x42312173214373413240)) = box27677_2_gram6_run0 := by decide +kernel

private theorem box27677_2_gram6_run : box27677_2_gram5_left.bind (run row27677Orientation.signs 5 0x42312173214373413240) = box27677_2_gram6_run0 :=
  box27677_2_gram6_run0_eq

def box27677_2_gram6 : Tree 12 := .close 5 0x42312173214373413240
private theorem box27677_2_gram6_checked : box27677_2_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27677_2_gram6_run (by decide +kernel)

private def box27677_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram5_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432))).map Grid.toRows)
private def box27677_2_gram7_run0 : Option (Grid 12) := box27677_2_gram7_run0Rows.map Grid.ofRows
private theorem box27677_2_gram7_run0_eq : (box27677_2_gram5_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432)) = box27677_2_gram7_run0 := by decide +kernel

private theorem box27677_2_gram7_run : box27677_2_gram5_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432) = box27677_2_gram7_run0 :=
  box27677_2_gram7_run0_eq

def box27677_2_gram7 : Tree 12 := .close 10 0x4082843280323241423143212130321021848432
private theorem box27677_2_gram7_checked : box27677_2_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27677_2_gram7_run (by decide +kernel)

def box27677_2_gram5 : Tree 12 := .split 4 0x3280213080428432 3 4 (164235345501353) box27677_2_gram6 box27677_2_gram7
private theorem box27677_2_gram5_checked : box27677_2_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27677_2_gram5_run box27677_2_gram5_left_eq box27677_2_gram5_right_eq box27677_2_gram6_checked box27677_2_gram7_checked

def box27677_2_gram3 : Tree 12 := .split 0 0x0 1 7 (-144473014495557) box27677_2_gram4 box27677_2_gram5
private theorem box27677_2_gram3_checked : box27677_2_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_2_gram3_run box27677_2_gram3_left_eq box27677_2_gram3_right_eq box27677_2_gram4_checked box27677_2_gram5_checked

def box27677_2_gram1 : Tree 12 := .split 1 0x9174 3 4 (123574500143394) box27677_2_gram2 box27677_2_gram3
private theorem box27677_2_gram1_checked : box27677_2_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_2_gram1_run box27677_2_gram1_left_eq box27677_2_gram1_right_eq box27677_2_gram2_checked box27677_2_gram3_checked

private theorem box27677_2_gram8_run : box27677_2_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_2_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_2_gram0_right

private def box27677_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram0_right 0 0 3 4 (123574500143394) false).map Grid.toRows)
private def box27677_2_gram8_left : Option (Grid 12) := box27677_2_gram8_leftRows.map Grid.ofRows
private theorem box27677_2_gram8_left_eq : splitChild? row27677Orientation.signs box27677_2_gram0_right 0 0 3 4 (123574500143394) false = box27677_2_gram8_left := by decide +kernel

private def box27677_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram0_right 0 0 3 4 (123574500143394) true).map Grid.toRows)
private def box27677_2_gram8_right : Option (Grid 12) := box27677_2_gram8_rightRows.map Grid.ofRows
private theorem box27677_2_gram8_right_eq : splitChild? row27677Orientation.signs box27677_2_gram0_right 0 0 3 4 (123574500143394) true = box27677_2_gram8_right := by decide +kernel

private def box27677_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram8_left.bind (run row27677Orientation.signs 11 0x974292b7974292b79742924092319230213091433240))).map Grid.toRows)
private def box27677_2_gram9_run0 : Option (Grid 12) := box27677_2_gram9_run0Rows.map Grid.ofRows
private theorem box27677_2_gram9_run0_eq : (box27677_2_gram8_left.bind (run row27677Orientation.signs 11 0x974292b7974292b79742924092319230213091433240)) = box27677_2_gram9_run0 := by decide +kernel

private theorem box27677_2_gram9_run : box27677_2_gram8_left.bind (run row27677Orientation.signs 11 0x974292b7974292b79742924092319230213091433240) = box27677_2_gram9_run0 :=
  box27677_2_gram9_run0_eq

private def box27677_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram9_run0 0 0 3 4 (82913654785435) false).map Grid.toRows)
private def box27677_2_gram9_left : Option (Grid 12) := box27677_2_gram9_leftRows.map Grid.ofRows
private theorem box27677_2_gram9_left_eq : splitChild? row27677Orientation.signs box27677_2_gram9_run0 0 0 3 4 (82913654785435) false = box27677_2_gram9_left := by decide +kernel

private def box27677_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram9_run0 0 0 3 4 (82913654785435) true).map Grid.toRows)
private def box27677_2_gram9_right : Option (Grid 12) := box27677_2_gram9_rightRows.map Grid.ofRows
private theorem box27677_2_gram9_right_eq : splitChild? row27677Orientation.signs box27677_2_gram9_run0 0 0 3 4 (82913654785435) true = box27677_2_gram9_right := by decide +kernel

private def box27677_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram9_left.bind (run row27677Orientation.signs 24 0x91434372734143904290324092b77194b253524397429741403143909240324092b77194b25352439143904340313240))).map Grid.toRows)
private def box27677_2_gram10_run0 : Option (Grid 12) := box27677_2_gram10_run0Rows.map Grid.ofRows
private theorem box27677_2_gram10_run0_eq : (box27677_2_gram9_left.bind (run row27677Orientation.signs 24 0x91434372734143904290324092b77194b253524397429741403143909240324092b77194b25352439143904340313240)) = box27677_2_gram10_run0 := by decide +kernel

private theorem box27677_2_gram10_run : box27677_2_gram9_left.bind (run row27677Orientation.signs 24 0x91434372734143904290324092b77194b253524397429741403143909240324092b77194b25352439143904340313240) = box27677_2_gram10_run0 :=
  box27677_2_gram10_run0_eq

def box27677_2_gram10 : Tree 12 := .close 24 0x91434372734143904290324092b77194b253524397429741403143909240324092b77194b25352439143904340313240
private theorem box27677_2_gram10_checked : box27677_2_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_2_gram10_run (by decide +kernel)

private def box27677_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram9_right.bind (run row27677Orientation.signs 25 0x109391434392904232414231403143214290213092b7b253524321439742423192403240213092b7b2535243423140313240))).map Grid.toRows)
private def box27677_2_gram11_run0 : Option (Grid 12) := box27677_2_gram11_run0Rows.map Grid.ofRows
private theorem box27677_2_gram11_run0_eq : (box27677_2_gram9_right.bind (run row27677Orientation.signs 25 0x109391434392904232414231403143214290213092b7b253524321439742423192403240213092b7b2535243423140313240)) = box27677_2_gram11_run0 := by decide +kernel

private theorem box27677_2_gram11_run : box27677_2_gram9_right.bind (run row27677Orientation.signs 25 0x109391434392904232414231403143214290213092b7b253524321439742423192403240213092b7b2535243423140313240) = box27677_2_gram11_run0 :=
  box27677_2_gram11_run0_eq

def box27677_2_gram11 : Tree 12 := .close 25 0x109391434392904232414231403143214290213092b7b253524321439742423192403240213092b7b2535243423140313240
private theorem box27677_2_gram11_checked : box27677_2_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27677_2_gram11_run (by decide +kernel)

def box27677_2_gram9 : Tree 12 := .split 11 0x974292b7974292b79742924092319230213091433240 3 4 (82913654785435) box27677_2_gram10 box27677_2_gram11
private theorem box27677_2_gram9_checked : box27677_2_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27677_2_gram9_run box27677_2_gram9_left_eq box27677_2_gram9_right_eq box27677_2_gram10_checked box27677_2_gram11_checked

private def box27677_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram8_right.bind (run row27677Orientation.signs 4 0x3280804284322130))).map Grid.toRows)
private def box27677_2_gram12_run0 : Option (Grid 12) := box27677_2_gram12_run0Rows.map Grid.ofRows
private theorem box27677_2_gram12_run0_eq : (box27677_2_gram8_right.bind (run row27677Orientation.signs 4 0x3280804284322130)) = box27677_2_gram12_run0 := by decide +kernel

private theorem box27677_2_gram12_run : box27677_2_gram8_right.bind (run row27677Orientation.signs 4 0x3280804284322130) = box27677_2_gram12_run0 :=
  box27677_2_gram12_run0_eq

private def box27677_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram12_run0 0 0 1 7 (-58660024781110) false).map Grid.toRows)
private def box27677_2_gram12_left : Option (Grid 12) := box27677_2_gram12_leftRows.map Grid.ofRows
private theorem box27677_2_gram12_left_eq : splitChild? row27677Orientation.signs box27677_2_gram12_run0 0 0 1 7 (-58660024781110) false = box27677_2_gram12_left := by decide +kernel

private def box27677_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram12_run0 0 0 1 7 (-58660024781110) true).map Grid.toRows)
private def box27677_2_gram12_right : Option (Grid 12) := box27677_2_gram12_rightRows.map Grid.ofRows
private theorem box27677_2_gram12_right_eq : splitChild? row27677Orientation.signs box27677_2_gram12_run0 0 0 1 7 (-58660024781110) true = box27677_2_gram12_right := by decide +kernel

private theorem box27677_2_gram13_run : box27677_2_gram12_left.bind (run row27677Orientation.signs 0 0x0) = box27677_2_gram12_left :=
  run_from_zero row27677Orientation.signs 0 box27677_2_gram12_left

private def box27677_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram12_left 0 0 3 4 (164235345501353) false).map Grid.toRows)
private def box27677_2_gram13_left : Option (Grid 12) := box27677_2_gram13_leftRows.map Grid.ofRows
private theorem box27677_2_gram13_left_eq : splitChild? row27677Orientation.signs box27677_2_gram12_left 0 0 3 4 (164235345501353) false = box27677_2_gram13_left := by decide +kernel

private def box27677_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram12_left 0 0 3 4 (164235345501353) true).map Grid.toRows)
private def box27677_2_gram13_right : Option (Grid 12) := box27677_2_gram13_rightRows.map Grid.ofRows
private theorem box27677_2_gram13_right_eq : splitChild? row27677Orientation.signs box27677_2_gram12_left 0 0 3 4 (164235345501353) true = box27677_2_gram13_right := by decide +kernel

private def box27677_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram13_left.bind (run row27677Orientation.signs 9 0x714373427341324143212130321021433240))).map Grid.toRows)
private def box27677_2_gram14_run0 : Option (Grid 12) := box27677_2_gram14_run0Rows.map Grid.ofRows
private theorem box27677_2_gram14_run0_eq : (box27677_2_gram13_left.bind (run row27677Orientation.signs 9 0x714373427341324143212130321021433240)) = box27677_2_gram14_run0 := by decide +kernel

private theorem box27677_2_gram14_run : box27677_2_gram13_left.bind (run row27677Orientation.signs 9 0x714373427341324143212130321021433240) = box27677_2_gram14_run0 :=
  box27677_2_gram14_run0_eq

def box27677_2_gram14 : Tree 12 := .close 9 0x714373427341324143212130321021433240
private theorem box27677_2_gram14_checked : box27677_2_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27677_2_gram14_run (by decide +kernel)

private def box27677_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram13_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432))).map Grid.toRows)
private def box27677_2_gram15_run0 : Option (Grid 12) := box27677_2_gram15_run0Rows.map Grid.ofRows
private theorem box27677_2_gram15_run0_eq : (box27677_2_gram13_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432)) = box27677_2_gram15_run0 := by decide +kernel

private theorem box27677_2_gram15_run : box27677_2_gram13_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432) = box27677_2_gram15_run0 :=
  box27677_2_gram15_run0_eq

def box27677_2_gram15 : Tree 12 := .close 10 0x4082843280323241423143212130321021848432
private theorem box27677_2_gram15_checked : box27677_2_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27677_2_gram15_run (by decide +kernel)

def box27677_2_gram13 : Tree 12 := .split 0 0x0 3 4 (164235345501353) box27677_2_gram14 box27677_2_gram15
private theorem box27677_2_gram13_checked : box27677_2_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27677_2_gram13_run box27677_2_gram13_left_eq box27677_2_gram13_right_eq box27677_2_gram14_checked box27677_2_gram15_checked

private theorem box27677_2_gram16_run : box27677_2_gram12_right.bind (run row27677Orientation.signs 0 0x0) = box27677_2_gram12_right :=
  run_from_zero row27677Orientation.signs 0 box27677_2_gram12_right

private def box27677_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram12_right 0 0 3 4 (164235345501353) false).map Grid.toRows)
private def box27677_2_gram16_left : Option (Grid 12) := box27677_2_gram16_leftRows.map Grid.ofRows
private theorem box27677_2_gram16_left_eq : splitChild? row27677Orientation.signs box27677_2_gram12_right 0 0 3 4 (164235345501353) false = box27677_2_gram16_left := by decide +kernel

private def box27677_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_2_gram12_right 0 0 3 4 (164235345501353) true).map Grid.toRows)
private def box27677_2_gram16_right : Option (Grid 12) := box27677_2_gram16_rightRows.map Grid.ofRows
private theorem box27677_2_gram16_right_eq : splitChild? row27677Orientation.signs box27677_2_gram12_right 0 0 3 4 (164235345501353) true = box27677_2_gram16_right := by decide +kernel

private def box27677_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram16_left.bind (run row27677Orientation.signs 18 0xb094b493b4739043b372b072734270427341324170414231403143212130321021433240))).map Grid.toRows)
private def box27677_2_gram17_run0 : Option (Grid 12) := box27677_2_gram17_run0Rows.map Grid.ofRows
private theorem box27677_2_gram17_run0_eq : (box27677_2_gram16_left.bind (run row27677Orientation.signs 18 0xb094b493b4739043b372b072734270427341324170414231403143212130321021433240)) = box27677_2_gram17_run0 := by decide +kernel

private theorem box27677_2_gram17_run : box27677_2_gram16_left.bind (run row27677Orientation.signs 18 0xb094b493b4739043b372b072734270427341324170414231403143212130321021433240) = box27677_2_gram17_run0 :=
  box27677_2_gram17_run0_eq

def box27677_2_gram17 : Tree 12 := .close 18 0xb094b493b4739043b372b072734270427341324170414231403143212130321021433240
private theorem box27677_2_gram17_checked : box27677_2_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27677_2_gram17_run (by decide +kernel)

private def box27677_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_2_gram16_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432))).map Grid.toRows)
private def box27677_2_gram18_run0 : Option (Grid 12) := box27677_2_gram18_run0Rows.map Grid.ofRows
private theorem box27677_2_gram18_run0_eq : (box27677_2_gram16_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432)) = box27677_2_gram18_run0 := by decide +kernel

private theorem box27677_2_gram18_run : box27677_2_gram16_right.bind (run row27677Orientation.signs 10 0x4082843280323241423143212130321021848432) = box27677_2_gram18_run0 :=
  box27677_2_gram18_run0_eq

def box27677_2_gram18 : Tree 12 := .close 10 0x4082843280323241423143212130321021848432
private theorem box27677_2_gram18_checked : box27677_2_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27677_2_gram18_run (by decide +kernel)

def box27677_2_gram16 : Tree 12 := .split 0 0x0 3 4 (164235345501353) box27677_2_gram17 box27677_2_gram18
private theorem box27677_2_gram16_checked : box27677_2_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27677_2_gram16_run box27677_2_gram16_left_eq box27677_2_gram16_right_eq box27677_2_gram17_checked box27677_2_gram18_checked

def box27677_2_gram12 : Tree 12 := .split 4 0x3280804284322130 1 7 (-58660024781110) box27677_2_gram13 box27677_2_gram16
private theorem box27677_2_gram12_checked : box27677_2_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27677_2_gram12_run box27677_2_gram12_left_eq box27677_2_gram12_right_eq box27677_2_gram13_checked box27677_2_gram16_checked

def box27677_2_gram8 : Tree 12 := .split 0 0x0 3 4 (123574500143394) box27677_2_gram9 box27677_2_gram12
private theorem box27677_2_gram8_checked : box27677_2_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_2_gram8_run box27677_2_gram8_left_eq box27677_2_gram8_right_eq box27677_2_gram9_checked box27677_2_gram12_checked

def box27677_2_gram0 : Tree 12 := .split 6 0xb2a7a2877182847243903280 1 7 (-101566519638333) box27677_2_gram1 box27677_2_gram8
private theorem box27677_2_gram0_checked : box27677_2_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_2_start = true :=
  Tree.checkToFrom_split_eq box27677_2_gram0_run box27677_2_gram0_left_eq box27677_2_gram0_right_eq box27677_2_gram1_checked box27677_2_gram8_checked

def box27677_2 : CoherenceTree 12 := .box box27677_2_gram0

theorem box27677_2_checked : box27677_2.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27677_2_gram0)
    box27677_2_start_eq box27677_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
