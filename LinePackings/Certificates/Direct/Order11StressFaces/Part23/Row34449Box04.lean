module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
private def box34449_4_start : Option (Grid 11) := box34449_4_startRows.map Grid.ofRows
private theorem box34449_4_start_eq : (some (angleStart row34449Pattern row34449Cuts (195937194194333, 196367059260328))) = box34449_4_start := by decide +kernel

private def box34449_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_start.bind (run row34449Orientation.signs 8 0x32107032213032107043604121303210))).map Grid.toRows)
private def box34449_4_gram0_run0 : Option (Grid 11) := box34449_4_gram0_run0Rows.map Grid.ofRows
private theorem box34449_4_gram0_run0_eq : (box34449_4_start.bind (run row34449Orientation.signs 8 0x32107032213032107043604121303210)) = box34449_4_gram0_run0 := by decide +kernel

private theorem box34449_4_gram0_run : box34449_4_start.bind (run row34449Orientation.signs 8 0x32107032213032107043604121303210) = box34449_4_gram0_run0 :=
  box34449_4_gram0_run0_eq

private def box34449_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram0_run0 0 0 1 9 (93839636603959) false).map Grid.toRows)
private def box34449_4_gram0_left : Option (Grid 11) := box34449_4_gram0_leftRows.map Grid.ofRows
private theorem box34449_4_gram0_left_eq : splitChild? row34449Orientation.signs box34449_4_gram0_run0 0 0 1 9 (93839636603959) false = box34449_4_gram0_left := by decide +kernel

private def box34449_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram0_run0 0 0 1 9 (93839636603959) true).map Grid.toRows)
private def box34449_4_gram0_right : Option (Grid 11) := box34449_4_gram0_rightRows.map Grid.ofRows
private theorem box34449_4_gram0_right_eq : splitChild? row34449Orientation.signs box34449_4_gram0_run0 0 0 1 9 (93839636603959) true = box34449_4_gram0_right := by decide +kernel

private theorem box34449_4_gram1_run : box34449_4_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_4_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_4_gram0_left

private def box34449_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram0_left 0 0 3 9 (-93839636603959) false).map Grid.toRows)
private def box34449_4_gram1_left : Option (Grid 11) := box34449_4_gram1_leftRows.map Grid.ofRows
private theorem box34449_4_gram1_left_eq : splitChild? row34449Orientation.signs box34449_4_gram0_left 0 0 3 9 (-93839636603959) false = box34449_4_gram1_left := by decide +kernel

private def box34449_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram0_left 0 0 3 9 (-93839636603959) true).map Grid.toRows)
private def box34449_4_gram1_right : Option (Grid 11) := box34449_4_gram1_rightRows.map Grid.ofRows
private theorem box34449_4_gram1_right_eq : splitChild? row34449Orientation.signs box34449_4_gram0_left 0 0 3 9 (-93839636603959) true = box34449_4_gram1_right := by decide +kernel

private def box34449_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram1_left.bind (run row34449Orientation.signs 1 0x9083))).map Grid.toRows)
private def box34449_4_gram2_run0 : Option (Grid 11) := box34449_4_gram2_run0Rows.map Grid.ofRows
private theorem box34449_4_gram2_run0_eq : (box34449_4_gram1_left.bind (run row34449Orientation.signs 1 0x9083)) = box34449_4_gram2_run0 := by decide +kernel

private theorem box34449_4_gram2_run : box34449_4_gram1_left.bind (run row34449Orientation.signs 1 0x9083) = box34449_4_gram2_run0 :=
  box34449_4_gram2_run0_eq

private def box34449_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram2_run0 0 0 1 9 (42575925275774) false).map Grid.toRows)
private def box34449_4_gram2_left : Option (Grid 11) := box34449_4_gram2_leftRows.map Grid.ofRows
private theorem box34449_4_gram2_left_eq : splitChild? row34449Orientation.signs box34449_4_gram2_run0 0 0 1 9 (42575925275774) false = box34449_4_gram2_left := by decide +kernel

private def box34449_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram2_run0 0 0 1 9 (42575925275774) true).map Grid.toRows)
private def box34449_4_gram2_right : Option (Grid 11) := box34449_4_gram2_rightRows.map Grid.ofRows
private theorem box34449_4_gram2_right_eq : splitChild? row34449Orientation.signs box34449_4_gram2_run0 0 0 1 9 (42575925275774) true = box34449_4_gram2_right := by decide +kernel

private theorem box34449_4_gram3_run : box34449_4_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_4_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_4_gram2_left

private def box34449_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram2_left 0 0 3 9 (-145103347932144) false).map Grid.toRows)
private def box34449_4_gram3_left : Option (Grid 11) := box34449_4_gram3_leftRows.map Grid.ofRows
private theorem box34449_4_gram3_left_eq : splitChild? row34449Orientation.signs box34449_4_gram2_left 0 0 3 9 (-145103347932144) false = box34449_4_gram3_left := by decide +kernel

private def box34449_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram2_left 0 0 3 9 (-145103347932144) true).map Grid.toRows)
private def box34449_4_gram3_right : Option (Grid 11) := box34449_4_gram3_rightRows.map Grid.ofRows
private theorem box34449_4_gram3_right_eq : splitChild? row34449Orientation.signs box34449_4_gram2_left 0 0 3 9 (-145103347932144) true = box34449_4_gram3_right := by decide +kernel

private def box34449_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram3_left.bind (run row34449Orientation.signs 8 0x3298938782a68793a2739273a75386436372849176813270a398938787939473714370437398a79587937593a953))).map Grid.toRows)
private def box34449_4_gram4_run0 : Option (Grid 11) := box34449_4_gram4_run0Rows.map Grid.ofRows
private theorem box34449_4_gram4_run0_eq : (box34449_4_gram3_left.bind (run row34449Orientation.signs 8 0x3298938782a68793a2739273a75386436372849176813270a398938787939473714370437398a79587937593a953)) = box34449_4_gram4_run0 := by decide +kernel

private def box34449_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram4_run0.bind (run row34449Orientation.signs 8 0x3298938782a68793a2739273a75386436372849176813270a39893878793))).map Grid.toRows)
private def box34449_4_gram4_run8 : Option (Grid 11) := box34449_4_gram4_run8Rows.map Grid.ofRows
private theorem box34449_4_gram4_run8_eq : (box34449_4_gram4_run0.bind (run row34449Orientation.signs 8 0x3298938782a68793a2739273a75386436372849176813270a39893878793)) = box34449_4_gram4_run8 := by decide +kernel

private def box34449_4_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram4_run8.bind (run row34449Orientation.signs 7 0x3298938782a68793a2739273a753))).map Grid.toRows)
private def box34449_4_gram4_run16 : Option (Grid 11) := box34449_4_gram4_run16Rows.map Grid.ofRows
private theorem box34449_4_gram4_run16_eq : (box34449_4_gram4_run8.bind (run row34449Orientation.signs 7 0x3298938782a68793a2739273a753)) = box34449_4_gram4_run16 := by decide +kernel

private theorem box34449_4_gram4_run : box34449_4_gram3_left.bind (run row34449Orientation.signs 23 0x3298938782a68793a2739273a75386436372849176813270a398938787939473714370437398a79587937593a953) = box34449_4_gram4_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x3298938782a68793a2739273a75386436372849176813270a398938787939473714370437398a79587937593a953 box34449_4_gram4_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x3298938782a68793a2739273a75386436372849176813270a39893878793 box34449_4_gram4_run8_eq (box34449_4_gram4_run16_eq))

def box34449_4_gram4 : Tree 11 := .close 23 0x3298938782a68793a2739273a75386436372849176813270a398938787939473714370437398a79587937593a953
private theorem box34449_4_gram4_checked : box34449_4_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram4_run (by decide +kernel)

private theorem box34449_4_gram5_run : box34449_4_gram3_right.bind (run row34449Orientation.signs 0 0x0) = box34449_4_gram3_right :=
  run_from_zero row34449Orientation.signs 0 box34449_4_gram3_right

private def box34449_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram3_right 0 0 3 9 (-119471492268052) false).map Grid.toRows)
private def box34449_4_gram5_left : Option (Grid 11) := box34449_4_gram5_leftRows.map Grid.ofRows
private theorem box34449_4_gram5_left_eq : splitChild? row34449Orientation.signs box34449_4_gram3_right 0 0 3 9 (-119471492268052) false = box34449_4_gram5_left := by decide +kernel

private def box34449_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram3_right 0 0 3 9 (-119471492268052) true).map Grid.toRows)
private def box34449_4_gram5_right : Option (Grid 11) := box34449_4_gram5_rightRows.map Grid.ofRows
private theorem box34449_4_gram5_right_eq : splitChild? row34449Orientation.signs box34449_4_gram3_right 0 0 3 9 (-119471492268052) true = box34449_4_gram5_right := by decide +kernel

private def box34449_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram5_left.bind (run row34449Orientation.signs 8 0x706460727062768176407140706460728793709390737681903173987194879390439431))).map Grid.toRows)
private def box34449_4_gram6_run0 : Option (Grid 11) := box34449_4_gram6_run0Rows.map Grid.ofRows
private theorem box34449_4_gram6_run0_eq : (box34449_4_gram5_left.bind (run row34449Orientation.signs 8 0x706460727062768176407140706460728793709390737681903173987194879390439431)) = box34449_4_gram6_run0 := by decide +kernel

private def box34449_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram6_run0.bind (run row34449Orientation.signs 8 0x7064607270627681764071407064607287937093))).map Grid.toRows)
private def box34449_4_gram6_run8 : Option (Grid 11) := box34449_4_gram6_run8Rows.map Grid.ofRows
private theorem box34449_4_gram6_run8_eq : (box34449_4_gram6_run0.bind (run row34449Orientation.signs 8 0x7064607270627681764071407064607287937093)) = box34449_4_gram6_run8 := by decide +kernel

private def box34449_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram6_run8.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_4_gram6_run16 : Option (Grid 11) := box34449_4_gram6_run16Rows.map Grid.ofRows
private theorem box34449_4_gram6_run16_eq : (box34449_4_gram6_run8.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_4_gram6_run16 := by decide +kernel

private theorem box34449_4_gram6_run : box34449_4_gram5_left.bind (run row34449Orientation.signs 18 0x706460727062768176407140706460728793709390737681903173987194879390439431) = box34449_4_gram6_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x706460727062768176407140706460728793709390737681903173987194879390439431 box34449_4_gram6_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x7064607270627681764071407064607287937093 box34449_4_gram6_run8_eq (box34449_4_gram6_run16_eq))

def box34449_4_gram6 : Tree 11 := .close 18 0x706460727062768176407140706460728793709390737681903173987194879390439431
private theorem box34449_4_gram6_checked : box34449_4_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram6_run (by decide +kernel)

private def box34449_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram5_right.bind (run row34449Orientation.signs 8 0x706460727062768171948793709394319031))).map Grid.toRows)
private def box34449_4_gram7_run0 : Option (Grid 11) := box34449_4_gram7_run0Rows.map Grid.ofRows
private theorem box34449_4_gram7_run0_eq : (box34449_4_gram5_right.bind (run row34449Orientation.signs 8 0x706460727062768171948793709394319031)) = box34449_4_gram7_run0 := by decide +kernel

private def box34449_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram7_run0.bind (run row34449Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34449_4_gram7_run8 : Option (Grid 11) := box34449_4_gram7_run8Rows.map Grid.ofRows
private theorem box34449_4_gram7_run8_eq : (box34449_4_gram7_run0.bind (run row34449Orientation.signs 1 0x7064)) = box34449_4_gram7_run8 := by decide +kernel

private theorem box34449_4_gram7_run : box34449_4_gram5_right.bind (run row34449Orientation.signs 9 0x706460727062768171948793709394319031) = box34449_4_gram7_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x706460727062768171948793709394319031 box34449_4_gram7_run0_eq (box34449_4_gram7_run8_eq)

def box34449_4_gram7 : Tree 11 := .close 9 0x706460727062768171948793709394319031
private theorem box34449_4_gram7_checked : box34449_4_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram7_run (by decide +kernel)

def box34449_4_gram5 : Tree 11 := .split 0 0x0 3 9 (-119471492268052) box34449_4_gram6 box34449_4_gram7
private theorem box34449_4_gram5_checked : box34449_4_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram5_run box34449_4_gram5_left_eq box34449_4_gram5_right_eq box34449_4_gram6_checked box34449_4_gram7_checked

def box34449_4_gram3 : Tree 11 := .split 0 0x0 3 9 (-145103347932144) box34449_4_gram4 box34449_4_gram5
private theorem box34449_4_gram3_checked : box34449_4_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram3_run box34449_4_gram3_left_eq box34449_4_gram3_right_eq box34449_4_gram4_checked box34449_4_gram5_checked

private def box34449_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram2_right.bind (run row34449Orientation.signs 1 0x9341))).map Grid.toRows)
private def box34449_4_gram8_run0 : Option (Grid 11) := box34449_4_gram8_run0Rows.map Grid.ofRows
private theorem box34449_4_gram8_run0_eq : (box34449_4_gram2_right.bind (run row34449Orientation.signs 1 0x9341)) = box34449_4_gram8_run0 := by decide +kernel

private theorem box34449_4_gram8_run : box34449_4_gram2_right.bind (run row34449Orientation.signs 1 0x9341) = box34449_4_gram8_run0 :=
  box34449_4_gram8_run0_eq

private def box34449_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram8_run0 0 0 3 9 (-139132955519668) false).map Grid.toRows)
private def box34449_4_gram8_left : Option (Grid 11) := box34449_4_gram8_leftRows.map Grid.ofRows
private theorem box34449_4_gram8_left_eq : splitChild? row34449Orientation.signs box34449_4_gram8_run0 0 0 3 9 (-139132955519668) false = box34449_4_gram8_left := by decide +kernel

private def box34449_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram8_run0 0 0 3 9 (-139132955519668) true).map Grid.toRows)
private def box34449_4_gram8_right : Option (Grid 11) := box34449_4_gram8_rightRows.map Grid.ofRows
private theorem box34449_4_gram8_right_eq : splitChild? row34449Orientation.signs box34449_4_gram8_run0 0 0 3 9 (-139132955519668) true = box34449_4_gram8_right := by decide +kernel

private def box34449_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram8_left.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a753864363726072849176819041327093878793947371437043a3987398a79587937593a953))).map Grid.toRows)
private def box34449_4_gram9_run0 : Option (Grid 11) := box34449_4_gram9_run0Rows.map Grid.ofRows
private theorem box34449_4_gram9_run0_eq : (box34449_4_gram8_left.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a753864363726072849176819041327093878793947371437043a3987398a79587937593a953)) = box34449_4_gram9_run0 := by decide +kernel

private def box34449_4_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram9_run0.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260728491768190413270938787939473))).map Grid.toRows)
private def box34449_4_gram9_run8 : Option (Grid 11) := box34449_4_gram9_run8Rows.map Grid.ofRows
private theorem box34449_4_gram9_run8_eq : (box34449_4_gram9_run0.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a7538643637260728491768190413270938787939473)) = box34449_4_gram9_run8 := by decide +kernel

private def box34449_4_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram9_run8.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a75386436372))).map Grid.toRows)
private def box34449_4_gram9_run16 : Option (Grid 11) := box34449_4_gram9_run16Rows.map Grid.ofRows
private theorem box34449_4_gram9_run16_eq : (box34449_4_gram9_run8.bind (run row34449Orientation.signs 8 0x208782a6706487938093a27382739073a75386436372)) = box34449_4_gram9_run16 := by decide +kernel

private def box34449_4_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram9_run16.bind (run row34449Orientation.signs 3 0x208782a67064))).map Grid.toRows)
private def box34449_4_gram9_run24 : Option (Grid 11) := box34449_4_gram9_run24Rows.map Grid.ofRows
private theorem box34449_4_gram9_run24_eq : (box34449_4_gram9_run16.bind (run row34449Orientation.signs 3 0x208782a67064)) = box34449_4_gram9_run24 := by decide +kernel

private theorem box34449_4_gram9_run : box34449_4_gram8_left.bind (run row34449Orientation.signs 27 0x208782a6706487938093a27382739073a753864363726072849176819041327093878793947371437043a3987398a79587937593a953) = box34449_4_gram9_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x208782a6706487938093a27382739073a753864363726072849176819041327093878793947371437043a3987398a79587937593a953 box34449_4_gram9_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x208782a6706487938093a27382739073a7538643637260728491768190413270938787939473 box34449_4_gram9_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x208782a6706487938093a27382739073a75386436372 box34449_4_gram9_run16_eq (box34449_4_gram9_run24_eq)))

def box34449_4_gram9 : Tree 11 := .close 27 0x208782a6706487938093a27382739073a753864363726072849176819041327093878793947371437043a3987398a79587937593a953
private theorem box34449_4_gram9_checked : box34449_4_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram9_run (by decide +kernel)

private def box34449_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram8_right.bind (run row34449Orientation.signs 4 0x8573a95376818793))).map Grid.toRows)
private def box34449_4_gram10_run0 : Option (Grid 11) := box34449_4_gram10_run0Rows.map Grid.ofRows
private theorem box34449_4_gram10_run0_eq : (box34449_4_gram8_right.bind (run row34449Orientation.signs 4 0x8573a95376818793)) = box34449_4_gram10_run0 := by decide +kernel

private theorem box34449_4_gram10_run : box34449_4_gram8_right.bind (run row34449Orientation.signs 4 0x8573a95376818793) = box34449_4_gram10_run0 :=
  box34449_4_gram10_run0_eq

private def box34449_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram10_run0 0 0 1 9 (68207780939866) false).map Grid.toRows)
private def box34449_4_gram10_left : Option (Grid 11) := box34449_4_gram10_leftRows.map Grid.ofRows
private theorem box34449_4_gram10_left_eq : splitChild? row34449Orientation.signs box34449_4_gram10_run0 0 0 1 9 (68207780939866) false = box34449_4_gram10_left := by decide +kernel

private def box34449_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram10_run0 0 0 1 9 (68207780939866) true).map Grid.toRows)
private def box34449_4_gram10_right : Option (Grid 11) := box34449_4_gram10_rightRows.map Grid.ofRows
private theorem box34449_4_gram10_right_eq : splitChild? row34449Orientation.signs box34449_4_gram10_run0 0 0 1 9 (68207780939866) true = box34449_4_gram10_right := by decide +kernel

private def box34449_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram10_left.bind (run row34449Orientation.signs 8 0x968196a8869196a5a9859674859190419431))).map Grid.toRows)
private def box34449_4_gram11_run0 : Option (Grid 11) := box34449_4_gram11_run0Rows.map Grid.ofRows
private theorem box34449_4_gram11_run0_eq : (box34449_4_gram10_left.bind (run row34449Orientation.signs 8 0x968196a8869196a5a9859674859190419431)) = box34449_4_gram11_run0 := by decide +kernel

private def box34449_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram11_run0.bind (run row34449Orientation.signs 1 0x9681))).map Grid.toRows)
private def box34449_4_gram11_run8 : Option (Grid 11) := box34449_4_gram11_run8Rows.map Grid.ofRows
private theorem box34449_4_gram11_run8_eq : (box34449_4_gram11_run0.bind (run row34449Orientation.signs 1 0x9681)) = box34449_4_gram11_run8 := by decide +kernel

private theorem box34449_4_gram11_run : box34449_4_gram10_left.bind (run row34449Orientation.signs 9 0x968196a8869196a5a9859674859190419431) = box34449_4_gram11_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x968196a8869196a5a9859674859190419431 box34449_4_gram11_run0_eq (box34449_4_gram11_run8_eq)

private def box34449_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram11_run8 0 0 3 9 (-116486296061814) false).map Grid.toRows)
private def box34449_4_gram11_left : Option (Grid 11) := box34449_4_gram11_leftRows.map Grid.ofRows
private theorem box34449_4_gram11_left_eq : splitChild? row34449Orientation.signs box34449_4_gram11_run8 0 0 3 9 (-116486296061814) false = box34449_4_gram11_left := by decide +kernel

private def box34449_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram11_run8 0 0 3 9 (-116486296061814) true).map Grid.toRows)
private def box34449_4_gram11_right : Option (Grid 11) := box34449_4_gram11_rightRows.map Grid.ofRows
private theorem box34449_4_gram11_right_eq : splitChild? row34449Orientation.signs box34449_4_gram11_run8 0 0 3 9 (-116486296061814) true = box34449_4_gram11_right := by decide +kernel

private def box34449_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram11_left.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a39873987194967487938093a953539194319031))).map Grid.toRows)
private def box34449_4_gram12_run0 : Option (Grid 11) := box34449_4_gram12_run0Rows.map Grid.ofRows
private theorem box34449_4_gram12_run0_eq : (box34449_4_gram11_left.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a39873987194967487938093a953539194319031)) = box34449_4_gram12_run0 := by decide +kernel

private def box34449_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram12_run0.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a3987398))).map Grid.toRows)
private def box34449_4_gram12_run8 : Option (Grid 11) := box34449_4_gram12_run8Rows.map Grid.ofRows
private theorem box34449_4_gram12_run8_eq : (box34449_4_gram12_run0.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a3987398)) = box34449_4_gram12_run8 := by decide +kernel

private def box34449_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram12_run8.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a953))).map Grid.toRows)
private def box34449_4_gram12_run16 : Option (Grid 11) := box34449_4_gram12_run16Rows.map Grid.ofRows
private theorem box34449_4_gram12_run16_eq : (box34449_4_gram12_run8.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a953)) = box34449_4_gram12_run16 := by decide +kernel

private def box34449_4_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram12_run16.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8))).map Grid.toRows)
private def box34449_4_gram12_run24 : Option (Grid 11) := box34449_4_gram12_run24Rows.map Grid.ofRows
private theorem box34449_4_gram12_run24_eq : (box34449_4_gram12_run16.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8)) = box34449_4_gram12_run24 := by decide +kernel

private def box34449_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram12_run24.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273))).map Grid.toRows)
private def box34449_4_gram12_run32 : Option (Grid 11) := box34449_4_gram12_run32Rows.map Grid.ofRows
private theorem box34449_4_gram12_run32_eq : (box34449_4_gram12_run24.bind (run row34449Orientation.signs 8 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273)) = box34449_4_gram12_run32 := by decide +kernel

private def box34449_4_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram12_run32.bind (run row34449Orientation.signs 8 0xa76276919681a281a2618261967086702160))).map Grid.toRows)
private def box34449_4_gram12_run40 : Option (Grid 11) := box34449_4_gram12_run40Rows.map Grid.ofRows
private theorem box34449_4_gram12_run40_eq : (box34449_4_gram12_run32.bind (run row34449Orientation.signs 8 0xa76276919681a281a2618261967086702160)) = box34449_4_gram12_run40 := by decide +kernel

private def box34449_4_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram12_run40.bind (run row34449Orientation.signs 1 0xa762))).map Grid.toRows)
private def box34449_4_gram12_run48 : Option (Grid 11) := box34449_4_gram12_run48Rows.map Grid.ofRows
private theorem box34449_4_gram12_run48_eq : (box34449_4_gram12_run40.bind (run row34449Orientation.signs 1 0xa762)) = box34449_4_gram12_run48 := by decide +kernel

private theorem box34449_4_gram12_run : box34449_4_gram11_left.bind (run row34449Orientation.signs 49 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a39873987194967487938093a953539194319031) = box34449_4_gram12_run48 :=
  run_from_eq row34449Orientation.signs 8 41 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a39873987194967487938093a953539194319031 box34449_4_gram12_run0_eq (run_from_eq row34449Orientation.signs 8 33 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a3987398 box34449_4_gram12_run8_eq (run_from_eq row34449Orientation.signs 8 25 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a953 box34449_4_gram12_run16_eq (run_from_eq row34449Orientation.signs 8 17 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8 box34449_4_gram12_run24_eq (run_from_eq row34449Orientation.signs 8 9 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273 box34449_4_gram12_run32_eq (run_from_eq row34449Orientation.signs 8 1 0xa76276919681a281a2618261967086702160 box34449_4_gram12_run40_eq (box34449_4_gram12_run48_eq))))))

def box34449_4_gram12 : Tree 11 := .close 49 0xa76276919681a281a261826196708670216076407140713086a5a165607470648273a75360727062659176816081327065a8a398967487937593809370939073a95370628691769160817180a798a39873987194967487938093a953539194319031
private theorem box34449_4_gram12_checked : box34449_4_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram12_run (by decide +kernel)

private def box34449_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram11_right.bind (run row34449Orientation.signs 8 0x70646072706276917194709394319031))).map Grid.toRows)
private def box34449_4_gram13_run0 : Option (Grid 11) := box34449_4_gram13_run0Rows.map Grid.ofRows
private theorem box34449_4_gram13_run0_eq : (box34449_4_gram11_right.bind (run row34449Orientation.signs 8 0x70646072706276917194709394319031)) = box34449_4_gram13_run0 := by decide +kernel

private theorem box34449_4_gram13_run : box34449_4_gram11_right.bind (run row34449Orientation.signs 8 0x70646072706276917194709394319031) = box34449_4_gram13_run0 :=
  box34449_4_gram13_run0_eq

def box34449_4_gram13 : Tree 11 := .close 8 0x70646072706276917194709394319031
private theorem box34449_4_gram13_checked : box34449_4_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram13_run (by decide +kernel)

def box34449_4_gram11 : Tree 11 := .split 9 0x968196a8869196a5a9859674859190419431 3 9 (-116486296061814) box34449_4_gram12 box34449_4_gram13
private theorem box34449_4_gram11_checked : box34449_4_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram11_run box34449_4_gram11_left_eq box34449_4_gram11_right_eq box34449_4_gram12_checked box34449_4_gram13_checked

private def box34449_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram10_right.bind (run row34449Orientation.signs 6 0x96a5a9858591819590419431))).map Grid.toRows)
private def box34449_4_gram14_run0 : Option (Grid 11) := box34449_4_gram14_run0Rows.map Grid.ofRows
private theorem box34449_4_gram14_run0_eq : (box34449_4_gram10_right.bind (run row34449Orientation.signs 6 0x96a5a9858591819590419431)) = box34449_4_gram14_run0 := by decide +kernel

private theorem box34449_4_gram14_run : box34449_4_gram10_right.bind (run row34449Orientation.signs 6 0x96a5a9858591819590419431) = box34449_4_gram14_run0 :=
  box34449_4_gram14_run0_eq

private def box34449_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram14_run0 0 0 3 9 (-116486296061814) false).map Grid.toRows)
private def box34449_4_gram14_left : Option (Grid 11) := box34449_4_gram14_leftRows.map Grid.ofRows
private theorem box34449_4_gram14_left_eq : splitChild? row34449Orientation.signs box34449_4_gram14_run0 0 0 3 9 (-116486296061814) false = box34449_4_gram14_left := by decide +kernel

private def box34449_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram14_run0 0 0 3 9 (-116486296061814) true).map Grid.toRows)
private def box34449_4_gram14_right : Option (Grid 11) := box34449_4_gram14_rightRows.map Grid.ofRows
private theorem box34449_4_gram14_right_eq : splitChild? row34449Orientation.signs box34449_4_gram14_run0 0 0 3 9 (-116486296061814) true = box34449_4_gram14_right := by decide +kernel

private def box34449_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram14_left.bind (run row34449Orientation.signs 8 0x807686a565948073708296725491968192818261867094702160764060748273907380736072706276816081879392738073704370627681608173988793809390419431))).map Grid.toRows)
private def box34449_4_gram15_run0 : Option (Grid 11) := box34449_4_gram15_run0Rows.map Grid.ofRows
private theorem box34449_4_gram15_run0_eq : (box34449_4_gram14_left.bind (run row34449Orientation.signs 8 0x807686a565948073708296725491968192818261867094702160764060748273907380736072706276816081879392738073704370627681608173988793809390419431)) = box34449_4_gram15_run0 := by decide +kernel

private def box34449_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram15_run0.bind (run row34449Orientation.signs 8 0x807686a5659480737082967254919681928182618670947021607640607482739073807360727062768160818793927380737043))).map Grid.toRows)
private def box34449_4_gram15_run8 : Option (Grid 11) := box34449_4_gram15_run8Rows.map Grid.ofRows
private theorem box34449_4_gram15_run8_eq : (box34449_4_gram15_run0.bind (run row34449Orientation.signs 8 0x807686a5659480737082967254919681928182618670947021607640607482739073807360727062768160818793927380737043)) = box34449_4_gram15_run8 := by decide +kernel

private def box34449_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram15_run8.bind (run row34449Orientation.signs 8 0x807686a56594807370829672549196819281826186709470216076406074827390738073))).map Grid.toRows)
private def box34449_4_gram15_run16 : Option (Grid 11) := box34449_4_gram15_run16Rows.map Grid.ofRows
private theorem box34449_4_gram15_run16_eq : (box34449_4_gram15_run8.bind (run row34449Orientation.signs 8 0x807686a56594807370829672549196819281826186709470216076406074827390738073)) = box34449_4_gram15_run16 := by decide +kernel

private def box34449_4_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram15_run16.bind (run row34449Orientation.signs 8 0x807686a565948073708296725491968192818261))).map Grid.toRows)
private def box34449_4_gram15_run24 : Option (Grid 11) := box34449_4_gram15_run24Rows.map Grid.ofRows
private theorem box34449_4_gram15_run24_eq : (box34449_4_gram15_run16.bind (run row34449Orientation.signs 8 0x807686a565948073708296725491968192818261)) = box34449_4_gram15_run24 := by decide +kernel

private def box34449_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram15_run24.bind (run row34449Orientation.signs 2 0x807686a5))).map Grid.toRows)
private def box34449_4_gram15_run32 : Option (Grid 11) := box34449_4_gram15_run32Rows.map Grid.ofRows
private theorem box34449_4_gram15_run32_eq : (box34449_4_gram15_run24.bind (run row34449Orientation.signs 2 0x807686a5)) = box34449_4_gram15_run32 := by decide +kernel

private theorem box34449_4_gram15_run : box34449_4_gram14_left.bind (run row34449Orientation.signs 34 0x807686a565948073708296725491968192818261867094702160764060748273907380736072706276816081879392738073704370627681608173988793809390419431) = box34449_4_gram15_run32 :=
  run_from_eq row34449Orientation.signs 8 26 0x807686a565948073708296725491968192818261867094702160764060748273907380736072706276816081879392738073704370627681608173988793809390419431 box34449_4_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 18 0x807686a5659480737082967254919681928182618670947021607640607482739073807360727062768160818793927380737043 box34449_4_gram15_run8_eq (run_from_eq row34449Orientation.signs 8 10 0x807686a56594807370829672549196819281826186709470216076406074827390738073 box34449_4_gram15_run16_eq (run_from_eq row34449Orientation.signs 8 2 0x807686a565948073708296725491968192818261 box34449_4_gram15_run24_eq (box34449_4_gram15_run32_eq))))

def box34449_4_gram15 : Tree 11 := .close 34 0x807686a565948073708296725491968192818261867094702160764060748273907380736072706276816081879392738073704370627681608173988793809390419431
private theorem box34449_4_gram15_checked : box34449_4_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram15_run (by decide +kernel)

private def box34449_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram14_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608196717640714071308610967470648093907360727062768160817195879375938093709394319031))).map Grid.toRows)
private def box34449_4_gram16_run0 : Option (Grid 11) := box34449_4_gram16_run0Rows.map Grid.ofRows
private theorem box34449_4_gram16_run0_eq : (box34449_4_gram14_right.bind (run row34449Orientation.signs 8 0x70646072706276919681608196717640714071308610967470648093907360727062768160817195879375938093709394319031)) = box34449_4_gram16_run0 := by decide +kernel

private def box34449_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram16_run0.bind (run row34449Orientation.signs 8 0x706460727062769196816081967176407140713086109674706480939073607270627681))).map Grid.toRows)
private def box34449_4_gram16_run8 : Option (Grid 11) := box34449_4_gram16_run8Rows.map Grid.ofRows
private theorem box34449_4_gram16_run8_eq : (box34449_4_gram16_run0.bind (run row34449Orientation.signs 8 0x706460727062769196816081967176407140713086109674706480939073607270627681)) = box34449_4_gram16_run8 := by decide +kernel

private def box34449_4_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram16_run8.bind (run row34449Orientation.signs 8 0x7064607270627691968160819671764071407130))).map Grid.toRows)
private def box34449_4_gram16_run16 : Option (Grid 11) := box34449_4_gram16_run16Rows.map Grid.ofRows
private theorem box34449_4_gram16_run16_eq : (box34449_4_gram16_run8.bind (run row34449Orientation.signs 8 0x7064607270627691968160819671764071407130)) = box34449_4_gram16_run16 := by decide +kernel

private def box34449_4_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram16_run16.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_4_gram16_run24 : Option (Grid 11) := box34449_4_gram16_run24Rows.map Grid.ofRows
private theorem box34449_4_gram16_run24_eq : (box34449_4_gram16_run16.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_4_gram16_run24 := by decide +kernel

private theorem box34449_4_gram16_run : box34449_4_gram14_right.bind (run row34449Orientation.signs 26 0x70646072706276919681608196717640714071308610967470648093907360727062768160817195879375938093709394319031) = box34449_4_gram16_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0x70646072706276919681608196717640714071308610967470648093907360727062768160817195879375938093709394319031 box34449_4_gram16_run0_eq (run_from_eq row34449Orientation.signs 8 10 0x706460727062769196816081967176407140713086109674706480939073607270627681 box34449_4_gram16_run8_eq (run_from_eq row34449Orientation.signs 8 2 0x7064607270627691968160819671764071407130 box34449_4_gram16_run16_eq (box34449_4_gram16_run24_eq)))

def box34449_4_gram16 : Tree 11 := .close 26 0x70646072706276919681608196717640714071308610967470648093907360727062768160817195879375938093709394319031
private theorem box34449_4_gram16_checked : box34449_4_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram16_run (by decide +kernel)

def box34449_4_gram14 : Tree 11 := .split 6 0x96a5a9858591819590419431 3 9 (-116486296061814) box34449_4_gram15 box34449_4_gram16
private theorem box34449_4_gram14_checked : box34449_4_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram14_run box34449_4_gram14_left_eq box34449_4_gram14_right_eq box34449_4_gram15_checked box34449_4_gram16_checked

def box34449_4_gram10 : Tree 11 := .split 4 0x8573a95376818793 1 9 (68207780939866) box34449_4_gram11 box34449_4_gram14
private theorem box34449_4_gram10_checked : box34449_4_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram10_run box34449_4_gram10_left_eq box34449_4_gram10_right_eq box34449_4_gram11_checked box34449_4_gram14_checked

def box34449_4_gram8 : Tree 11 := .split 1 0x9341 3 9 (-139132955519668) box34449_4_gram9 box34449_4_gram10
private theorem box34449_4_gram8_checked : box34449_4_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram8_run box34449_4_gram8_left_eq box34449_4_gram8_right_eq box34449_4_gram9_checked box34449_4_gram10_checked

def box34449_4_gram2 : Tree 11 := .split 1 0x9083 1 9 (42575925275774) box34449_4_gram3 box34449_4_gram8
private theorem box34449_4_gram2_checked : box34449_4_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram2_run box34449_4_gram2_left_eq box34449_4_gram2_right_eq box34449_4_gram3_checked box34449_4_gram8_checked

private def box34449_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram1_right.bind (run row34449Orientation.signs 5 0x71958793759392739073))).map Grid.toRows)
private def box34449_4_gram17_run0 : Option (Grid 11) := box34449_4_gram17_run0Rows.map Grid.ofRows
private theorem box34449_4_gram17_run0_eq : (box34449_4_gram1_right.bind (run row34449Orientation.signs 5 0x71958793759392739073)) = box34449_4_gram17_run0 := by decide +kernel

private theorem box34449_4_gram17_run : box34449_4_gram1_right.bind (run row34449Orientation.signs 5 0x71958793759392739073) = box34449_4_gram17_run0 :=
  box34449_4_gram17_run0_eq

private def box34449_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram17_run0 0 0 1 9 (42575925275774) false).map Grid.toRows)
private def box34449_4_gram17_left : Option (Grid 11) := box34449_4_gram17_leftRows.map Grid.ofRows
private theorem box34449_4_gram17_left_eq : splitChild? row34449Orientation.signs box34449_4_gram17_run0 0 0 1 9 (42575925275774) false = box34449_4_gram17_left := by decide +kernel

private def box34449_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram17_run0 0 0 1 9 (42575925275774) true).map Grid.toRows)
private def box34449_4_gram17_right : Option (Grid 11) := box34449_4_gram17_rightRows.map Grid.ofRows
private theorem box34449_4_gram17_right_eq : splitChild? row34449Orientation.signs box34449_4_gram17_run0 0 0 1 9 (42575925275774) true = box34449_4_gram17_right := by decide +kernel

private def box34449_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram17_left.bind (run row34449Orientation.signs 8 0x8761762121303210219671959674765387916591968196419431))).map Grid.toRows)
private def box34449_4_gram18_run0 : Option (Grid 11) := box34449_4_gram18_run0Rows.map Grid.ofRows
private theorem box34449_4_gram18_run0_eq : (box34449_4_gram17_left.bind (run row34449Orientation.signs 8 0x8761762121303210219671959674765387916591968196419431)) = box34449_4_gram18_run0 := by decide +kernel

private def box34449_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram18_run0.bind (run row34449Orientation.signs 5 0x87617621213032102196))).map Grid.toRows)
private def box34449_4_gram18_run8 : Option (Grid 11) := box34449_4_gram18_run8Rows.map Grid.ofRows
private theorem box34449_4_gram18_run8_eq : (box34449_4_gram18_run0.bind (run row34449Orientation.signs 5 0x87617621213032102196)) = box34449_4_gram18_run8 := by decide +kernel

private theorem box34449_4_gram18_run : box34449_4_gram17_left.bind (run row34449Orientation.signs 13 0x8761762121303210219671959674765387916591968196419431) = box34449_4_gram18_run8 :=
  run_from_eq row34449Orientation.signs 8 5 0x8761762121303210219671959674765387916591968196419431 box34449_4_gram18_run0_eq (box34449_4_gram18_run8_eq)

def box34449_4_gram18 : Tree 11 := .close 13 0x8761762121303210219671959674765387916591968196419431
private theorem box34449_4_gram18_checked : box34449_4_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram18_run (by decide +kernel)

private def box34449_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram17_right.bind (run row34449Orientation.signs 2 0x90519431))).map Grid.toRows)
private def box34449_4_gram19_run0 : Option (Grid 11) := box34449_4_gram19_run0Rows.map Grid.ofRows
private theorem box34449_4_gram19_run0_eq : (box34449_4_gram17_right.bind (run row34449Orientation.signs 2 0x90519431)) = box34449_4_gram19_run0 := by decide +kernel

private theorem box34449_4_gram19_run : box34449_4_gram17_right.bind (run row34449Orientation.signs 2 0x90519431) = box34449_4_gram19_run0 :=
  box34449_4_gram19_run0_eq

private def box34449_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram19_run0 0 0 3 9 (-42575925275775) false).map Grid.toRows)
private def box34449_4_gram19_left : Option (Grid 11) := box34449_4_gram19_leftRows.map Grid.ofRows
private theorem box34449_4_gram19_left_eq : splitChild? row34449Orientation.signs box34449_4_gram19_run0 0 0 3 9 (-42575925275775) false = box34449_4_gram19_left := by decide +kernel

private def box34449_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram19_run0 0 0 3 9 (-42575925275775) true).map Grid.toRows)
private def box34449_4_gram19_right : Option (Grid 11) := box34449_4_gram19_rightRows.map Grid.ofRows
private theorem box34449_4_gram19_right_eq : splitChild? row34449Orientation.signs box34449_4_gram19_run0 0 0 3 9 (-42575925275775) true = box34449_4_gram19_right := by decide +kernel

private def box34449_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram19_left.bind (run row34449Orientation.signs 8 0x7064607270627691968196718671964076407140967470646072768170938791903187939043))).map Grid.toRows)
private def box34449_4_gram20_run0 : Option (Grid 11) := box34449_4_gram20_run0Rows.map Grid.ofRows
private theorem box34449_4_gram20_run0_eq : (box34449_4_gram19_left.bind (run row34449Orientation.signs 8 0x7064607270627691968196718671964076407140967470646072768170938791903187939043)) = box34449_4_gram20_run0 := by decide +kernel

private def box34449_4_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram20_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681967186719640764071409674))).map Grid.toRows)
private def box34449_4_gram20_run8 : Option (Grid 11) := box34449_4_gram20_run8Rows.map Grid.ofRows
private theorem box34449_4_gram20_run8_eq : (box34449_4_gram20_run0.bind (run row34449Orientation.signs 8 0x70646072706276919681967186719640764071409674)) = box34449_4_gram20_run8 := by decide +kernel

private def box34449_4_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram20_run8.bind (run row34449Orientation.signs 3 0x706460727062))).map Grid.toRows)
private def box34449_4_gram20_run16 : Option (Grid 11) := box34449_4_gram20_run16Rows.map Grid.ofRows
private theorem box34449_4_gram20_run16_eq : (box34449_4_gram20_run8.bind (run row34449Orientation.signs 3 0x706460727062)) = box34449_4_gram20_run16 := by decide +kernel

private theorem box34449_4_gram20_run : box34449_4_gram19_left.bind (run row34449Orientation.signs 19 0x7064607270627691968196718671964076407140967470646072768170938791903187939043) = box34449_4_gram20_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x7064607270627691968196718671964076407140967470646072768170938791903187939043 box34449_4_gram20_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x70646072706276919681967186719640764071409674 box34449_4_gram20_run8_eq (box34449_4_gram20_run16_eq))

def box34449_4_gram20 : Tree 11 := .close 19 0x7064607270627691968196718671964076407140967470646072768170938791903187939043
private theorem box34449_4_gram20_checked : box34449_4_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram20_run (by decide +kernel)

private def box34449_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram19_right.bind (run row34449Orientation.signs 5 0x90747093907394319031))).map Grid.toRows)
private def box34449_4_gram21_run0 : Option (Grid 11) := box34449_4_gram21_run0Rows.map Grid.ofRows
private theorem box34449_4_gram21_run0_eq : (box34449_4_gram19_right.bind (run row34449Orientation.signs 5 0x90747093907394319031)) = box34449_4_gram21_run0 := by decide +kernel

private theorem box34449_4_gram21_run : box34449_4_gram19_right.bind (run row34449Orientation.signs 5 0x90747093907394319031) = box34449_4_gram21_run0 :=
  box34449_4_gram21_run0_eq

def box34449_4_gram21 : Tree 11 := .close 5 0x90747093907394319031
private theorem box34449_4_gram21_checked : box34449_4_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram21_run (by decide +kernel)

def box34449_4_gram19 : Tree 11 := .split 2 0x90519431 3 9 (-42575925275775) box34449_4_gram20 box34449_4_gram21
private theorem box34449_4_gram19_checked : box34449_4_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram19_run box34449_4_gram19_left_eq box34449_4_gram19_right_eq box34449_4_gram20_checked box34449_4_gram21_checked

def box34449_4_gram17 : Tree 11 := .split 5 0x71958793759392739073 1 9 (42575925275774) box34449_4_gram18 box34449_4_gram19
private theorem box34449_4_gram17_checked : box34449_4_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram17_run box34449_4_gram17_left_eq box34449_4_gram17_right_eq box34449_4_gram18_checked box34449_4_gram19_checked

def box34449_4_gram1 : Tree 11 := .split 0 0x0 3 9 (-93839636603959) box34449_4_gram2 box34449_4_gram17
private theorem box34449_4_gram1_checked : box34449_4_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram1_run box34449_4_gram1_left_eq box34449_4_gram1_right_eq box34449_4_gram2_checked box34449_4_gram17_checked

private theorem box34449_4_gram22_run : box34449_4_gram0_right.bind (run row34449Orientation.signs 0 0x0) = box34449_4_gram0_right :=
  run_from_zero row34449Orientation.signs 0 box34449_4_gram0_right

private def box34449_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram0_right 0 0 3 9 (-80634719040289) false).map Grid.toRows)
private def box34449_4_gram22_left : Option (Grid 11) := box34449_4_gram22_leftRows.map Grid.ofRows
private theorem box34449_4_gram22_left_eq : splitChild? row34449Orientation.signs box34449_4_gram0_right 0 0 3 9 (-80634719040289) false = box34449_4_gram22_left := by decide +kernel

private def box34449_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram0_right 0 0 3 9 (-80634719040289) true).map Grid.toRows)
private def box34449_4_gram22_right : Option (Grid 11) := box34449_4_gram22_rightRows.map Grid.ofRows
private theorem box34449_4_gram22_right_eq : splitChild? row34449Orientation.signs box34449_4_gram0_right 0 0 3 9 (-80634719040289) true = box34449_4_gram22_right := by decide +kernel

private theorem box34449_4_gram23_run : box34449_4_gram22_left.bind (run row34449Orientation.signs 0 0x0) = box34449_4_gram22_left :=
  run_from_zero row34449Orientation.signs 0 box34449_4_gram22_left

private def box34449_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram22_left 0 0 1 9 (138726749031967) false).map Grid.toRows)
private def box34449_4_gram23_left : Option (Grid 11) := box34449_4_gram23_leftRows.map Grid.ofRows
private theorem box34449_4_gram23_left_eq : splitChild? row34449Orientation.signs box34449_4_gram22_left 0 0 1 9 (138726749031967) false = box34449_4_gram23_left := by decide +kernel

private def box34449_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram22_left 0 0 1 9 (138726749031967) true).map Grid.toRows)
private def box34449_4_gram23_right : Option (Grid 11) := box34449_4_gram23_rightRows.map Grid.ofRows
private theorem box34449_4_gram23_right_eq : splitChild? row34449Orientation.signs box34449_4_gram22_left 0 0 1 9 (138726749031967) true = box34449_4_gram23_right := by decide +kernel

private def box34449_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram23_left.bind (run row34449Orientation.signs 6 0x5041a1955491a98193419431))).map Grid.toRows)
private def box34449_4_gram24_run0 : Option (Grid 11) := box34449_4_gram24_run0Rows.map Grid.ofRows
private theorem box34449_4_gram24_run0_eq : (box34449_4_gram23_left.bind (run row34449Orientation.signs 6 0x5041a1955491a98193419431)) = box34449_4_gram24_run0 := by decide +kernel

private theorem box34449_4_gram24_run : box34449_4_gram23_left.bind (run row34449Orientation.signs 6 0x5041a1955491a98193419431) = box34449_4_gram24_run0 :=
  box34449_4_gram24_run0_eq

private def box34449_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram24_run0 0 0 3 9 (-116950137096031) false).map Grid.toRows)
private def box34449_4_gram24_left : Option (Grid 11) := box34449_4_gram24_leftRows.map Grid.ofRows
private theorem box34449_4_gram24_left_eq : splitChild? row34449Orientation.signs box34449_4_gram24_run0 0 0 3 9 (-116950137096031) false = box34449_4_gram24_left := by decide +kernel

private def box34449_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram24_run0 0 0 3 9 (-116950137096031) true).map Grid.toRows)
private def box34449_4_gram24_right : Option (Grid 11) := box34449_4_gram24_rightRows.map Grid.ofRows
private theorem box34449_4_gram24_right_eq : splitChild? row34449Orientation.signs box34449_4_gram24_run0 0 0 3 9 (-116950137096031) true = box34449_4_gram24_right := by decide +kernel

private def box34449_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram24_left.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a95380437043706276816081904184909430a398739887938093908390419431))).map Grid.toRows)
private def box34449_4_gram25_run0 : Option (Grid 11) := box34449_4_gram25_run0Rows.map Grid.ofRows
private theorem box34449_4_gram25_run0_eq : (box34449_4_gram24_left.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a95380437043706276816081904184909430a398739887938093908390419431)) = box34449_4_gram25_run0 := by decide +kernel

private def box34449_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram25_run0.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a9538043704370627681608190418490))).map Grid.toRows)
private def box34449_4_gram25_run8 : Option (Grid 11) := box34449_4_gram25_run8Rows.map Grid.ofRows
private theorem box34449_4_gram25_run8_eq : (box34449_4_gram25_run0.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a9538043704370627681608190418490)) = box34449_4_gram25_run8 := by decide +kernel

private def box34449_4_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram25_run8.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430))).map Grid.toRows)
private def box34449_4_gram25_run16 : Option (Grid 11) := box34449_4_gram25_run16Rows.map Grid.ofRows
private theorem box34449_4_gram25_run16_eq : (box34449_4_gram25_run8.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430)) = box34449_4_gram25_run16 := by decide +kernel

private def box34449_4_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram25_run16.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a19560748273807381436072706276818790))).map Grid.toRows)
private def box34449_4_gram25_run24 : Option (Grid 11) := box34449_4_gram25_run24Rows.map Grid.ofRows
private theorem box34449_4_gram25_run24_eq : (box34449_4_gram25_run16.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a19560748273807381436072706276818790)) = box34449_4_gram25_run24 := by decide +kernel

private def box34449_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram25_run24.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a195))).map Grid.toRows)
private def box34449_4_gram25_run32 : Option (Grid 11) := box34449_4_gram25_run32Rows.map Grid.ofRows
private theorem box34449_4_gram25_run32_eq : (box34449_4_gram25_run24.bind (run row34449Orientation.signs 8 0x8072873282a1a261826187903270216086408610a195)) = box34449_4_gram25_run32 := by decide +kernel

private def box34449_4_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram25_run32.bind (run row34449Orientation.signs 3 0x8072873282a1))).map Grid.toRows)
private def box34449_4_gram25_run40 : Option (Grid 11) := box34449_4_gram25_run40Rows.map Grid.ofRows
private theorem box34449_4_gram25_run40_eq : (box34449_4_gram25_run32.bind (run row34449Orientation.signs 3 0x8072873282a1)) = box34449_4_gram25_run40 := by decide +kernel

private theorem box34449_4_gram25_run : box34449_4_gram24_left.bind (run row34449Orientation.signs 43 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a95380437043706276816081904184909430a398739887938093908390419431) = box34449_4_gram25_run40 :=
  run_from_eq row34449Orientation.signs 8 35 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a95380437043706276816081904184909430a398739887938093908390419431 box34449_4_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 27 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a9538043704370627681608190418490 box34449_4_gram25_run8_eq (run_from_eq row34449Orientation.signs 8 19 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430 box34449_4_gram25_run16_eq (run_from_eq row34449Orientation.signs 8 11 0x8072873282a1a261826187903270216086408610a19560748273807381436072706276818790 box34449_4_gram25_run24_eq (run_from_eq row34449Orientation.signs 8 3 0x8072873282a1a261826187903270216086408610a195 box34449_4_gram25_run32_eq (box34449_4_gram25_run40_eq)))))

def box34449_4_gram25 : Tree 11 := .close 43 0x8072873282a1a261826187903270216086408610a1956074827380738143607270627681879084909470706276816081904187909430a95380437043706276816081904184909430a398739887938093908390419431
private theorem box34449_4_gram25_checked : box34449_4_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram25_run (by decide +kernel)

private def box34449_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram24_right.bind (run row34449Orientation.signs 5 0x85738273768187937593))).map Grid.toRows)
private def box34449_4_gram26_run0 : Option (Grid 11) := box34449_4_gram26_run0Rows.map Grid.ofRows
private theorem box34449_4_gram26_run0_eq : (box34449_4_gram24_right.bind (run row34449Orientation.signs 5 0x85738273768187937593)) = box34449_4_gram26_run0 := by decide +kernel

private theorem box34449_4_gram26_run : box34449_4_gram24_right.bind (run row34449Orientation.signs 5 0x85738273768187937593) = box34449_4_gram26_run0 :=
  box34449_4_gram26_run0_eq

private def box34449_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram26_run0 0 0 1 9 (116283192817963) false).map Grid.toRows)
private def box34449_4_gram26_left : Option (Grid 11) := box34449_4_gram26_leftRows.map Grid.ofRows
private theorem box34449_4_gram26_left_eq : splitChild? row34449Orientation.signs box34449_4_gram26_run0 0 0 1 9 (116283192817963) false = box34449_4_gram26_left := by decide +kernel

private def box34449_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram26_run0 0 0 1 9 (116283192817963) true).map Grid.toRows)
private def box34449_4_gram26_right : Option (Grid 11) := box34449_4_gram26_rightRows.map Grid.ofRows
private theorem box34449_4_gram26_right_eq : splitChild? row34449Orientation.signs box34449_4_gram26_run0 0 0 1 9 (116283192817963) true = box34449_4_gram26_right := by decide +kernel

private def box34449_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram26_left.bind (run row34449Orientation.signs 7 0xa98190515041a7988195a9855491))).map Grid.toRows)
private def box34449_4_gram27_run0 : Option (Grid 11) := box34449_4_gram27_run0Rows.map Grid.ofRows
private theorem box34449_4_gram27_run0_eq : (box34449_4_gram26_left.bind (run row34449Orientation.signs 7 0xa98190515041a7988195a9855491)) = box34449_4_gram27_run0 := by decide +kernel

private theorem box34449_4_gram27_run : box34449_4_gram26_left.bind (run row34449Orientation.signs 7 0xa98190515041a7988195a9855491) = box34449_4_gram27_run0 :=
  box34449_4_gram27_run0_eq

private def box34449_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram27_run0 0 0 3 9 (-98792428068160) false).map Grid.toRows)
private def box34449_4_gram27_left : Option (Grid 11) := box34449_4_gram27_leftRows.map Grid.ofRows
private theorem box34449_4_gram27_left_eq : splitChild? row34449Orientation.signs box34449_4_gram27_run0 0 0 3 9 (-98792428068160) false = box34449_4_gram27_left := by decide +kernel

private def box34449_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram27_run0 0 0 3 9 (-98792428068160) true).map Grid.toRows)
private def box34449_4_gram27_right : Option (Grid 11) := box34449_4_gram27_rightRows.map Grid.ofRows
private theorem box34449_4_gram27_right_eq : splitChild? row34449Orientation.signs box34449_4_gram27_run0 0 0 3 9 (-98792428068160) true = box34449_4_gram27_right := by decide +kernel

private def box34449_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram27_left.bind (run row34449Orientation.signs 8 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a565748793859375938093549190419431))).map Grid.toRows)
private def box34449_4_gram28_run0 : Option (Grid 11) := box34449_4_gram28_run0Rows.map Grid.ofRows
private theorem box34449_4_gram28_run0_eq : (box34449_4_gram27_left.bind (run row34449Orientation.signs 8 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a565748793859375938093549190419431)) = box34449_4_gram28_run0 := by decide +kernel

private def box34449_4_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram28_run0.bind (run row34449Orientation.signs 8 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a5))).map Grid.toRows)
private def box34449_4_gram28_run8 : Option (Grid 11) := box34449_4_gram28_run8Rows.map Grid.ofRows
private theorem box34449_4_gram28_run8_eq : (box34449_4_gram28_run0.bind (run row34449Orientation.signs 8 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a5)) = box34449_4_gram28_run8 := by decide +kernel

private def box34449_4_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram28_run8.bind (run row34449Orientation.signs 8 0xa762a281a2618261867021607640762086a5a195657460748273a953))).map Grid.toRows)
private def box34449_4_gram28_run16 : Option (Grid 11) := box34449_4_gram28_run16Rows.map Grid.ofRows
private theorem box34449_4_gram28_run16_eq : (box34449_4_gram28_run8.bind (run row34449Orientation.signs 8 0xa762a281a2618261867021607640762086a5a195657460748273a953)) = box34449_4_gram28_run16 := by decide +kernel

private def box34449_4_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram28_run16.bind (run row34449Orientation.signs 6 0xa762a281a261826186702160))).map Grid.toRows)
private def box34449_4_gram28_run24 : Option (Grid 11) := box34449_4_gram28_run24Rows.map Grid.ofRows
private theorem box34449_4_gram28_run24_eq : (box34449_4_gram28_run16.bind (run row34449Orientation.signs 6 0xa762a281a261826186702160)) = box34449_4_gram28_run24 := by decide +kernel

private theorem box34449_4_gram28_run : box34449_4_gram27_left.bind (run row34449Orientation.signs 30 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a565748793859375938093549190419431) = box34449_4_gram28_run24 :=
  run_from_eq row34449Orientation.signs 8 22 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a565748793859375938093549190419431 box34449_4_gram28_run0_eq (run_from_eq row34449Orientation.signs 8 14 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a5 box34449_4_gram28_run8_eq (run_from_eq row34449Orientation.signs 8 6 0xa762a281a2618261867021607640762086a5a195657460748273a953 box34449_4_gram28_run16_eq (box34449_4_gram28_run24_eq)))

def box34449_4_gram28 : Tree 11 := .close 30 0xa762a281a2618261867021607640762086a5a195657460748273a953a7536072706276816081a398539886a565748793859375938093549190419431
private theorem box34449_4_gram28_checked : box34449_4_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram28_run (by decide +kernel)

private def box34449_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram27_right.bind (run row34449Orientation.signs 8 0x607276816081803186a57195657487938593759380937093549194319031))).map Grid.toRows)
private def box34449_4_gram29_run0 : Option (Grid 11) := box34449_4_gram29_run0Rows.map Grid.ofRows
private theorem box34449_4_gram29_run0_eq : (box34449_4_gram27_right.bind (run row34449Orientation.signs 8 0x607276816081803186a57195657487938593759380937093549194319031)) = box34449_4_gram29_run0 := by decide +kernel

private def box34449_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram29_run0.bind (run row34449Orientation.signs 7 0x607276816081803186a571956574))).map Grid.toRows)
private def box34449_4_gram29_run8 : Option (Grid 11) := box34449_4_gram29_run8Rows.map Grid.ofRows
private theorem box34449_4_gram29_run8_eq : (box34449_4_gram29_run0.bind (run row34449Orientation.signs 7 0x607276816081803186a571956574)) = box34449_4_gram29_run8 := by decide +kernel

private theorem box34449_4_gram29_run : box34449_4_gram27_right.bind (run row34449Orientation.signs 15 0x607276816081803186a57195657487938593759380937093549194319031) = box34449_4_gram29_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x607276816081803186a57195657487938593759380937093549194319031 box34449_4_gram29_run0_eq (box34449_4_gram29_run8_eq)

def box34449_4_gram29 : Tree 11 := .close 15 0x607276816081803186a57195657487938593759380937093549194319031
private theorem box34449_4_gram29_checked : box34449_4_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram29_run (by decide +kernel)

def box34449_4_gram27 : Tree 11 := .split 7 0xa98190515041a7988195a9855491 3 9 (-98792428068160) box34449_4_gram28 box34449_4_gram29
private theorem box34449_4_gram27_checked : box34449_4_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram27_run box34449_4_gram27_left_eq box34449_4_gram27_right_eq box34449_4_gram28_checked box34449_4_gram29_checked

private def box34449_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram26_right.bind (run row34449Orientation.signs 8 0x6120608721868093706286a160819051504186a5a195657480935491a9819451905190419431))).map Grid.toRows)
private def box34449_4_gram30_run0 : Option (Grid 11) := box34449_4_gram30_run0Rows.map Grid.ofRows
private theorem box34449_4_gram30_run0_eq : (box34449_4_gram26_right.bind (run row34449Orientation.signs 8 0x6120608721868093706286a160819051504186a5a195657480935491a9819451905190419431)) = box34449_4_gram30_run0 := by decide +kernel

private def box34449_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram30_run0.bind (run row34449Orientation.signs 8 0x6120608721868093706286a160819051504186a5a195))).map Grid.toRows)
private def box34449_4_gram30_run8 : Option (Grid 11) := box34449_4_gram30_run8Rows.map Grid.ofRows
private theorem box34449_4_gram30_run8_eq : (box34449_4_gram30_run0.bind (run row34449Orientation.signs 8 0x6120608721868093706286a160819051504186a5a195)) = box34449_4_gram30_run8 := by decide +kernel

private def box34449_4_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram30_run8.bind (run row34449Orientation.signs 3 0x612060872186))).map Grid.toRows)
private def box34449_4_gram30_run16 : Option (Grid 11) := box34449_4_gram30_run16Rows.map Grid.ofRows
private theorem box34449_4_gram30_run16_eq : (box34449_4_gram30_run8.bind (run row34449Orientation.signs 3 0x612060872186)) = box34449_4_gram30_run16 := by decide +kernel

private theorem box34449_4_gram30_run : box34449_4_gram26_right.bind (run row34449Orientation.signs 19 0x6120608721868093706286a160819051504186a5a195657480935491a9819451905190419431) = box34449_4_gram30_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x6120608721868093706286a160819051504186a5a195657480935491a9819451905190419431 box34449_4_gram30_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x6120608721868093706286a160819051504186a5a195 box34449_4_gram30_run8_eq (box34449_4_gram30_run16_eq))

def box34449_4_gram30 : Tree 11 := .close 19 0x6120608721868093706286a160819051504186a5a195657480935491a9819451905190419431
private theorem box34449_4_gram30_checked : box34449_4_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram30_run (by decide +kernel)

def box34449_4_gram26 : Tree 11 := .split 5 0x85738273768187937593 1 9 (116283192817963) box34449_4_gram27 box34449_4_gram30
private theorem box34449_4_gram26_checked : box34449_4_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram26_run box34449_4_gram26_left_eq box34449_4_gram26_right_eq box34449_4_gram27_checked box34449_4_gram30_checked

def box34449_4_gram24 : Tree 11 := .split 6 0x5041a1955491a98193419431 3 9 (-116950137096031) box34449_4_gram25 box34449_4_gram26
private theorem box34449_4_gram24_checked : box34449_4_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram24_run box34449_4_gram24_left_eq box34449_4_gram24_right_eq box34449_4_gram25_checked box34449_4_gram26_checked

private def box34449_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram23_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_4_gram31_run0 : Option (Grid 11) := box34449_4_gram31_run0Rows.map Grid.ofRows
private theorem box34449_4_gram31_run0_eq : (box34449_4_gram23_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_4_gram31_run0 := by decide +kernel

private theorem box34449_4_gram31_run : box34449_4_gram23_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_4_gram31_run0 :=
  box34449_4_gram31_run0_eq

def box34449_4_gram31 : Tree 11 := .close 1 0x9031
private theorem box34449_4_gram31_checked : box34449_4_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram31_run (by decide +kernel)

def box34449_4_gram23 : Tree 11 := .split 0 0x0 1 9 (138726749031967) box34449_4_gram24 box34449_4_gram31
private theorem box34449_4_gram23_checked : box34449_4_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram23_run box34449_4_gram23_left_eq box34449_4_gram23_right_eq box34449_4_gram24_checked box34449_4_gram31_checked

private def box34449_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram22_right.bind (run row34449Orientation.signs 5 0x50735297759392739073))).map Grid.toRows)
private def box34449_4_gram32_run0 : Option (Grid 11) := box34449_4_gram32_run0Rows.map Grid.ofRows
private theorem box34449_4_gram32_run0_eq : (box34449_4_gram22_right.bind (run row34449Orientation.signs 5 0x50735297759392739073)) = box34449_4_gram32_run0 := by decide +kernel

private theorem box34449_4_gram32_run : box34449_4_gram22_right.bind (run row34449Orientation.signs 5 0x50735297759392739073) = box34449_4_gram32_run0 :=
  box34449_4_gram32_run0_eq

private def box34449_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram32_run0 0 0 1 9 (145103347932143) false).map Grid.toRows)
private def box34449_4_gram32_left : Option (Grid 11) := box34449_4_gram32_leftRows.map Grid.ofRows
private theorem box34449_4_gram32_left_eq : splitChild? row34449Orientation.signs box34449_4_gram32_run0 0 0 1 9 (145103347932143) false = box34449_4_gram32_left := by decide +kernel

private def box34449_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram32_run0 0 0 1 9 (145103347932143) true).map Grid.toRows)
private def box34449_4_gram32_right : Option (Grid 11) := box34449_4_gram32_rightRows.map Grid.ofRows
private theorem box34449_4_gram32_right_eq : splitChild? row34449Orientation.signs box34449_4_gram32_run0 0 0 1 9 (145103347932143) true = box34449_4_gram32_right := by decide +kernel

private def box34449_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram32_left.bind (run row34449Orientation.signs 1 0x9051))).map Grid.toRows)
private def box34449_4_gram33_run0 : Option (Grid 11) := box34449_4_gram33_run0Rows.map Grid.ofRows
private theorem box34449_4_gram33_run0_eq : (box34449_4_gram32_left.bind (run row34449Orientation.signs 1 0x9051)) = box34449_4_gram33_run0 := by decide +kernel

private theorem box34449_4_gram33_run : box34449_4_gram32_left.bind (run row34449Orientation.signs 1 0x9051) = box34449_4_gram33_run0 :=
  box34449_4_gram33_run0_eq

private def box34449_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram33_run0 0 0 3 9 (-35973466493940) false).map Grid.toRows)
private def box34449_4_gram33_left : Option (Grid 11) := box34449_4_gram33_leftRows.map Grid.ofRows
private theorem box34449_4_gram33_left_eq : splitChild? row34449Orientation.signs box34449_4_gram33_run0 0 0 3 9 (-35973466493940) false = box34449_4_gram33_left := by decide +kernel

private def box34449_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram33_run0 0 0 3 9 (-35973466493940) true).map Grid.toRows)
private def box34449_4_gram33_right : Option (Grid 11) := box34449_4_gram33_rightRows.map Grid.ofRows
private theorem box34449_4_gram33_right_eq : splitChild? row34449Orientation.signs box34449_4_gram33_run0 0 0 3 9 (-35973466493940) true = box34449_4_gram33_right := by decide +kernel

private def box34449_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram33_left.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_4_gram34_run0 : Option (Grid 11) := box34449_4_gram34_run0Rows.map Grid.ofRows
private theorem box34449_4_gram34_run0_eq : (box34449_4_gram33_left.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_4_gram34_run0 := by decide +kernel

private theorem box34449_4_gram34_run : box34449_4_gram33_left.bind (run row34449Orientation.signs 2 0x85738793) = box34449_4_gram34_run0 :=
  box34449_4_gram34_run0_eq

private def box34449_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram34_run0 0 0 1 9 (119471492268051) false).map Grid.toRows)
private def box34449_4_gram34_left : Option (Grid 11) := box34449_4_gram34_leftRows.map Grid.ofRows
private theorem box34449_4_gram34_left_eq : splitChild? row34449Orientation.signs box34449_4_gram34_run0 0 0 1 9 (119471492268051) false = box34449_4_gram34_left := by decide +kernel

private def box34449_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram34_run0 0 0 1 9 (119471492268051) true).map Grid.toRows)
private def box34449_4_gram34_right : Option (Grid 11) := box34449_4_gram34_rightRows.map Grid.ofRows
private theorem box34449_4_gram34_right_eq : splitChild? row34449Orientation.signs box34449_4_gram34_run0 0 0 1 9 (119471492268051) true = box34449_4_gram34_right := by decide +kernel

private def box34449_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram34_left.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a981768186713290a19581957195a985709385919031))).map Grid.toRows)
private def box34449_4_gram35_run0 : Option (Grid 11) := box34449_4_gram35_run0Rows.map Grid.ofRows
private theorem box34449_4_gram35_run0_eq : (box34449_4_gram34_left.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a981768186713290a19581957195a985709385919031)) = box34449_4_gram35_run0 := by decide +kernel

private def box34449_4_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram35_run0.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a98176818671))).map Grid.toRows)
private def box34449_4_gram35_run8 : Option (Grid 11) := box34449_4_gram35_run8Rows.map Grid.ofRows
private theorem box34449_4_gram35_run8_eq : (box34449_4_gram35_run0.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a98176818671)) = box34449_4_gram35_run8 := by decide +kernel

private def box34449_4_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram35_run8.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a1957093))).map Grid.toRows)
private def box34449_4_gram35_run16 : Option (Grid 11) := box34449_4_gram35_run16Rows.map Grid.ofRows
private theorem box34449_4_gram35_run16_eq : (box34449_4_gram35_run8.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a1957093)) = box34449_4_gram35_run16 := by decide +kernel

private def box34449_4_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram35_run16.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291))).map Grid.toRows)
private def box34449_4_gram35_run24 : Option (Grid 11) := box34449_4_gram35_run24Rows.map Grid.ofRows
private theorem box34449_4_gram35_run24_eq : (box34449_4_gram35_run16.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291)) = box34449_4_gram35_run24 := by decide +kernel

private def box34449_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram35_run24.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5))).map Grid.toRows)
private def box34449_4_gram35_run32 : Option (Grid 11) := box34449_4_gram35_run32Rows.map Grid.ofRows
private theorem box34449_4_gram35_run32_eq : (box34449_4_gram35_run24.bind (run row34449Orientation.signs 8 0xa783a762a281a261826186217640213082a5)) = box34449_4_gram35_run32 := by decide +kernel

private def box34449_4_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram35_run32.bind (run row34449Orientation.signs 1 0xa783))).map Grid.toRows)
private def box34449_4_gram35_run40 : Option (Grid 11) := box34449_4_gram35_run40Rows.map Grid.ofRows
private theorem box34449_4_gram35_run40_eq : (box34449_4_gram35_run32.bind (run row34449Orientation.signs 1 0xa783)) = box34449_4_gram35_run40 := by decide +kernel

private theorem box34449_4_gram35_run : box34449_4_gram34_left.bind (run row34449Orientation.signs 41 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a981768186713290a19581957195a985709385919031) = box34449_4_gram35_run40 :=
  run_from_eq row34449Orientation.signs 8 33 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a981768186713290a19581957195a985709385919031 box34449_4_gram35_run0_eq (run_from_eq row34449Orientation.signs 8 25 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a98176818671 box34449_4_gram35_run8_eq (run_from_eq row34449Orientation.signs 8 17 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a1957093 box34449_4_gram35_run16_eq (run_from_eq row34449Orientation.signs 8 9 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291 box34449_4_gram35_run24_eq (run_from_eq row34449Orientation.signs 8 1 0xa783a762a281a261826186217640213082a5 box34449_4_gram35_run32_eq (box34449_4_gram35_run40_eq)))))

def box34449_4_gram35 : Tree 11 := .close 41 0xa783a762a281a261826186217640213082a5a37582939273827360436072a762a291a2613290634021306310a795a195709392735273907360727032a981768186713290a19581957195a985709385919031
private theorem box34449_4_gram35_checked : box34449_4_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram35_run (by decide +kernel)

private def box34449_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram34_right.bind (run row34449Orientation.signs 8 0x873282612130321082a62186827386a1a2613270a19570545491a98194519431))).map Grid.toRows)
private def box34449_4_gram36_run0 : Option (Grid 11) := box34449_4_gram36_run0Rows.map Grid.ofRows
private theorem box34449_4_gram36_run0_eq : (box34449_4_gram34_right.bind (run row34449Orientation.signs 8 0x873282612130321082a62186827386a1a2613270a19570545491a98194519431)) = box34449_4_gram36_run0 := by decide +kernel

private def box34449_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram36_run0.bind (run row34449Orientation.signs 8 0x873282612130321082a62186827386a1))).map Grid.toRows)
private def box34449_4_gram36_run8 : Option (Grid 11) := box34449_4_gram36_run8Rows.map Grid.ofRows
private theorem box34449_4_gram36_run8_eq : (box34449_4_gram36_run0.bind (run row34449Orientation.signs 8 0x873282612130321082a62186827386a1)) = box34449_4_gram36_run8 := by decide +kernel

private theorem box34449_4_gram36_run : box34449_4_gram34_right.bind (run row34449Orientation.signs 16 0x873282612130321082a62186827386a1a2613270a19570545491a98194519431) = box34449_4_gram36_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x873282612130321082a62186827386a1a2613270a19570545491a98194519431 box34449_4_gram36_run0_eq (box34449_4_gram36_run8_eq)

def box34449_4_gram36 : Tree 11 := .close 16 0x873282612130321082a62186827386a1a2613270a19570545491a98194519431
private theorem box34449_4_gram36_checked : box34449_4_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram36_run (by decide +kernel)

def box34449_4_gram34 : Tree 11 := .split 2 0x85738793 1 9 (119471492268051) box34449_4_gram35 box34449_4_gram36
private theorem box34449_4_gram34_checked : box34449_4_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram34_run box34449_4_gram34_left_eq box34449_4_gram34_right_eq box34449_4_gram35_checked box34449_4_gram36_checked

private def box34449_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram33_right.bind (run row34449Orientation.signs 8 0x9732923132902130931032109074219370939273703232909273907394319031))).map Grid.toRows)
private def box34449_4_gram37_run0 : Option (Grid 11) := box34449_4_gram37_run0Rows.map Grid.ofRows
private theorem box34449_4_gram37_run0_eq : (box34449_4_gram33_right.bind (run row34449Orientation.signs 8 0x9732923132902130931032109074219370939273703232909273907394319031)) = box34449_4_gram37_run0 := by decide +kernel

private def box34449_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram37_run0.bind (run row34449Orientation.signs 8 0x97329231329021309310321090742193))).map Grid.toRows)
private def box34449_4_gram37_run8 : Option (Grid 11) := box34449_4_gram37_run8Rows.map Grid.ofRows
private theorem box34449_4_gram37_run8_eq : (box34449_4_gram37_run0.bind (run row34449Orientation.signs 8 0x97329231329021309310321090742193)) = box34449_4_gram37_run8 := by decide +kernel

private theorem box34449_4_gram37_run : box34449_4_gram33_right.bind (run row34449Orientation.signs 16 0x9732923132902130931032109074219370939273703232909273907394319031) = box34449_4_gram37_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x9732923132902130931032109074219370939273703232909273907394319031 box34449_4_gram37_run0_eq (box34449_4_gram37_run8_eq)

def box34449_4_gram37 : Tree 11 := .close 16 0x9732923132902130931032109074219370939273703232909273907394319031
private theorem box34449_4_gram37_checked : box34449_4_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram37_run (by decide +kernel)

def box34449_4_gram33 : Tree 11 := .split 1 0x9051 3 9 (-35973466493940) box34449_4_gram34 box34449_4_gram37
private theorem box34449_4_gram33_checked : box34449_4_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box34449_4_gram33_run box34449_4_gram33_left_eq box34449_4_gram33_right_eq box34449_4_gram34_checked box34449_4_gram37_checked

private def box34449_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram32_right.bind (run row34449Orientation.signs 8 0x82a6a19586a1a981a261a1955491a9819451))).map Grid.toRows)
private def box34449_4_gram38_run0 : Option (Grid 11) := box34449_4_gram38_run0Rows.map Grid.ofRows
private theorem box34449_4_gram38_run0_eq : (box34449_4_gram32_right.bind (run row34449Orientation.signs 8 0x82a6a19586a1a981a261a1955491a9819451)) = box34449_4_gram38_run0 := by decide +kernel

private def box34449_4_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram38_run0.bind (run row34449Orientation.signs 1 0x82a6))).map Grid.toRows)
private def box34449_4_gram38_run8 : Option (Grid 11) := box34449_4_gram38_run8Rows.map Grid.ofRows
private theorem box34449_4_gram38_run8_eq : (box34449_4_gram38_run0.bind (run row34449Orientation.signs 1 0x82a6)) = box34449_4_gram38_run8 := by decide +kernel

private theorem box34449_4_gram38_run : box34449_4_gram32_right.bind (run row34449Orientation.signs 9 0x82a6a19586a1a981a261a1955491a9819451) = box34449_4_gram38_run8 :=
  run_from_eq row34449Orientation.signs 8 1 0x82a6a19586a1a981a261a1955491a9819451 box34449_4_gram38_run0_eq (box34449_4_gram38_run8_eq)

private def box34449_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram38_run8 0 0 3 9 (-35973466493940) false).map Grid.toRows)
private def box34449_4_gram38_left : Option (Grid 11) := box34449_4_gram38_leftRows.map Grid.ofRows
private theorem box34449_4_gram38_left_eq : splitChild? row34449Orientation.signs box34449_4_gram38_run8 0 0 3 9 (-35973466493940) false = box34449_4_gram38_left := by decide +kernel

private def box34449_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_4_gram38_run8 0 0 3 9 (-35973466493940) true).map Grid.toRows)
private def box34449_4_gram38_right : Option (Grid 11) := box34449_4_gram38_rightRows.map Grid.ofRows
private theorem box34449_4_gram38_right_eq : splitChild? row34449Orientation.signs box34449_4_gram38_run8 0 0 3 9 (-35973466493940) true = box34449_4_gram38_right := by decide +kernel

private def box34449_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram38_left.bind (run row34449Orientation.signs 8 0x607276816081705487938093904386a190419431))).map Grid.toRows)
private def box34449_4_gram39_run0 : Option (Grid 11) := box34449_4_gram39_run0Rows.map Grid.ofRows
private theorem box34449_4_gram39_run0_eq : (box34449_4_gram38_left.bind (run row34449Orientation.signs 8 0x607276816081705487938093904386a190419431)) = box34449_4_gram39_run0 := by decide +kernel

private def box34449_4_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram39_run0.bind (run row34449Orientation.signs 2 0x60727681))).map Grid.toRows)
private def box34449_4_gram39_run8 : Option (Grid 11) := box34449_4_gram39_run8Rows.map Grid.ofRows
private theorem box34449_4_gram39_run8_eq : (box34449_4_gram39_run0.bind (run row34449Orientation.signs 2 0x60727681)) = box34449_4_gram39_run8 := by decide +kernel

private theorem box34449_4_gram39_run : box34449_4_gram38_left.bind (run row34449Orientation.signs 10 0x607276816081705487938093904386a190419431) = box34449_4_gram39_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x607276816081705487938093904386a190419431 box34449_4_gram39_run0_eq (box34449_4_gram39_run8_eq)

def box34449_4_gram39 : Tree 11 := .close 10 0x607276816081705487938093904386a190419431
private theorem box34449_4_gram39_checked : box34449_4_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box34449_4_gram39_run (by decide +kernel)

private def box34449_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram38_right.bind (run row34449Orientation.signs 8 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a2613270a195715470548793759386a1a951))).map Grid.toRows)
private def box34449_4_gram40_run0 : Option (Grid 11) := box34449_4_gram40_run0Rows.map Grid.ofRows
private theorem box34449_4_gram40_run0_eq : (box34449_4_gram38_right.bind (run row34449Orientation.signs 8 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a2613270a195715470548793759386a1a951)) = box34449_4_gram40_run0 := by decide +kernel

private def box34449_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram40_run0.bind (run row34449Orientation.signs 8 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a261))).map Grid.toRows)
private def box34449_4_gram40_run8 : Option (Grid 11) := box34449_4_gram40_run8Rows.map Grid.ofRows
private theorem box34449_4_gram40_run8_eq : (box34449_4_gram40_run0.bind (run row34449Orientation.signs 8 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a261)) = box34449_4_gram40_run8 := by decide +kernel

private def box34449_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram40_run8.bind (run row34449Orientation.signs 8 0x80738072706276818761826176407340714061402130321021a5))).map Grid.toRows)
private def box34449_4_gram40_run16 : Option (Grid 11) := box34449_4_gram40_run16Rows.map Grid.ofRows
private theorem box34449_4_gram40_run16_eq : (box34449_4_gram40_run8.bind (run row34449Orientation.signs 8 0x80738072706276818761826176407340714061402130321021a5)) = box34449_4_gram40_run16 := by decide +kernel

private def box34449_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_4_gram40_run16.bind (run row34449Orientation.signs 5 0x80738072706276818761))).map Grid.toRows)
private def box34449_4_gram40_run24 : Option (Grid 11) := box34449_4_gram40_run24Rows.map Grid.ofRows
private theorem box34449_4_gram40_run24_eq : (box34449_4_gram40_run16.bind (run row34449Orientation.signs 5 0x80738072706276818761)) = box34449_4_gram40_run24 := by decide +kernel

private theorem box34449_4_gram40_run : box34449_4_gram38_right.bind (run row34449Orientation.signs 29 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a2613270a195715470548793759386a1a951) = box34449_4_gram40_run24 :=
  run_from_eq row34449Orientation.signs 8 21 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a2613270a195715470548793759386a1a951 box34449_4_gram40_run0_eq (run_from_eq row34449Orientation.signs 8 13 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a261 box34449_4_gram40_run8_eq (run_from_eq row34449Orientation.signs 8 5 0x80738072706276818761826176407340714061402130321021a5 box34449_4_gram40_run16_eq (box34449_4_gram40_run24_eq)))

def box34449_4_gram40 : Tree 11 := .close 29 0x80738072706276818761826176407340714061402130321021a57064827352736072703286a17681a2613270a195715470548793759386a1a951
private theorem box34449_4_gram40_checked : box34449_4_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box34449_4_gram40_run (by decide +kernel)

def box34449_4_gram38 : Tree 11 := .split 9 0x82a6a19586a1a981a261a1955491a9819451 3 9 (-35973466493940) box34449_4_gram39 box34449_4_gram40
private theorem box34449_4_gram38_checked : box34449_4_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram38_run box34449_4_gram38_left_eq box34449_4_gram38_right_eq box34449_4_gram39_checked box34449_4_gram40_checked

def box34449_4_gram32 : Tree 11 := .split 5 0x50735297759392739073 1 9 (145103347932143) box34449_4_gram33 box34449_4_gram38
private theorem box34449_4_gram32_checked : box34449_4_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram32_run box34449_4_gram32_left_eq box34449_4_gram32_right_eq box34449_4_gram33_checked box34449_4_gram38_checked

def box34449_4_gram22 : Tree 11 := .split 0 0x0 3 9 (-80634719040289) box34449_4_gram23 box34449_4_gram32
private theorem box34449_4_gram22_checked : box34449_4_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_4_gram22_run box34449_4_gram22_left_eq box34449_4_gram22_right_eq box34449_4_gram23_checked box34449_4_gram32_checked

def box34449_4_gram0 : Tree 11 := .split 8 0x32107032213032107043604121303210 1 9 (93839636603959) box34449_4_gram1 box34449_4_gram22
private theorem box34449_4_gram0_checked : box34449_4_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_4_start = true :=
  Tree.checkToFrom_split_eq box34449_4_gram0_run box34449_4_gram0_left_eq box34449_4_gram0_right_eq box34449_4_gram1_checked box34449_4_gram22_checked

def box34449_4 : CoherenceTree 11 := .box box34449_4_gram0

theorem box34449_4_checked : box34449_4.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box34449_4_gram0)
    box34449_4_start_eq box34449_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
