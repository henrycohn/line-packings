module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds

/-! # Gram checks for row 6980 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box6980_5_gram1_run : box6980_5_gram0_left.bind (run row6980Orientation.signs 0 0x0) = box6980_5_gram0_left :=
  run_from_zero row6980Orientation.signs 0 box6980_5_gram0_left

private def box6980_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram0_left 0 0 3 4 (112494026408898) false).map Grid.toRows)
private def box6980_5_gram1_left : Option (Grid 12) := box6980_5_gram1_leftRows.map Grid.ofRows
private theorem box6980_5_gram1_left_eq : splitChild? row6980Orientation.signs box6980_5_gram0_left 0 0 3 4 (112494026408898) false = box6980_5_gram1_left := by decide +kernel

private def box6980_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram0_left 0 0 3 4 (112494026408898) true).map Grid.toRows)
private def box6980_5_gram1_right : Option (Grid 12) := box6980_5_gram1_rightRows.map Grid.ofRows
private theorem box6980_5_gram1_right_eq : splitChild? row6980Orientation.signs box6980_5_gram0_left 0 0 3 4 (112494026408898) true = box6980_5_gram1_right := by decide +kernel

private theorem box6980_5_gram2_run : box6980_5_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_5_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_5_gram1_left

private def box6980_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram1_left 0 0 3 5 (-127023339182613) false).map Grid.toRows)
private def box6980_5_gram2_left : Option (Grid 12) := box6980_5_gram2_leftRows.map Grid.ofRows
private theorem box6980_5_gram2_left_eq : splitChild? row6980Orientation.signs box6980_5_gram1_left 0 0 3 5 (-127023339182613) false = box6980_5_gram2_left := by decide +kernel

private def box6980_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram1_left 0 0 3 5 (-127023339182613) true).map Grid.toRows)
private def box6980_5_gram2_right : Option (Grid 12) := box6980_5_gram2_rightRows.map Grid.ofRows
private theorem box6980_5_gram2_right_eq : splitChild? row6980Orientation.signs box6980_5_gram1_left 0 0 3 5 (-127023339182613) true = box6980_5_gram2_right := by decide +kernel

private def box6980_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_5_gram3_run0 : Option (Grid 12) := box6980_5_gram3_run0Rows.map Grid.ofRows
private theorem box6980_5_gram3_run0_eq : (box6980_5_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_5_gram3_run0 := by decide +kernel

private theorem box6980_5_gram3_run : box6980_5_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_5_gram3_run0 :=
  box6980_5_gram3_run0_eq

def box6980_5_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_5_gram3_checked : box6980_5_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram3_run (by decide +kernel)

private def box6980_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram2_right.bind (run row6980Orientation.signs 6 0x817551835371518353715183))).map Grid.toRows)
private def box6980_5_gram4_run0 : Option (Grid 12) := box6980_5_gram4_run0Rows.map Grid.ofRows
private theorem box6980_5_gram4_run0_eq : (box6980_5_gram2_right.bind (run row6980Orientation.signs 6 0x817551835371518353715183)) = box6980_5_gram4_run0 := by decide +kernel

private theorem box6980_5_gram4_run : box6980_5_gram2_right.bind (run row6980Orientation.signs 6 0x817551835371518353715183) = box6980_5_gram4_run0 :=
  box6980_5_gram4_run0_eq

private def box6980_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram4_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box6980_5_gram4_left : Option (Grid 12) := box6980_5_gram4_leftRows.map Grid.ofRows
private theorem box6980_5_gram4_left_eq : splitChild? row6980Orientation.signs box6980_5_gram4_run0 0 0 3 4 (65738790323292) false = box6980_5_gram4_left := by decide +kernel

private def box6980_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram4_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box6980_5_gram4_right : Option (Grid 12) := box6980_5_gram4_rightRows.map Grid.ofRows
private theorem box6980_5_gram4_right_eq : splitChild? row6980Orientation.signs box6980_5_gram4_run0 0 0 3 4 (65738790323292) true = box6980_5_gram4_right := by decide +kernel

private theorem box6980_5_gram5_run : box6980_5_gram4_left.bind (run row6980Orientation.signs 0 0x0) = box6980_5_gram4_left :=
  run_from_zero row6980Orientation.signs 0 box6980_5_gram4_left

private def box6980_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram4_left 0 0 3 5 (-92408645098021) false).map Grid.toRows)
private def box6980_5_gram5_left : Option (Grid 12) := box6980_5_gram5_leftRows.map Grid.ofRows
private theorem box6980_5_gram5_left_eq : splitChild? row6980Orientation.signs box6980_5_gram4_left 0 0 3 5 (-92408645098021) false = box6980_5_gram5_left := by decide +kernel

private def box6980_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram4_left 0 0 3 5 (-92408645098021) true).map Grid.toRows)
private def box6980_5_gram5_right : Option (Grid 12) := box6980_5_gram5_rightRows.map Grid.ofRows
private theorem box6980_5_gram5_right_eq : splitChild? row6980Orientation.signs box6980_5_gram4_left 0 0 3 5 (-92408645098021) true = box6980_5_gram5_right := by decide +kernel

private def box6980_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram5_left.bind (run row6980Orientation.signs 4 0x3185817551838753))).map Grid.toRows)
private def box6980_5_gram6_run0 : Option (Grid 12) := box6980_5_gram6_run0Rows.map Grid.ofRows
private theorem box6980_5_gram6_run0_eq : (box6980_5_gram5_left.bind (run row6980Orientation.signs 4 0x3185817551838753)) = box6980_5_gram6_run0 := by decide +kernel

private theorem box6980_5_gram6_run : box6980_5_gram5_left.bind (run row6980Orientation.signs 4 0x3185817551838753) = box6980_5_gram6_run0 :=
  box6980_5_gram6_run0_eq

def box6980_5_gram6 : Tree 12 := .close 4 0x3185817551838753
private theorem box6980_5_gram6_checked : box6980_5_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram6_run (by decide +kernel)

private def box6980_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram5_right.bind (run row6980Orientation.signs 4 0x3185817551835371))).map Grid.toRows)
private def box6980_5_gram7_run0 : Option (Grid 12) := box6980_5_gram7_run0Rows.map Grid.ofRows
private theorem box6980_5_gram7_run0_eq : (box6980_5_gram5_right.bind (run row6980Orientation.signs 4 0x3185817551835371)) = box6980_5_gram7_run0 := by decide +kernel

private theorem box6980_5_gram7_run : box6980_5_gram5_right.bind (run row6980Orientation.signs 4 0x3185817551835371) = box6980_5_gram7_run0 :=
  box6980_5_gram7_run0_eq

def box6980_5_gram7 : Tree 12 := .close 4 0x3185817551835371
private theorem box6980_5_gram7_checked : box6980_5_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram7_run (by decide +kernel)

def box6980_5_gram5 : Tree 12 := .split 0 0x0 3 5 (-92408645098021) box6980_5_gram6 box6980_5_gram7
private theorem box6980_5_gram5_checked : box6980_5_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram5_run box6980_5_gram5_left_eq box6980_5_gram5_right_eq box6980_5_gram6_checked box6980_5_gram7_checked

private def box6980_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram4_right.bind (run row6980Orientation.signs 8 0x318581755394519451839153954353419531543154985486938491849183648184316431))).map Grid.toRows)
private def box6980_5_gram8_run0 : Option (Grid 12) := box6980_5_gram8_run0Rows.map Grid.ofRows
private theorem box6980_5_gram8_run0_eq : (box6980_5_gram4_right.bind (run row6980Orientation.signs 8 0x318581755394519451839153954353419531543154985486938491849183648184316431)) = box6980_5_gram8_run0 := by decide +kernel

private def box6980_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram8_run0.bind (run row6980Orientation.signs 8 0x3185817553945194518391539543534195315431))).map Grid.toRows)
private def box6980_5_gram8_run8 : Option (Grid 12) := box6980_5_gram8_run8Rows.map Grid.ofRows
private theorem box6980_5_gram8_run8_eq : (box6980_5_gram8_run0.bind (run row6980Orientation.signs 8 0x3185817553945194518391539543534195315431)) = box6980_5_gram8_run8 := by decide +kernel

private def box6980_5_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram8_run8.bind (run row6980Orientation.signs 2 0x31858175))).map Grid.toRows)
private def box6980_5_gram8_run16 : Option (Grid 12) := box6980_5_gram8_run16Rows.map Grid.ofRows
private theorem box6980_5_gram8_run16_eq : (box6980_5_gram8_run8.bind (run row6980Orientation.signs 2 0x31858175)) = box6980_5_gram8_run16 := by decide +kernel

private theorem box6980_5_gram8_run : box6980_5_gram4_right.bind (run row6980Orientation.signs 18 0x318581755394519451839153954353419531543154985486938491849183648184316431) = box6980_5_gram8_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x318581755394519451839153954353419531543154985486938491849183648184316431 box6980_5_gram8_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x3185817553945194518391539543534195315431 box6980_5_gram8_run8_eq (box6980_5_gram8_run16_eq))

def box6980_5_gram8 : Tree 12 := .close 18 0x318581755394519451839153954353419531543154985486938491849183648184316431
private theorem box6980_5_gram8_checked : box6980_5_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram8_run (by decide +kernel)

def box6980_5_gram4 : Tree 12 := .split 6 0x817551835371518353715183 3 4 (65738790323292) box6980_5_gram5 box6980_5_gram8
private theorem box6980_5_gram4_checked : box6980_5_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram4_run box6980_5_gram4_left_eq box6980_5_gram4_right_eq box6980_5_gram5_checked box6980_5_gram8_checked

def box6980_5_gram2 : Tree 12 := .split 0 0x0 3 5 (-127023339182613) box6980_5_gram3 box6980_5_gram4
private theorem box6980_5_gram2_checked : box6980_5_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram2_run box6980_5_gram2_left_eq box6980_5_gram2_right_eq box6980_5_gram3_checked box6980_5_gram4_checked

private def box6980_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_5_gram9_run0 : Option (Grid 12) := box6980_5_gram9_run0Rows.map Grid.ofRows
private theorem box6980_5_gram9_run0_eq : (box6980_5_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_5_gram9_run0 := by decide +kernel

private theorem box6980_5_gram9_run : box6980_5_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_5_gram9_run0 :=
  box6980_5_gram9_run0_eq

def box6980_5_gram9 : Tree 12 := .close 1 0x3041
private theorem box6980_5_gram9_checked : box6980_5_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram9_run (by decide +kernel)

def box6980_5_gram1 : Tree 12 := .split 0 0x0 3 4 (112494026408898) box6980_5_gram2 box6980_5_gram9
theorem box6980_5_gram1_checked : box6980_5_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram1_run box6980_5_gram1_left_eq box6980_5_gram1_right_eq box6980_5_gram2_checked box6980_5_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
