module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram1_left.bind (run row27686Orientation.signs 2 0x2130a273))).map Grid.toRows)
private def box27686_2_gram2_run0 : Option (Grid 12) := box27686_2_gram2_run0Rows.map Grid.ofRows
private theorem box27686_2_gram2_run0_eq : (box27686_2_gram1_left.bind (run row27686Orientation.signs 2 0x2130a273)) = box27686_2_gram2_run0 := by decide +kernel

private theorem box27686_2_gram2_run : box27686_2_gram1_left.bind (run row27686Orientation.signs 2 0x2130a273) = box27686_2_gram2_run0 :=
  box27686_2_gram2_run0_eq

private def box27686_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram2_run0 0 0 1 7 (-109511385614276) false).map Grid.toRows)
private def box27686_2_gram2_left : Option (Grid 12) := box27686_2_gram2_leftRows.map Grid.ofRows
private theorem box27686_2_gram2_left_eq : splitChild? row27686Orientation.signs box27686_2_gram2_run0 0 0 1 7 (-109511385614276) false = box27686_2_gram2_left := by decide +kernel

private def box27686_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram2_run0 0 0 1 7 (-109511385614276) true).map Grid.toRows)
private def box27686_2_gram2_right : Option (Grid 12) := box27686_2_gram2_rightRows.map Grid.ofRows
private theorem box27686_2_gram2_right_eq : splitChild? row27686Orientation.signs box27686_2_gram2_run0 0 0 1 7 (-109511385614276) true = box27686_2_gram2_right := by decide +kernel

private theorem box27686_2_gram3_run : box27686_2_gram2_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram2_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram2_left

private def box27686_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram2_left 0 0 1 10 (109511385614276) false).map Grid.toRows)
private def box27686_2_gram3_left : Option (Grid 12) := box27686_2_gram3_leftRows.map Grid.ofRows
private theorem box27686_2_gram3_left_eq : splitChild? row27686Orientation.signs box27686_2_gram2_left 0 0 1 10 (109511385614276) false = box27686_2_gram3_left := by decide +kernel

private def box27686_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram2_left 0 0 1 10 (109511385614276) true).map Grid.toRows)
private def box27686_2_gram3_right : Option (Grid 12) := box27686_2_gram3_rightRows.map Grid.ofRows
private theorem box27686_2_gram3_right_eq : splitChild? row27686Orientation.signs box27686_2_gram2_left 0 0 1 10 (109511385614276) true = box27686_2_gram3_right := by decide +kernel

private theorem box27686_2_gram4_run : box27686_2_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram3_left

private def box27686_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram3_left 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram4_left : Option (Grid 12) := box27686_2_gram4_leftRows.map Grid.ofRows
private theorem box27686_2_gram4_left_eq : splitChild? row27686Orientation.signs box27686_2_gram3_left 0 0 1 7 (-156926711306594) false = box27686_2_gram4_left := by decide +kernel

private def box27686_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram3_left 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram4_right : Option (Grid 12) := box27686_2_gram4_rightRows.map Grid.ofRows
private theorem box27686_2_gram4_right_eq : splitChild? row27686Orientation.signs box27686_2_gram3_left 0 0 1 7 (-156926711306594) true = box27686_2_gram4_right := by decide +kernel

private def box27686_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram4_left.bind (run row27686Orientation.signs 4 0x7341439797407031))).map Grid.toRows)
private def box27686_2_gram5_run0 : Option (Grid 12) := box27686_2_gram5_run0Rows.map Grid.ofRows
private theorem box27686_2_gram5_run0_eq : (box27686_2_gram4_left.bind (run row27686Orientation.signs 4 0x7341439797407031)) = box27686_2_gram5_run0 := by decide +kernel

private theorem box27686_2_gram5_run : box27686_2_gram4_left.bind (run row27686Orientation.signs 4 0x7341439797407031) = box27686_2_gram5_run0 :=
  box27686_2_gram5_run0_eq

def box27686_2_gram5 : Tree 12 := .close 4 0x7341439797407031
private theorem box27686_2_gram5_checked : box27686_2_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram5_run (by decide +kernel)

private def box27686_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471))).map Grid.toRows)
private def box27686_2_gram6_run0 : Option (Grid 12) := box27686_2_gram6_run0Rows.map Grid.ofRows
private theorem box27686_2_gram6_run0_eq : (box27686_2_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471)) = box27686_2_gram6_run0 := by decide +kernel

private theorem box27686_2_gram6_run : box27686_2_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471) = box27686_2_gram6_run0 :=
  box27686_2_gram6_run0_eq

def box27686_2_gram6 : Tree 12 := .close 3 0x734143a7a471
private theorem box27686_2_gram6_checked : box27686_2_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram6_run (by decide +kernel)

def box27686_2_gram4 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram5 box27686_2_gram6
private theorem box27686_2_gram4_checked : box27686_2_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram4_run box27686_2_gram4_left_eq box27686_2_gram4_right_eq box27686_2_gram5_checked box27686_2_gram6_checked

private theorem box27686_2_gram7_run : box27686_2_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram3_right

private def box27686_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram3_right 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram7_left : Option (Grid 12) := box27686_2_gram7_leftRows.map Grid.ofRows
private theorem box27686_2_gram7_left_eq : splitChild? row27686Orientation.signs box27686_2_gram3_right 0 0 1 7 (-156926711306594) false = box27686_2_gram7_left := by decide +kernel

private def box27686_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram3_right 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram7_right : Option (Grid 12) := box27686_2_gram7_rightRows.map Grid.ofRows
private theorem box27686_2_gram7_right_eq : splitChild? row27686Orientation.signs box27686_2_gram3_right 0 0 1 7 (-156926711306594) true = box27686_2_gram7_right := by decide +kernel

private def box27686_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram7_left.bind (run row27686Orientation.signs 4 0x7341439797407031))).map Grid.toRows)
private def box27686_2_gram8_run0 : Option (Grid 12) := box27686_2_gram8_run0Rows.map Grid.ofRows
private theorem box27686_2_gram8_run0_eq : (box27686_2_gram7_left.bind (run row27686Orientation.signs 4 0x7341439797407031)) = box27686_2_gram8_run0 := by decide +kernel

private theorem box27686_2_gram8_run : box27686_2_gram7_left.bind (run row27686Orientation.signs 4 0x7341439797407031) = box27686_2_gram8_run0 :=
  box27686_2_gram8_run0_eq

def box27686_2_gram8 : Tree 12 := .close 4 0x7341439797407031
private theorem box27686_2_gram8_checked : box27686_2_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram8_run (by decide +kernel)

private def box27686_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram7_right.bind (run row27686Orientation.signs 6 0x419391739740974173417031))).map Grid.toRows)
private def box27686_2_gram9_run0 : Option (Grid 12) := box27686_2_gram9_run0Rows.map Grid.ofRows
private theorem box27686_2_gram9_run0_eq : (box27686_2_gram7_right.bind (run row27686Orientation.signs 6 0x419391739740974173417031)) = box27686_2_gram9_run0 := by decide +kernel

private theorem box27686_2_gram9_run : box27686_2_gram7_right.bind (run row27686Orientation.signs 6 0x419391739740974173417031) = box27686_2_gram9_run0 :=
  box27686_2_gram9_run0_eq

def box27686_2_gram9 : Tree 12 := .close 6 0x419391739740974173417031
private theorem box27686_2_gram9_checked : box27686_2_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram9_run (by decide +kernel)

def box27686_2_gram7 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram8 box27686_2_gram9
private theorem box27686_2_gram7_checked : box27686_2_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram7_run box27686_2_gram7_left_eq box27686_2_gram7_right_eq box27686_2_gram8_checked box27686_2_gram9_checked

def box27686_2_gram3 : Tree 12 := .split 0 0x0 1 10 (109511385614276) box27686_2_gram4 box27686_2_gram7
private theorem box27686_2_gram3_checked : box27686_2_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram3_run box27686_2_gram3_left_eq box27686_2_gram3_right_eq box27686_2_gram4_checked box27686_2_gram7_checked

private theorem box27686_2_gram10_run : box27686_2_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram2_right

private def box27686_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram2_right 0 0 1 10 (109511385614276) false).map Grid.toRows)
private def box27686_2_gram10_left : Option (Grid 12) := box27686_2_gram10_leftRows.map Grid.ofRows
private theorem box27686_2_gram10_left_eq : splitChild? row27686Orientation.signs box27686_2_gram2_right 0 0 1 10 (109511385614276) false = box27686_2_gram10_left := by decide +kernel

private def box27686_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram2_right 0 0 1 10 (109511385614276) true).map Grid.toRows)
private def box27686_2_gram10_right : Option (Grid 12) := box27686_2_gram10_rightRows.map Grid.ofRows
private theorem box27686_2_gram10_right_eq : splitChild? row27686Orientation.signs box27686_2_gram2_right 0 0 1 10 (109511385614276) true = box27686_2_gram10_right := by decide +kernel

private theorem box27686_2_gram11_run : box27686_2_gram10_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram10_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram10_left

private def box27686_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram10_left 0 0 1 7 (-62096059921958) false).map Grid.toRows)
private def box27686_2_gram11_left : Option (Grid 12) := box27686_2_gram11_leftRows.map Grid.ofRows
private theorem box27686_2_gram11_left_eq : splitChild? row27686Orientation.signs box27686_2_gram10_left 0 0 1 7 (-62096059921958) false = box27686_2_gram11_left := by decide +kernel

private def box27686_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram10_left 0 0 1 7 (-62096059921958) true).map Grid.toRows)
private def box27686_2_gram11_right : Option (Grid 12) := box27686_2_gram11_rightRows.map Grid.ofRows
private theorem box27686_2_gram11_right_eq : splitChild? row27686Orientation.signs box27686_2_gram10_left 0 0 1 7 (-62096059921958) true = box27686_2_gram11_right := by decide +kernel

private def box27686_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram11_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_2_gram12_run0 : Option (Grid 12) := box27686_2_gram12_run0Rows.map Grid.ofRows
private theorem box27686_2_gram12_run0_eq : (box27686_2_gram11_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_2_gram12_run0 := by decide +kernel

private theorem box27686_2_gram12_run : box27686_2_gram11_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_2_gram12_run0 :=
  box27686_2_gram12_run0_eq

def box27686_2_gram12 : Tree 12 := .close 1 0x7341
private theorem box27686_2_gram12_checked : box27686_2_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram12_run (by decide +kernel)

private def box27686_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram11_right.bind (run row27686Orientation.signs 24 0x21702130712032102173734170317120321021a743717341703171207032703121303210213032102130321021a77341))).map Grid.toRows)
private def box27686_2_gram13_run0 : Option (Grid 12) := box27686_2_gram13_run0Rows.map Grid.ofRows
private theorem box27686_2_gram13_run0_eq : (box27686_2_gram11_right.bind (run row27686Orientation.signs 24 0x21702130712032102173734170317120321021a743717341703171207032703121303210213032102130321021a77341)) = box27686_2_gram13_run0 := by decide +kernel

private theorem box27686_2_gram13_run : box27686_2_gram11_right.bind (run row27686Orientation.signs 24 0x21702130712032102173734170317120321021a743717341703171207032703121303210213032102130321021a77341) = box27686_2_gram13_run0 :=
  box27686_2_gram13_run0_eq

def box27686_2_gram13 : Tree 12 := .close 24 0x21702130712032102173734170317120321021a743717341703171207032703121303210213032102130321021a77341
private theorem box27686_2_gram13_checked : box27686_2_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram13_run (by decide +kernel)

def box27686_2_gram11 : Tree 12 := .split 0 0x0 1 7 (-62096059921958) box27686_2_gram12 box27686_2_gram13
private theorem box27686_2_gram11_checked : box27686_2_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram11_run box27686_2_gram11_left_eq box27686_2_gram11_right_eq box27686_2_gram12_checked box27686_2_gram13_checked

private def box27686_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram10_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_2_gram14_run0 : Option (Grid 12) := box27686_2_gram14_run0Rows.map Grid.ofRows
private theorem box27686_2_gram14_run0_eq : (box27686_2_gram10_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_2_gram14_run0 := by decide +kernel

private theorem box27686_2_gram14_run : box27686_2_gram10_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_2_gram14_run0 :=
  box27686_2_gram14_run0_eq

def box27686_2_gram14 : Tree 12 := .close 2 0x734171a3
private theorem box27686_2_gram14_checked : box27686_2_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram14_run (by decide +kernel)

def box27686_2_gram10 : Tree 12 := .split 0 0x0 1 10 (109511385614276) box27686_2_gram11 box27686_2_gram14
private theorem box27686_2_gram10_checked : box27686_2_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram10_run box27686_2_gram10_left_eq box27686_2_gram10_right_eq box27686_2_gram11_checked box27686_2_gram14_checked

def box27686_2_gram2 : Tree 12 := .split 2 0x2130a273 1 7 (-109511385614276) box27686_2_gram3 box27686_2_gram10
theorem box27686_2_gram2_checked : box27686_2_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram2_run box27686_2_gram2_left_eq box27686_2_gram2_right_eq box27686_2_gram3_checked box27686_2_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
