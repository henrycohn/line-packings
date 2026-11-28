module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11.Bounds

/-! # Gram checks for row 12266 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12266_11_gram2_run : box12266_11_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_11_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_11_gram1_left

private def box12266_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram1_left 0 0 3 6 (115052523533644) false).map Grid.toRows)
private def box12266_11_gram2_left : Option (Grid 12) := box12266_11_gram2_leftRows.map Grid.ofRows
private theorem box12266_11_gram2_left_eq : splitChild? row12266Orientation.signs box12266_11_gram1_left 0 0 3 6 (115052523533644) false = box12266_11_gram2_left := by decide +kernel

private def box12266_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram1_left 0 0 3 6 (115052523533644) true).map Grid.toRows)
private def box12266_11_gram2_right : Option (Grid 12) := box12266_11_gram2_rightRows.map Grid.ofRows
private theorem box12266_11_gram2_right_eq : splitChild? row12266Orientation.signs box12266_11_gram1_left 0 0 3 6 (115052523533644) true = box12266_11_gram2_right := by decide +kernel

private theorem box12266_11_gram3_run : box12266_11_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_11_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_11_gram2_left

private def box12266_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram2_left 0 0 3 4 (71177256309250) false).map Grid.toRows)
private def box12266_11_gram3_left : Option (Grid 12) := box12266_11_gram3_leftRows.map Grid.ofRows
private theorem box12266_11_gram3_left_eq : splitChild? row12266Orientation.signs box12266_11_gram2_left 0 0 3 4 (71177256309250) false = box12266_11_gram3_left := by decide +kernel

private def box12266_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram2_left 0 0 3 4 (71177256309250) true).map Grid.toRows)
private def box12266_11_gram3_right : Option (Grid 12) := box12266_11_gram3_rightRows.map Grid.ofRows
private theorem box12266_11_gram3_right_eq : splitChild? row12266Orientation.signs box12266_11_gram2_left 0 0 3 4 (71177256309250) true = box12266_11_gram3_right := by decide +kernel

private def box12266_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_11_gram4_run0 : Option (Grid 12) := box12266_11_gram4_run0Rows.map Grid.ofRows
private theorem box12266_11_gram4_run0_eq : (box12266_11_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_11_gram4_run0 := by decide +kernel

private theorem box12266_11_gram4_run : box12266_11_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_11_gram4_run0 :=
  box12266_11_gram4_run0_eq

private def box12266_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram4_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box12266_11_gram4_left : Option (Grid 12) := box12266_11_gram4_leftRows.map Grid.ofRows
private theorem box12266_11_gram4_left_eq : splitChild? row12266Orientation.signs box12266_11_gram4_run0 0 0 4 6 (-162539828117555) false = box12266_11_gram4_left := by decide +kernel

private def box12266_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram4_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box12266_11_gram4_right : Option (Grid 12) := box12266_11_gram4_rightRows.map Grid.ofRows
private theorem box12266_11_gram4_right_eq : splitChild? row12266Orientation.signs box12266_11_gram4_run0 0 0 4 6 (-162539828117555) true = box12266_11_gram4_right := by decide +kernel

private def box12266_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_11_gram5_run0 : Option (Grid 12) := box12266_11_gram5_run0Rows.map Grid.ofRows
private theorem box12266_11_gram5_run0_eq : (box12266_11_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964)) = box12266_11_gram5_run0 := by decide +kernel

private theorem box12266_11_gram5_run : box12266_11_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964) = box12266_11_gram5_run0 :=
  box12266_11_gram5_run0_eq

private def box12266_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram5_run0 0 0 3 6 (70274246969371) false).map Grid.toRows)
private def box12266_11_gram5_left : Option (Grid 12) := box12266_11_gram5_leftRows.map Grid.ofRows
private theorem box12266_11_gram5_left_eq : splitChild? row12266Orientation.signs box12266_11_gram5_run0 0 0 3 6 (70274246969371) false = box12266_11_gram5_left := by decide +kernel

private def box12266_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram5_run0 0 0 3 6 (70274246969371) true).map Grid.toRows)
private def box12266_11_gram5_right : Option (Grid 12) := box12266_11_gram5_rightRows.map Grid.ofRows
private theorem box12266_11_gram5_right_eq : splitChild? row12266Orientation.signs box12266_11_gram5_run0 0 0 3 6 (70274246969371) true = box12266_11_gram5_right := by decide +kernel

private def box12266_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_11_gram6_run0 : Option (Grid 12) := box12266_11_gram6_run0Rows.map Grid.ofRows
private theorem box12266_11_gram6_run0_eq : (box12266_11_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_11_gram6_run0 := by decide +kernel

private theorem box12266_11_gram6_run : box12266_11_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_11_gram6_run0 :=
  box12266_11_gram6_run0_eq

private def box12266_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram6_run0 0 0 3 4 (48336613357174) false).map Grid.toRows)
private def box12266_11_gram6_left : Option (Grid 12) := box12266_11_gram6_leftRows.map Grid.ofRows
private theorem box12266_11_gram6_left_eq : splitChild? row12266Orientation.signs box12266_11_gram6_run0 0 0 3 4 (48336613357174) false = box12266_11_gram6_left := by decide +kernel

private def box12266_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram6_run0 0 0 3 4 (48336613357174) true).map Grid.toRows)
private def box12266_11_gram6_right : Option (Grid 12) := box12266_11_gram6_rightRows.map Grid.ofRows
private theorem box12266_11_gram6_right_eq : splitChild? row12266Orientation.signs box12266_11_gram6_run0 0 0 3 4 (48336613357174) true = box12266_11_gram6_right := by decide +kernel

private def box12266_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram6_left.bind (run row12266Orientation.signs 9 0xa37663a464a3a763a36464a3a364a3949364))).map Grid.toRows)
private def box12266_11_gram7_run0 : Option (Grid 12) := box12266_11_gram7_run0Rows.map Grid.ofRows
private theorem box12266_11_gram7_run0_eq : (box12266_11_gram6_left.bind (run row12266Orientation.signs 9 0xa37663a464a3a763a36464a3a364a3949364)) = box12266_11_gram7_run0 := by decide +kernel

private theorem box12266_11_gram7_run : box12266_11_gram6_left.bind (run row12266Orientation.signs 9 0xa37663a464a3a763a36464a3a364a3949364) = box12266_11_gram7_run0 :=
  box12266_11_gram7_run0_eq

def box12266_11_gram7 : Tree 12 := .close 9 0xa37663a464a3a763a36464a3a364a3949364
private theorem box12266_11_gram7_checked : box12266_11_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram7_run (by decide +kernel)

private def box12266_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram6_right.bind (run row12266Orientation.signs 11 0x704374a6a796a97474a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_11_gram8_run0 : Option (Grid 12) := box12266_11_gram8_run0Rows.map Grid.ofRows
private theorem box12266_11_gram8_run0_eq : (box12266_11_gram6_right.bind (run row12266Orientation.signs 11 0x704374a6a796a97474a6a796a9747430706360434031)) = box12266_11_gram8_run0 := by decide +kernel

private theorem box12266_11_gram8_run : box12266_11_gram6_right.bind (run row12266Orientation.signs 11 0x704374a6a796a97474a6a796a9747430706360434031) = box12266_11_gram8_run0 :=
  box12266_11_gram8_run0_eq

def box12266_11_gram8 : Tree 12 := .close 11 0x704374a6a796a97474a6a796a9747430706360434031
private theorem box12266_11_gram8_checked : box12266_11_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram8_run (by decide +kernel)

def box12266_11_gram6 : Tree 12 := .split 1 0xa376 3 4 (48336613357174) box12266_11_gram7 box12266_11_gram8
private theorem box12266_11_gram6_checked : box12266_11_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram6_run box12266_11_gram6_left_eq box12266_11_gram6_right_eq box12266_11_gram7_checked box12266_11_gram8_checked

private def box12266_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_11_gram9_run0 : Option (Grid 12) := box12266_11_gram9_run0Rows.map Grid.ofRows
private theorem box12266_11_gram9_run0_eq : (box12266_11_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_11_gram9_run0 := by decide +kernel

private theorem box12266_11_gram9_run : box12266_11_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_11_gram9_run0 :=
  box12266_11_gram9_run0_eq

private def box12266_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram9_run0 0 0 3 4 (48336613357174) false).map Grid.toRows)
private def box12266_11_gram9_left : Option (Grid 12) := box12266_11_gram9_leftRows.map Grid.ofRows
private theorem box12266_11_gram9_left_eq : splitChild? row12266Orientation.signs box12266_11_gram9_run0 0 0 3 4 (48336613357174) false = box12266_11_gram9_left := by decide +kernel

private def box12266_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram9_run0 0 0 3 4 (48336613357174) true).map Grid.toRows)
private def box12266_11_gram9_right : Option (Grid 12) := box12266_11_gram9_rightRows.map Grid.ofRows
private theorem box12266_11_gram9_right_eq : splitChild? row12266Orientation.signs box12266_11_gram9_run0 0 0 3 4 (48336613357174) true = box12266_11_gram9_right := by decide +kernel

private def box12266_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram9_left.bind (run row12266Orientation.signs 9 0xa36464a3a3424230a37663a432a4a3944031))).map Grid.toRows)
private def box12266_11_gram10_run0 : Option (Grid 12) := box12266_11_gram10_run0Rows.map Grid.ofRows
private theorem box12266_11_gram10_run0_eq : (box12266_11_gram9_left.bind (run row12266Orientation.signs 9 0xa36464a3a3424230a37663a432a4a3944031)) = box12266_11_gram10_run0 := by decide +kernel

private theorem box12266_11_gram10_run : box12266_11_gram9_left.bind (run row12266Orientation.signs 9 0xa36464a3a3424230a37663a432a4a3944031) = box12266_11_gram10_run0 :=
  box12266_11_gram10_run0_eq

def box12266_11_gram10 : Tree 12 := .close 9 0xa36464a3a3424230a37663a432a4a3944031
private theorem box12266_11_gram10_checked : box12266_11_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram10_run (by decide +kernel)

private def box12266_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram9_right.bind (run row12266Orientation.signs 26 0x327663a4729492a342a3a943a243a342743242313240213074a693a6a376427632a47263a732324042767263a3423240a3944031))).map Grid.toRows)
private def box12266_11_gram11_run0 : Option (Grid 12) := box12266_11_gram11_run0Rows.map Grid.ofRows
private theorem box12266_11_gram11_run0_eq : (box12266_11_gram9_right.bind (run row12266Orientation.signs 26 0x327663a4729492a342a3a943a243a342743242313240213074a693a6a376427632a47263a732324042767263a3423240a3944031)) = box12266_11_gram11_run0 := by decide +kernel

private theorem box12266_11_gram11_run : box12266_11_gram9_right.bind (run row12266Orientation.signs 26 0x327663a4729492a342a3a943a243a342743242313240213074a693a6a376427632a47263a732324042767263a3423240a3944031) = box12266_11_gram11_run0 :=
  box12266_11_gram11_run0_eq

def box12266_11_gram11 : Tree 12 := .close 26 0x327663a4729492a342a3a943a243a342743242313240213074a693a6a376427632a47263a732324042767263a3423240a3944031
private theorem box12266_11_gram11_checked : box12266_11_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram11_run (by decide +kernel)

def box12266_11_gram9 : Tree 12 := .split 2 0x93a6a376 3 4 (48336613357174) box12266_11_gram10 box12266_11_gram11
private theorem box12266_11_gram9_checked : box12266_11_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram9_run box12266_11_gram9_left_eq box12266_11_gram9_right_eq box12266_11_gram10_checked box12266_11_gram11_checked

def box12266_11_gram5 : Tree 12 := .split 6 0x429674a692a642a6a796a964 3 6 (70274246969371) box12266_11_gram6 box12266_11_gram9
private theorem box12266_11_gram5_checked : box12266_11_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram5_run box12266_11_gram5_left_eq box12266_11_gram5_right_eq box12266_11_gram6_checked box12266_11_gram9_checked

private def box12266_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram4_right.bind (run row12266Orientation.signs 4 0x74a6a79474a6a964))).map Grid.toRows)
private def box12266_11_gram12_run0 : Option (Grid 12) := box12266_11_gram12_run0Rows.map Grid.ofRows
private theorem box12266_11_gram12_run0_eq : (box12266_11_gram4_right.bind (run row12266Orientation.signs 4 0x74a6a79474a6a964)) = box12266_11_gram12_run0 := by decide +kernel

private theorem box12266_11_gram12_run : box12266_11_gram4_right.bind (run row12266Orientation.signs 4 0x74a6a79474a6a964) = box12266_11_gram12_run0 :=
  box12266_11_gram12_run0_eq

private def box12266_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram12_run0 0 0 3 6 (70274246969371) false).map Grid.toRows)
private def box12266_11_gram12_left : Option (Grid 12) := box12266_11_gram12_leftRows.map Grid.ofRows
private theorem box12266_11_gram12_left_eq : splitChild? row12266Orientation.signs box12266_11_gram12_run0 0 0 3 6 (70274246969371) false = box12266_11_gram12_left := by decide +kernel

private def box12266_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram12_run0 0 0 3 6 (70274246969371) true).map Grid.toRows)
private def box12266_11_gram12_right : Option (Grid 12) := box12266_11_gram12_rightRows.map Grid.ofRows
private theorem box12266_11_gram12_right_eq : splitChild? row12266Orientation.signs box12266_11_gram12_run0 0 0 3 6 (70274246969371) true = box12266_11_gram12_right := by decide +kernel

private def box12266_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram12_left.bind (run row12266Orientation.signs 5 0x74a6a794743070636043))).map Grid.toRows)
private def box12266_11_gram13_run0 : Option (Grid 12) := box12266_11_gram13_run0Rows.map Grid.ofRows
private theorem box12266_11_gram13_run0_eq : (box12266_11_gram12_left.bind (run row12266Orientation.signs 5 0x74a6a794743070636043)) = box12266_11_gram13_run0 := by decide +kernel

private theorem box12266_11_gram13_run : box12266_11_gram12_left.bind (run row12266Orientation.signs 5 0x74a6a794743070636043) = box12266_11_gram13_run0 :=
  box12266_11_gram13_run0_eq

private def box12266_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram13_run0 0 0 3 4 (48336613357174) false).map Grid.toRows)
private def box12266_11_gram13_left : Option (Grid 12) := box12266_11_gram13_leftRows.map Grid.ofRows
private theorem box12266_11_gram13_left_eq : splitChild? row12266Orientation.signs box12266_11_gram13_run0 0 0 3 4 (48336613357174) false = box12266_11_gram13_left := by decide +kernel

private def box12266_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram13_run0 0 0 3 4 (48336613357174) true).map Grid.toRows)
private def box12266_11_gram13_right : Option (Grid 12) := box12266_11_gram13_rightRows.map Grid.ofRows
private theorem box12266_11_gram13_right_eq : splitChild? row12266Orientation.signs box12266_11_gram13_run0 0 0 3 4 (48336613357174) true = box12266_11_gram13_right := by decide +kernel

private def box12266_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram13_left.bind (run row12266Orientation.signs 7 0x743074a6a7944073704374314031))).map Grid.toRows)
private def box12266_11_gram14_run0 : Option (Grid 12) := box12266_11_gram14_run0Rows.map Grid.ofRows
private theorem box12266_11_gram14_run0_eq : (box12266_11_gram13_left.bind (run row12266Orientation.signs 7 0x743074a6a7944073704374314031)) = box12266_11_gram14_run0 := by decide +kernel

private theorem box12266_11_gram14_run : box12266_11_gram13_left.bind (run row12266Orientation.signs 7 0x743074a6a7944073704374314031) = box12266_11_gram14_run0 :=
  box12266_11_gram14_run0_eq

def box12266_11_gram14 : Tree 12 := .close 7 0x743074a6a7944073704374314031
private theorem box12266_11_gram14_checked : box12266_11_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram14_run (by decide +kernel)

private def box12266_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram13_right.bind (run row12266Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12266_11_gram15_run0 : Option (Grid 12) := box12266_11_gram15_run0Rows.map Grid.ofRows
private theorem box12266_11_gram15_run0_eq : (box12266_11_gram13_right.bind (run row12266Orientation.signs 4 0x7063704360434031)) = box12266_11_gram15_run0 := by decide +kernel

private theorem box12266_11_gram15_run : box12266_11_gram13_right.bind (run row12266Orientation.signs 4 0x7063704360434031) = box12266_11_gram15_run0 :=
  box12266_11_gram15_run0_eq

def box12266_11_gram15 : Tree 12 := .close 4 0x7063704360434031
private theorem box12266_11_gram15_checked : box12266_11_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram15_run (by decide +kernel)

def box12266_11_gram13 : Tree 12 := .split 5 0x74a6a794743070636043 3 4 (48336613357174) box12266_11_gram14 box12266_11_gram15
private theorem box12266_11_gram13_checked : box12266_11_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram13_run box12266_11_gram13_left_eq box12266_11_gram13_right_eq box12266_11_gram14_checked box12266_11_gram15_checked

private def box12266_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram12_right.bind (run row12266Orientation.signs 16 0x43a6a37663a4a36443a6a376a794a39474a693a6a376a794a39474a69376a794))).map Grid.toRows)
private def box12266_11_gram16_run0 : Option (Grid 12) := box12266_11_gram16_run0Rows.map Grid.ofRows
private theorem box12266_11_gram16_run0_eq : (box12266_11_gram12_right.bind (run row12266Orientation.signs 16 0x43a6a37663a4a36443a6a376a794a39474a693a6a376a794a39474a69376a794)) = box12266_11_gram16_run0 := by decide +kernel

private theorem box12266_11_gram16_run : box12266_11_gram12_right.bind (run row12266Orientation.signs 16 0x43a6a37663a4a36443a6a376a794a39474a693a6a376a794a39474a69376a794) = box12266_11_gram16_run0 :=
  box12266_11_gram16_run0_eq

def box12266_11_gram16 : Tree 12 := .close 16 0x43a6a37663a4a36443a6a376a794a39474a693a6a376a794a39474a69376a794
private theorem box12266_11_gram16_checked : box12266_11_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram16_run (by decide +kernel)

def box12266_11_gram12 : Tree 12 := .split 4 0x74a6a79474a6a964 3 6 (70274246969371) box12266_11_gram13 box12266_11_gram16
private theorem box12266_11_gram12_checked : box12266_11_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram12_run box12266_11_gram12_left_eq box12266_11_gram12_right_eq box12266_11_gram13_checked box12266_11_gram16_checked

def box12266_11_gram4 : Tree 12 := .split 2 0x74314031 4 6 (-162539828117555) box12266_11_gram5 box12266_11_gram12
private theorem box12266_11_gram4_checked : box12266_11_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram4_run box12266_11_gram4_left_eq box12266_11_gram4_right_eq box12266_11_gram5_checked box12266_11_gram12_checked

private def box12266_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_11_gram17_run0 : Option (Grid 12) := box12266_11_gram17_run0Rows.map Grid.ofRows
private theorem box12266_11_gram17_run0_eq : (box12266_11_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_11_gram17_run0 := by decide +kernel

private theorem box12266_11_gram17_run : box12266_11_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_11_gram17_run0 :=
  box12266_11_gram17_run0_eq

private def box12266_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram17_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box12266_11_gram17_left : Option (Grid 12) := box12266_11_gram17_leftRows.map Grid.ofRows
private theorem box12266_11_gram17_left_eq : splitChild? row12266Orientation.signs box12266_11_gram17_run0 0 0 4 6 (-162539828117555) false = box12266_11_gram17_left := by decide +kernel

private def box12266_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram17_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box12266_11_gram17_right : Option (Grid 12) := box12266_11_gram17_rightRows.map Grid.ofRows
private theorem box12266_11_gram17_right_eq : splitChild? row12266Orientation.signs box12266_11_gram17_run0 0 0 4 6 (-162539828117555) true = box12266_11_gram17_right := by decide +kernel

private def box12266_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram17_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_11_gram18_run0 : Option (Grid 12) := box12266_11_gram18_run0Rows.map Grid.ofRows
private theorem box12266_11_gram18_run0_eq : (box12266_11_gram17_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964)) = box12266_11_gram18_run0 := by decide +kernel

private theorem box12266_11_gram18_run : box12266_11_gram17_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964) = box12266_11_gram18_run0 :=
  box12266_11_gram18_run0_eq

private def box12266_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram18_run0 0 0 3 6 (70274246969371) false).map Grid.toRows)
private def box12266_11_gram18_left : Option (Grid 12) := box12266_11_gram18_leftRows.map Grid.ofRows
private theorem box12266_11_gram18_left_eq : splitChild? row12266Orientation.signs box12266_11_gram18_run0 0 0 3 6 (70274246969371) false = box12266_11_gram18_left := by decide +kernel

private def box12266_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram18_run0 0 0 3 6 (70274246969371) true).map Grid.toRows)
private def box12266_11_gram18_right : Option (Grid 12) := box12266_11_gram18_rightRows.map Grid.ofRows
private theorem box12266_11_gram18_right_eq : splitChild? row12266Orientation.signs box12266_11_gram18_run0 0 0 3 6 (70274246969371) true = box12266_11_gram18_right := by decide +kernel

private theorem box12266_11_gram19_run : box12266_11_gram18_left.bind (run row12266Orientation.signs 0 0x0) = box12266_11_gram18_left :=
  run_from_zero row12266Orientation.signs 0 box12266_11_gram18_left

private def box12266_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram18_left 0 0 3 4 (94017899261326) false).map Grid.toRows)
private def box12266_11_gram19_left : Option (Grid 12) := box12266_11_gram19_leftRows.map Grid.ofRows
private theorem box12266_11_gram19_left_eq : splitChild? row12266Orientation.signs box12266_11_gram18_left 0 0 3 4 (94017899261326) false = box12266_11_gram19_left := by decide +kernel

private def box12266_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram18_left 0 0 3 4 (94017899261326) true).map Grid.toRows)
private def box12266_11_gram19_right : Option (Grid 12) := box12266_11_gram19_rightRows.map Grid.ofRows
private theorem box12266_11_gram19_right_eq : splitChild? row12266Orientation.signs box12266_11_gram18_left 0 0 3 4 (94017899261326) true = box12266_11_gram19_right := by decide +kernel

private def box12266_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram19_left.bind (run row12266Orientation.signs 4 0x7430706360434031))).map Grid.toRows)
private def box12266_11_gram20_run0 : Option (Grid 12) := box12266_11_gram20_run0Rows.map Grid.ofRows
private theorem box12266_11_gram20_run0_eq : (box12266_11_gram19_left.bind (run row12266Orientation.signs 4 0x7430706360434031)) = box12266_11_gram20_run0 := by decide +kernel

private theorem box12266_11_gram20_run : box12266_11_gram19_left.bind (run row12266Orientation.signs 4 0x7430706360434031) = box12266_11_gram20_run0 :=
  box12266_11_gram20_run0_eq

private def box12266_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram20_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box12266_11_gram20_left : Option (Grid 12) := box12266_11_gram20_leftRows.map Grid.ofRows
private theorem box12266_11_gram20_left_eq : splitChild? row12266Orientation.signs box12266_11_gram20_run0 0 0 4 6 (-185380471069631) false = box12266_11_gram20_left := by decide +kernel

private def box12266_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram20_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box12266_11_gram20_right : Option (Grid 12) := box12266_11_gram20_rightRows.map Grid.ofRows
private theorem box12266_11_gram20_right_eq : splitChild? row12266Orientation.signs box12266_11_gram20_run0 0 0 4 6 (-185380471069631) true = box12266_11_gram20_right := by decide +kernel

private def box12266_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram20_left.bind (run row12266Orientation.signs 10 0x60949074607370439062603274a692a6a796a964))).map Grid.toRows)
private def box12266_11_gram21_run0 : Option (Grid 12) := box12266_11_gram21_run0Rows.map Grid.ofRows
private theorem box12266_11_gram21_run0_eq : (box12266_11_gram20_left.bind (run row12266Orientation.signs 10 0x60949074607370439062603274a692a6a796a964)) = box12266_11_gram21_run0 := by decide +kernel

private theorem box12266_11_gram21_run : box12266_11_gram20_left.bind (run row12266Orientation.signs 10 0x60949074607370439062603274a692a6a796a964) = box12266_11_gram21_run0 :=
  box12266_11_gram21_run0_eq

def box12266_11_gram21 : Tree 12 := .close 10 0x60949074607370439062603274a692a6a796a964
private theorem box12266_11_gram21_checked : box12266_11_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram21_run (by decide +kernel)

private def box12266_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram20_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964))).map Grid.toRows)
private def box12266_11_gram22_run0 : Option (Grid 12) := box12266_11_gram22_run0Rows.map Grid.ofRows
private theorem box12266_11_gram22_run0_eq : (box12266_11_gram20_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964)) = box12266_11_gram22_run0 := by decide +kernel

private theorem box12266_11_gram22_run : box12266_11_gram20_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964) = box12266_11_gram22_run0 :=
  box12266_11_gram22_run0_eq

def box12266_11_gram22 : Tree 12 := .close 4 0x704374a6a794a964
private theorem box12266_11_gram22_checked : box12266_11_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram22_run (by decide +kernel)

def box12266_11_gram20 : Tree 12 := .split 4 0x7430706360434031 4 6 (-185380471069631) box12266_11_gram21 box12266_11_gram22
private theorem box12266_11_gram20_checked : box12266_11_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram20_run box12266_11_gram20_left_eq box12266_11_gram20_right_eq box12266_11_gram21_checked box12266_11_gram22_checked

private def box12266_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram19_right.bind (run row12266Orientation.signs 32 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240213043104263a341423140313240431042314031))).map Grid.toRows)
private def box12266_11_gram23_run0 : Option (Grid 12) := box12266_11_gram23_run0Rows.map Grid.ofRows
private theorem box12266_11_gram23_run0_eq : (box12266_11_gram19_right.bind (run row12266Orientation.signs 32 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240213043104263a341423140313240431042314031)) = box12266_11_gram23_run0 := by decide +kernel

private def box12266_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram23_run0.bind (run row12266Orientation.signs 32 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031))).map Grid.toRows)
private def box12266_11_gram23_run32 : Option (Grid 12) := box12266_11_gram23_run32Rows.map Grid.ofRows
private theorem box12266_11_gram23_run32_eq : (box12266_11_gram23_run0.bind (run row12266Orientation.signs 32 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031)) = box12266_11_gram23_run32 := by decide +kernel

private def box12266_11_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram23_run32.bind (run row12266Orientation.signs 28 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a74260324231403132407430))).map Grid.toRows)
private def box12266_11_gram23_run64 : Option (Grid 12) := box12266_11_gram23_run64Rows.map Grid.ofRows
private theorem box12266_11_gram23_run64_eq : (box12266_11_gram23_run32.bind (run row12266Orientation.signs 28 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a74260324231403132407430)) = box12266_11_gram23_run64 := by decide +kernel

private theorem box12266_11_gram23_run : box12266_11_gram19_right.bind (run row12266Orientation.signs 92 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240213043104263a341423140313240431042314031) = box12266_11_gram23_run64 :=
  run_from_eq row12266Orientation.signs 32 60 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240213043104263a341423140313240431042314031 box12266_11_gram23_run0_eq (run_from_eq row12266Orientation.signs 32 28 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031 box12266_11_gram23_run32_eq (box12266_11_gram23_run64_eq))

def box12266_11_gram23 : Tree 12 := .close 92 0xa073a0437043a372a34272407430431074a64296a076709492749062a742743074a642967094927472639062a742603242314031324074302130431074a642969274726370636043a74242314031324074302130431074a64296927472634231a7213240a1407430213074a6a07672634263a04242314031a7213240a14021304310a07672634263706321436043a0426032423140313240213043104263423140313240213043104263a341423140313240431042314031
private theorem box12266_11_gram23_checked : box12266_11_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram23_run (by decide +kernel)

def box12266_11_gram19 : Tree 12 := .split 0 0x0 3 4 (94017899261326) box12266_11_gram20 box12266_11_gram23
private theorem box12266_11_gram19_checked : box12266_11_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram19_run box12266_11_gram19_left_eq box12266_11_gram19_right_eq box12266_11_gram20_checked box12266_11_gram23_checked

private def box12266_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram18_right.bind (run row12266Orientation.signs 24 0x423132402130423132404231324021304231324021304231324042312130324042767263324093a6a396a37642767263))).map Grid.toRows)
private def box12266_11_gram24_run0 : Option (Grid 12) := box12266_11_gram24_run0Rows.map Grid.ofRows
private theorem box12266_11_gram24_run0_eq : (box12266_11_gram18_right.bind (run row12266Orientation.signs 24 0x423132402130423132404231324021304231324021304231324042312130324042767263324093a6a396a37642767263)) = box12266_11_gram24_run0 := by decide +kernel

private theorem box12266_11_gram24_run : box12266_11_gram18_right.bind (run row12266Orientation.signs 24 0x423132402130423132404231324021304231324021304231324042312130324042767263324093a6a396a37642767263) = box12266_11_gram24_run0 :=
  box12266_11_gram24_run0_eq

private def box12266_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram24_run0 0 0 3 4 (94017899261326) false).map Grid.toRows)
private def box12266_11_gram24_left : Option (Grid 12) := box12266_11_gram24_leftRows.map Grid.ofRows
private theorem box12266_11_gram24_left_eq : splitChild? row12266Orientation.signs box12266_11_gram24_run0 0 0 3 4 (94017899261326) false = box12266_11_gram24_left := by decide +kernel

private def box12266_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram24_run0 0 0 3 4 (94017899261326) true).map Grid.toRows)
private def box12266_11_gram24_right : Option (Grid 12) := box12266_11_gram24_rightRows.map Grid.ofRows
private theorem box12266_11_gram24_right_eq : splitChild? row12266Orientation.signs box12266_11_gram24_run0 0 0 3 4 (94017899261326) true = box12266_11_gram24_right := by decide +kernel

private def box12266_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram24_left.bind (run row12266Orientation.signs 21 0x4320429632a4927492a342a374a693a64296a37692767263a73232407263a34242313240213040313240))).map Grid.toRows)
private def box12266_11_gram25_run0 : Option (Grid 12) := box12266_11_gram25_run0Rows.map Grid.ofRows
private theorem box12266_11_gram25_run0_eq : (box12266_11_gram24_left.bind (run row12266Orientation.signs 21 0x4320429632a4927492a342a374a693a64296a37692767263a73232407263a34242313240213040313240)) = box12266_11_gram25_run0 := by decide +kernel

private theorem box12266_11_gram25_run : box12266_11_gram24_left.bind (run row12266Orientation.signs 21 0x4320429632a4927492a342a374a693a64296a37692767263a73232407263a34242313240213040313240) = box12266_11_gram25_run0 :=
  box12266_11_gram25_run0_eq

def box12266_11_gram25 : Tree 12 := .close 21 0x4320429632a4927492a342a374a693a64296a37692767263a73232407263a34242313240213040313240
private theorem box12266_11_gram25_checked : box12266_11_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram25_run (by decide +kernel)

private def box12266_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram24_right.bind (run row12266Orientation.signs 32 0xa04343a2a342a042a0414031324043104296a376927442a3a342a7327432a1324231403132402140213043104296a37672639243a342a732423140313240213043107263a3424231403132402130))).map Grid.toRows)
private def box12266_11_gram26_run0 : Option (Grid 12) := box12266_11_gram26_run0Rows.map Grid.ofRows
private theorem box12266_11_gram26_run0_eq : (box12266_11_gram24_right.bind (run row12266Orientation.signs 32 0xa04343a2a342a042a0414031324043104296a376927442a3a342a7327432a1324231403132402140213043104296a37672639243a342a732423140313240213043107263a3424231403132402130)) = box12266_11_gram26_run0 := by decide +kernel

private def box12266_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram26_run0.bind (run row12266Orientation.signs 7 0xa04343a2a342a042a04140313240))).map Grid.toRows)
private def box12266_11_gram26_run32 : Option (Grid 12) := box12266_11_gram26_run32Rows.map Grid.ofRows
private theorem box12266_11_gram26_run32_eq : (box12266_11_gram26_run0.bind (run row12266Orientation.signs 7 0xa04343a2a342a042a04140313240)) = box12266_11_gram26_run32 := by decide +kernel

private theorem box12266_11_gram26_run : box12266_11_gram24_right.bind (run row12266Orientation.signs 39 0xa04343a2a342a042a0414031324043104296a376927442a3a342a7327432a1324231403132402140213043104296a37672639243a342a732423140313240213043107263a3424231403132402130) = box12266_11_gram26_run32 :=
  run_from_eq row12266Orientation.signs 32 7 0xa04343a2a342a042a0414031324043104296a376927442a3a342a7327432a1324231403132402140213043104296a37672639243a342a732423140313240213043107263a3424231403132402130 box12266_11_gram26_run0_eq (box12266_11_gram26_run32_eq)

def box12266_11_gram26 : Tree 12 := .close 39 0xa04343a2a342a042a0414031324043104296a376927442a3a342a7327432a1324231403132402140213043104296a37672639243a342a732423140313240213043107263a3424231403132402130
private theorem box12266_11_gram26_checked : box12266_11_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram26_run (by decide +kernel)

def box12266_11_gram24 : Tree 12 := .split 24 0x423132402130423132404231324021304231324021304231324042312130324042767263324093a6a396a37642767263 3 4 (94017899261326) box12266_11_gram25 box12266_11_gram26
private theorem box12266_11_gram24_checked : box12266_11_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram24_run box12266_11_gram24_left_eq box12266_11_gram24_right_eq box12266_11_gram25_checked box12266_11_gram26_checked

def box12266_11_gram18 : Tree 12 := .split 8 0x21303240429674a692a642a6a796a964 3 6 (70274246969371) box12266_11_gram19 box12266_11_gram24
private theorem box12266_11_gram18_checked : box12266_11_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram18_run box12266_11_gram18_left_eq box12266_11_gram18_right_eq box12266_11_gram19_checked box12266_11_gram24_checked

private def box12266_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram17_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_11_gram27_run0 : Option (Grid 12) := box12266_11_gram27_run0Rows.map Grid.ofRows
private theorem box12266_11_gram27_run0_eq : (box12266_11_gram17_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_11_gram27_run0 := by decide +kernel

private theorem box12266_11_gram27_run : box12266_11_gram17_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_11_gram27_run0 :=
  box12266_11_gram27_run0_eq

private def box12266_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram27_run0 0 0 3 6 (70274246969371) false).map Grid.toRows)
private def box12266_11_gram27_left : Option (Grid 12) := box12266_11_gram27_leftRows.map Grid.ofRows
private theorem box12266_11_gram27_left_eq : splitChild? row12266Orientation.signs box12266_11_gram27_run0 0 0 3 6 (70274246969371) false = box12266_11_gram27_left := by decide +kernel

private def box12266_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram27_run0 0 0 3 6 (70274246969371) true).map Grid.toRows)
private def box12266_11_gram27_right : Option (Grid 12) := box12266_11_gram27_rightRows.map Grid.ofRows
private theorem box12266_11_gram27_right_eq : splitChild? row12266Orientation.signs box12266_11_gram27_run0 0 0 3 6 (70274246969371) true = box12266_11_gram27_right := by decide +kernel

private def box12266_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram27_left.bind (run row12266Orientation.signs 15 0x40737063704360434031439663949341917474a6a7947430936470636043))).map Grid.toRows)
private def box12266_11_gram28_run0 : Option (Grid 12) := box12266_11_gram28_run0Rows.map Grid.ofRows
private theorem box12266_11_gram28_run0_eq : (box12266_11_gram27_left.bind (run row12266Orientation.signs 15 0x40737063704360434031439663949341917474a6a7947430936470636043)) = box12266_11_gram28_run0 := by decide +kernel

private theorem box12266_11_gram28_run : box12266_11_gram27_left.bind (run row12266Orientation.signs 15 0x40737063704360434031439663949341917474a6a7947430936470636043) = box12266_11_gram28_run0 :=
  box12266_11_gram28_run0_eq

def box12266_11_gram28 : Tree 12 := .close 15 0x40737063704360434031439663949341917474a6a7947430936470636043
private theorem box12266_11_gram28_checked : box12266_11_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram28_run (by decide +kernel)

private theorem box12266_11_gram29_run : box12266_11_gram27_right.bind (run row12266Orientation.signs 0 0x0) = box12266_11_gram27_right :=
  run_from_zero row12266Orientation.signs 0 box12266_11_gram27_right

private def box12266_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram27_right 0 0 3 4 (94017899261326) false).map Grid.toRows)
private def box12266_11_gram29_left : Option (Grid 12) := box12266_11_gram29_leftRows.map Grid.ofRows
private theorem box12266_11_gram29_left_eq : splitChild? row12266Orientation.signs box12266_11_gram27_right 0 0 3 4 (94017899261326) false = box12266_11_gram29_left := by decide +kernel

private def box12266_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram27_right 0 0 3 4 (94017899261326) true).map Grid.toRows)
private def box12266_11_gram29_right : Option (Grid 12) := box12266_11_gram29_rightRows.map Grid.ofRows
private theorem box12266_11_gram29_right_eq : splitChild? row12266Orientation.signs box12266_11_gram27_right 0 0 3 4 (94017899261326) true = box12266_11_gram29_right := by decide +kernel

private def box12266_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram29_left.bind (run row12266Orientation.signs 3 0xa39474314031))).map Grid.toRows)
private def box12266_11_gram30_run0 : Option (Grid 12) := box12266_11_gram30_run0Rows.map Grid.ofRows
private theorem box12266_11_gram30_run0_eq : (box12266_11_gram29_left.bind (run row12266Orientation.signs 3 0xa39474314031)) = box12266_11_gram30_run0 := by decide +kernel

private theorem box12266_11_gram30_run : box12266_11_gram29_left.bind (run row12266Orientation.signs 3 0xa39474314031) = box12266_11_gram30_run0 :=
  box12266_11_gram30_run0_eq

private def box12266_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram30_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box12266_11_gram30_left : Option (Grid 12) := box12266_11_gram30_leftRows.map Grid.ofRows
private theorem box12266_11_gram30_left_eq : splitChild? row12266Orientation.signs box12266_11_gram30_run0 0 0 4 6 (-139699185165479) false = box12266_11_gram30_left := by decide +kernel

private def box12266_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram30_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box12266_11_gram30_right : Option (Grid 12) := box12266_11_gram30_rightRows.map Grid.ofRows
private theorem box12266_11_gram30_right_eq : splitChild? row12266Orientation.signs box12266_11_gram30_run0 0 0 4 6 (-139699185165479) true = box12266_11_gram30_right := by decide +kernel

private def box12266_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram30_left.bind (run row12266Orientation.signs 19 0x7042703242a07240324074204296a07660737263a0437043324074a692a6a7964296a964a364))).map Grid.toRows)
private def box12266_11_gram31_run0 : Option (Grid 12) := box12266_11_gram31_run0Rows.map Grid.ofRows
private theorem box12266_11_gram31_run0_eq : (box12266_11_gram30_left.bind (run row12266Orientation.signs 19 0x7042703242a07240324074204296a07660737263a0437043324074a692a6a7964296a964a364)) = box12266_11_gram31_run0 := by decide +kernel

private theorem box12266_11_gram31_run : box12266_11_gram30_left.bind (run row12266Orientation.signs 19 0x7042703242a07240324074204296a07660737263a0437043324074a692a6a7964296a964a364) = box12266_11_gram31_run0 :=
  box12266_11_gram31_run0_eq

def box12266_11_gram31 : Tree 12 := .close 19 0x7042703242a07240324074204296a07660737263a0437043324074a692a6a7964296a964a364
private theorem box12266_11_gram31_checked : box12266_11_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram31_run (by decide +kernel)

private def box12266_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram30_right.bind (run row12266Orientation.signs 9 0xa694a97474636340743074a6a96470636043))).map Grid.toRows)
private def box12266_11_gram32_run0 : Option (Grid 12) := box12266_11_gram32_run0Rows.map Grid.ofRows
private theorem box12266_11_gram32_run0_eq : (box12266_11_gram30_right.bind (run row12266Orientation.signs 9 0xa694a97474636340743074a6a96470636043)) = box12266_11_gram32_run0 := by decide +kernel

private theorem box12266_11_gram32_run : box12266_11_gram30_right.bind (run row12266Orientation.signs 9 0xa694a97474636340743074a6a96470636043) = box12266_11_gram32_run0 :=
  box12266_11_gram32_run0_eq

def box12266_11_gram32 : Tree 12 := .close 9 0xa694a97474636340743074a6a96470636043
private theorem box12266_11_gram32_checked : box12266_11_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram32_run (by decide +kernel)

def box12266_11_gram30 : Tree 12 := .split 3 0xa39474314031 4 6 (-139699185165479) box12266_11_gram31 box12266_11_gram32
private theorem box12266_11_gram30_checked : box12266_11_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram30_run box12266_11_gram30_left_eq box12266_11_gram30_right_eq box12266_11_gram31_checked box12266_11_gram32_checked

private def box12266_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram29_right.bind (run row12266Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box12266_11_gram33_run0 : Option (Grid 12) := box12266_11_gram33_run0Rows.map Grid.ofRows
private theorem box12266_11_gram33_run0_eq : (box12266_11_gram29_right.bind (run row12266Orientation.signs 3 0x403143104031)) = box12266_11_gram33_run0 := by decide +kernel

private theorem box12266_11_gram33_run : box12266_11_gram29_right.bind (run row12266Orientation.signs 3 0x403143104031) = box12266_11_gram33_run0 :=
  box12266_11_gram33_run0_eq

private def box12266_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram33_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box12266_11_gram33_left : Option (Grid 12) := box12266_11_gram33_leftRows.map Grid.ofRows
private theorem box12266_11_gram33_left_eq : splitChild? row12266Orientation.signs box12266_11_gram33_run0 0 0 4 6 (-139699185165479) false = box12266_11_gram33_left := by decide +kernel

private def box12266_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram33_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box12266_11_gram33_right : Option (Grid 12) := box12266_11_gram33_rightRows.map Grid.ofRows
private theorem box12266_11_gram33_right_eq : splitChild? row12266Orientation.signs box12266_11_gram33_run0 0 0 4 6 (-139699185165479) true = box12266_11_gram33_right := by decide +kernel

private def box12266_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram33_left.bind (run row12266Orientation.signs 30 0xa076607370436043a0427042a7327432703260324231324021304296a376a394936472637431423132404310421074a692a6a7964296a96440314310))).map Grid.toRows)
private def box12266_11_gram34_run0 : Option (Grid 12) := box12266_11_gram34_run0Rows.map Grid.ofRows
private theorem box12266_11_gram34_run0_eq : (box12266_11_gram33_left.bind (run row12266Orientation.signs 30 0xa076607370436043a0427042a7327432703260324231324021304296a376a394936472637431423132404310421074a692a6a7964296a96440314310)) = box12266_11_gram34_run0 := by decide +kernel

private theorem box12266_11_gram34_run : box12266_11_gram33_left.bind (run row12266Orientation.signs 30 0xa076607370436043a0427042a7327432703260324231324021304296a376a394936472637431423132404310421074a692a6a7964296a96440314310) = box12266_11_gram34_run0 :=
  box12266_11_gram34_run0_eq

def box12266_11_gram34 : Tree 12 := .close 30 0xa076607370436043a0427042a7327432703260324231324021304296a376a394936472637431423132404310421074a692a6a7964296a96440314310
private theorem box12266_11_gram34_checked : box12266_11_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram34_run (by decide +kernel)

private def box12266_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram33_right.bind (run row12266Orientation.signs 3 0x634060434310))).map Grid.toRows)
private def box12266_11_gram35_run0 : Option (Grid 12) := box12266_11_gram35_run0Rows.map Grid.ofRows
private theorem box12266_11_gram35_run0_eq : (box12266_11_gram33_right.bind (run row12266Orientation.signs 3 0x634060434310)) = box12266_11_gram35_run0 := by decide +kernel

private theorem box12266_11_gram35_run : box12266_11_gram33_right.bind (run row12266Orientation.signs 3 0x634060434310) = box12266_11_gram35_run0 :=
  box12266_11_gram35_run0_eq

def box12266_11_gram35 : Tree 12 := .close 3 0x634060434310
private theorem box12266_11_gram35_checked : box12266_11_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram35_run (by decide +kernel)

def box12266_11_gram33 : Tree 12 := .split 3 0x403143104031 4 6 (-139699185165479) box12266_11_gram34 box12266_11_gram35
private theorem box12266_11_gram33_checked : box12266_11_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram33_run box12266_11_gram33_left_eq box12266_11_gram33_right_eq box12266_11_gram34_checked box12266_11_gram35_checked

def box12266_11_gram29 : Tree 12 := .split 0 0x0 3 4 (94017899261326) box12266_11_gram30 box12266_11_gram33
private theorem box12266_11_gram29_checked : box12266_11_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram29_run box12266_11_gram29_left_eq box12266_11_gram29_right_eq box12266_11_gram30_checked box12266_11_gram33_checked

def box12266_11_gram27 : Tree 12 := .split 2 0x74a6a964 3 6 (70274246969371) box12266_11_gram28 box12266_11_gram29
private theorem box12266_11_gram27_checked : box12266_11_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram27_run box12266_11_gram27_left_eq box12266_11_gram27_right_eq box12266_11_gram28_checked box12266_11_gram29_checked

def box12266_11_gram17 : Tree 12 := .split 1 0x4031 4 6 (-162539828117555) box12266_11_gram18 box12266_11_gram27
private theorem box12266_11_gram17_checked : box12266_11_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram17_run box12266_11_gram17_left_eq box12266_11_gram17_right_eq box12266_11_gram18_checked box12266_11_gram27_checked

def box12266_11_gram3 : Tree 12 := .split 0 0x0 3 4 (71177256309250) box12266_11_gram4 box12266_11_gram17
private theorem box12266_11_gram3_checked : box12266_11_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram3_run box12266_11_gram3_left_eq box12266_11_gram3_right_eq box12266_11_gram4_checked box12266_11_gram17_checked

private def box12266_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram2_right.bind (run row12266Orientation.signs 3 0xa37693766083))).map Grid.toRows)
private def box12266_11_gram36_run0 : Option (Grid 12) := box12266_11_gram36_run0Rows.map Grid.ofRows
private theorem box12266_11_gram36_run0_eq : (box12266_11_gram2_right.bind (run row12266Orientation.signs 3 0xa37693766083)) = box12266_11_gram36_run0 := by decide +kernel

private theorem box12266_11_gram36_run : box12266_11_gram2_right.bind (run row12266Orientation.signs 3 0xa37693766083) = box12266_11_gram36_run0 :=
  box12266_11_gram36_run0_eq

private def box12266_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram36_run0 0 0 3 4 (71177256309250) false).map Grid.toRows)
private def box12266_11_gram36_left : Option (Grid 12) := box12266_11_gram36_leftRows.map Grid.ofRows
private theorem box12266_11_gram36_left_eq : splitChild? row12266Orientation.signs box12266_11_gram36_run0 0 0 3 4 (71177256309250) false = box12266_11_gram36_left := by decide +kernel

private def box12266_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram36_run0 0 0 3 4 (71177256309250) true).map Grid.toRows)
private def box12266_11_gram36_right : Option (Grid 12) := box12266_11_gram36_rightRows.map Grid.ofRows
private theorem box12266_11_gram36_right_eq : splitChild? row12266Orientation.signs box12266_11_gram36_run0 0 0 3 4 (71177256309250) true = box12266_11_gram36_right := by decide +kernel

private def box12266_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram36_left.bind (run row12266Orientation.signs 1 0x7431))).map Grid.toRows)
private def box12266_11_gram37_run0 : Option (Grid 12) := box12266_11_gram37_run0Rows.map Grid.ofRows
private theorem box12266_11_gram37_run0_eq : (box12266_11_gram36_left.bind (run row12266Orientation.signs 1 0x7431)) = box12266_11_gram37_run0 := by decide +kernel

private theorem box12266_11_gram37_run : box12266_11_gram36_left.bind (run row12266Orientation.signs 1 0x7431) = box12266_11_gram37_run0 :=
  box12266_11_gram37_run0_eq

private def box12266_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram37_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box12266_11_gram37_left : Option (Grid 12) := box12266_11_gram37_leftRows.map Grid.ofRows
private theorem box12266_11_gram37_left_eq : splitChild? row12266Orientation.signs box12266_11_gram37_run0 0 0 4 6 (-162539828117555) false = box12266_11_gram37_left := by decide +kernel

private def box12266_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram37_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box12266_11_gram37_right : Option (Grid 12) := box12266_11_gram37_rightRows.map Grid.ofRows
private theorem box12266_11_gram37_right_eq : splitChild? row12266Orientation.signs box12266_11_gram37_run0 0 0 4 6 (-162539828117555) true = box12266_11_gram37_right := by decide +kernel

private def box12266_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram37_left.bind (run row12266Orientation.signs 4 0xa394a7966394a964))).map Grid.toRows)
private def box12266_11_gram38_run0 : Option (Grid 12) := box12266_11_gram38_run0Rows.map Grid.ofRows
private theorem box12266_11_gram38_run0_eq : (box12266_11_gram37_left.bind (run row12266Orientation.signs 4 0xa394a7966394a964)) = box12266_11_gram38_run0 := by decide +kernel

private theorem box12266_11_gram38_run : box12266_11_gram37_left.bind (run row12266Orientation.signs 4 0xa394a7966394a964) = box12266_11_gram38_run0 :=
  box12266_11_gram38_run0_eq

private def box12266_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram38_run0 0 0 3 6 (154269091069924) false).map Grid.toRows)
private def box12266_11_gram38_left : Option (Grid 12) := box12266_11_gram38_leftRows.map Grid.ofRows
private theorem box12266_11_gram38_left_eq : splitChild? row12266Orientation.signs box12266_11_gram38_run0 0 0 3 6 (154269091069924) false = box12266_11_gram38_left := by decide +kernel

private def box12266_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram38_run0 0 0 3 6 (154269091069924) true).map Grid.toRows)
private def box12266_11_gram38_right : Option (Grid 12) := box12266_11_gram38_rightRows.map Grid.ofRows
private theorem box12266_11_gram38_right_eq : splitChild? row12266Orientation.signs box12266_11_gram38_run0 0 0 3 6 (154269091069924) true = box12266_11_gram38_right := by decide +kernel

private def box12266_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram38_left.bind (run row12266Orientation.signs 20 0x321032a442a3a342213032a993a64296a37692a3a793a943a34293a6a396429692a3a94393a6a376))).map Grid.toRows)
private def box12266_11_gram39_run0 : Option (Grid 12) := box12266_11_gram39_run0Rows.map Grid.ofRows
private theorem box12266_11_gram39_run0_eq : (box12266_11_gram38_left.bind (run row12266Orientation.signs 20 0x321032a442a3a342213032a993a64296a37692a3a793a943a34293a6a396429692a3a94393a6a376)) = box12266_11_gram39_run0 := by decide +kernel

private theorem box12266_11_gram39_run : box12266_11_gram38_left.bind (run row12266Orientation.signs 20 0x321032a442a3a342213032a993a64296a37692a3a793a943a34293a6a396429692a3a94393a6a376) = box12266_11_gram39_run0 :=
  box12266_11_gram39_run0_eq

def box12266_11_gram39 : Tree 12 := .close 20 0x321032a442a3a342213032a993a64296a37692a3a793a943a34293a6a396429692a3a94393a6a376
private theorem box12266_11_gram39_checked : box12266_11_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram39_run (by decide +kernel)

private def box12266_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram38_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376))).map Grid.toRows)
private def box12266_11_gram40_run0 : Option (Grid 12) := box12266_11_gram40_run0Rows.map Grid.ofRows
private theorem box12266_11_gram40_run0_eq : (box12266_11_gram38_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376)) = box12266_11_gram40_run0 := by decide +kernel

private theorem box12266_11_gram40_run : box12266_11_gram38_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376) = box12266_11_gram40_run0 :=
  box12266_11_gram40_run0_eq

def box12266_11_gram40 : Tree 12 := .close 7 0xa396a376a793a94393a6a396a376
private theorem box12266_11_gram40_checked : box12266_11_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram40_run (by decide +kernel)

def box12266_11_gram38 : Tree 12 := .split 4 0xa394a7966394a964 3 6 (154269091069924) box12266_11_gram39 box12266_11_gram40
private theorem box12266_11_gram38_checked : box12266_11_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram38_run box12266_11_gram38_left_eq box12266_11_gram38_right_eq box12266_11_gram39_checked box12266_11_gram40_checked

private def box12266_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram37_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_11_gram41_run0 : Option (Grid 12) := box12266_11_gram41_run0Rows.map Grid.ofRows
private theorem box12266_11_gram41_run0_eq : (box12266_11_gram37_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_11_gram41_run0 := by decide +kernel

private theorem box12266_11_gram41_run : box12266_11_gram37_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_11_gram41_run0 :=
  box12266_11_gram41_run0_eq

private def box12266_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram41_run0 0 0 3 6 (159830800097917) false).map Grid.toRows)
private def box12266_11_gram41_left : Option (Grid 12) := box12266_11_gram41_leftRows.map Grid.ofRows
private theorem box12266_11_gram41_left_eq : splitChild? row12266Orientation.signs box12266_11_gram41_run0 0 0 3 6 (159830800097917) false = box12266_11_gram41_left := by decide +kernel

private def box12266_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram41_run0 0 0 3 6 (159830800097917) true).map Grid.toRows)
private def box12266_11_gram41_right : Option (Grid 12) := box12266_11_gram41_rightRows.map Grid.ofRows
private theorem box12266_11_gram41_right_eq : splitChild? row12266Orientation.signs box12266_11_gram41_run0 0 0 3 6 (159830800097917) true = box12266_11_gram41_right := by decide +kernel

private def box12266_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram41_left.bind (run row12266Orientation.signs 31 0xa376a79474a6a79474a6a79474a6a794a39474a693a6a794a39474a693a6a376a794a39474a693a6a794a39474a6a79474a6a79474a6a79474a6a79474a6))).map Grid.toRows)
private def box12266_11_gram42_run0 : Option (Grid 12) := box12266_11_gram42_run0Rows.map Grid.ofRows
private theorem box12266_11_gram42_run0_eq : (box12266_11_gram41_left.bind (run row12266Orientation.signs 31 0xa376a79474a6a79474a6a79474a6a794a39474a693a6a794a39474a693a6a376a794a39474a693a6a794a39474a6a79474a6a79474a6a79474a6a79474a6)) = box12266_11_gram42_run0 := by decide +kernel

private theorem box12266_11_gram42_run : box12266_11_gram41_left.bind (run row12266Orientation.signs 31 0xa376a79474a6a79474a6a79474a6a794a39474a693a6a794a39474a693a6a376a794a39474a693a6a794a39474a6a79474a6a79474a6a79474a6a79474a6) = box12266_11_gram42_run0 :=
  box12266_11_gram42_run0_eq

private def box12266_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram42_run0 0 0 3 4 (48336613357174) false).map Grid.toRows)
private def box12266_11_gram42_left : Option (Grid 12) := box12266_11_gram42_leftRows.map Grid.ofRows
private theorem box12266_11_gram42_left_eq : splitChild? row12266Orientation.signs box12266_11_gram42_run0 0 0 3 4 (48336613357174) false = box12266_11_gram42_left := by decide +kernel

private def box12266_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram42_run0 0 0 3 4 (48336613357174) true).map Grid.toRows)
private def box12266_11_gram42_right : Option (Grid 12) := box12266_11_gram42_rightRows.map Grid.ofRows
private theorem box12266_11_gram42_right_eq : splitChild? row12266Orientation.signs box12266_11_gram42_run0 0 0 3 4 (48336613357174) true = box12266_11_gram42_right := by decide +kernel

private def box12266_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram42_left.bind (run row12266Orientation.signs 5 0xa3949374a96464a37431))).map Grid.toRows)
private def box12266_11_gram43_run0 : Option (Grid 12) := box12266_11_gram43_run0Rows.map Grid.ofRows
private theorem box12266_11_gram43_run0_eq : (box12266_11_gram42_left.bind (run row12266Orientation.signs 5 0xa3949374a96464a37431)) = box12266_11_gram43_run0 := by decide +kernel

private theorem box12266_11_gram43_run : box12266_11_gram42_left.bind (run row12266Orientation.signs 5 0xa3949374a96464a37431) = box12266_11_gram43_run0 :=
  box12266_11_gram43_run0_eq

def box12266_11_gram43 : Tree 12 := .close 5 0xa3949374a96464a37431
private theorem box12266_11_gram43_checked : box12266_11_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram43_run (by decide +kernel)

private def box12266_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram42_right.bind (run row12266Orientation.signs 15 0xa64343a6a37663a4a794a394a96464a374a693a6a376a794a394a96464a3))).map Grid.toRows)
private def box12266_11_gram44_run0 : Option (Grid 12) := box12266_11_gram44_run0Rows.map Grid.ofRows
private theorem box12266_11_gram44_run0_eq : (box12266_11_gram42_right.bind (run row12266Orientation.signs 15 0xa64343a6a37663a4a794a394a96464a374a693a6a376a794a394a96464a3)) = box12266_11_gram44_run0 := by decide +kernel

private theorem box12266_11_gram44_run : box12266_11_gram42_right.bind (run row12266Orientation.signs 15 0xa64343a6a37663a4a794a394a96464a374a693a6a376a794a394a96464a3) = box12266_11_gram44_run0 :=
  box12266_11_gram44_run0_eq

def box12266_11_gram44 : Tree 12 := .close 15 0xa64343a6a37663a4a794a394a96464a374a693a6a376a794a394a96464a3
private theorem box12266_11_gram44_checked : box12266_11_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram44_run (by decide +kernel)

def box12266_11_gram42 : Tree 12 := .split 31 0xa376a79474a6a79474a6a79474a6a794a39474a693a6a794a39474a693a6a376a794a39474a693a6a794a39474a6a79474a6a79474a6a79474a6a79474a6 3 4 (48336613357174) box12266_11_gram43 box12266_11_gram44
private theorem box12266_11_gram42_checked : box12266_11_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram42_run box12266_11_gram42_left_eq box12266_11_gram42_right_eq box12266_11_gram43_checked box12266_11_gram44_checked

private def box12266_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram41_right.bind (run row12266Orientation.signs 29 0xa973a9439743a7327432726142612130321074a693a64296a3769276a3947263a721726032606130213093763276a19470836083876370639143))).map Grid.toRows)
private def box12266_11_gram45_run0 : Option (Grid 12) := box12266_11_gram45_run0Rows.map Grid.ofRows
private theorem box12266_11_gram45_run0_eq : (box12266_11_gram41_right.bind (run row12266Orientation.signs 29 0xa973a9439743a7327432726142612130321074a693a64296a3769276a3947263a721726032606130213093763276a19470836083876370639143)) = box12266_11_gram45_run0 := by decide +kernel

private theorem box12266_11_gram45_run : box12266_11_gram41_right.bind (run row12266Orientation.signs 29 0xa973a9439743a7327432726142612130321074a693a64296a3769276a3947263a721726032606130213093763276a19470836083876370639143) = box12266_11_gram45_run0 :=
  box12266_11_gram45_run0_eq

def box12266_11_gram45 : Tree 12 := .close 29 0xa973a9439743a7327432726142612130321074a693a64296a3769276a3947263a721726032606130213093763276a19470836083876370639143
private theorem box12266_11_gram45_checked : box12266_11_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram45_run (by decide +kernel)

def box12266_11_gram41 : Tree 12 := .split 1 0xa964 3 6 (159830800097917) box12266_11_gram42 box12266_11_gram45
private theorem box12266_11_gram41_checked : box12266_11_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram41_run box12266_11_gram41_left_eq box12266_11_gram41_right_eq box12266_11_gram42_checked box12266_11_gram45_checked

def box12266_11_gram37 : Tree 12 := .split 1 0x7431 4 6 (-162539828117555) box12266_11_gram38 box12266_11_gram41
private theorem box12266_11_gram37_checked : box12266_11_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram37_run box12266_11_gram37_left_eq box12266_11_gram37_right_eq box12266_11_gram38_checked box12266_11_gram41_checked

private def box12266_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram36_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_11_gram46_run0 : Option (Grid 12) := box12266_11_gram46_run0Rows.map Grid.ofRows
private theorem box12266_11_gram46_run0_eq : (box12266_11_gram36_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_11_gram46_run0 := by decide +kernel

private theorem box12266_11_gram46_run : box12266_11_gram36_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_11_gram46_run0 :=
  box12266_11_gram46_run0_eq

private def box12266_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram46_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box12266_11_gram46_left : Option (Grid 12) := box12266_11_gram46_leftRows.map Grid.ofRows
private theorem box12266_11_gram46_left_eq : splitChild? row12266Orientation.signs box12266_11_gram46_run0 0 0 4 6 (-162539828117555) false = box12266_11_gram46_left := by decide +kernel

private def box12266_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram46_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box12266_11_gram46_right : Option (Grid 12) := box12266_11_gram46_rightRows.map Grid.ofRows
private theorem box12266_11_gram46_right_eq : splitChild? row12266Orientation.signs box12266_11_gram46_run0 0 0 4 6 (-162539828117555) true = box12266_11_gram46_right := by decide +kernel

private def box12266_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram46_left.bind (run row12266Orientation.signs 19 0x42312130324042313240213042313240213042633240429674a692a642a6a796a3966394a964))).map Grid.toRows)
private def box12266_11_gram47_run0 : Option (Grid 12) := box12266_11_gram47_run0Rows.map Grid.ofRows
private theorem box12266_11_gram47_run0_eq : (box12266_11_gram46_left.bind (run row12266Orientation.signs 19 0x42312130324042313240213042313240213042633240429674a692a642a6a796a3966394a964)) = box12266_11_gram47_run0 := by decide +kernel

private theorem box12266_11_gram47_run : box12266_11_gram46_left.bind (run row12266Orientation.signs 19 0x42312130324042313240213042313240213042633240429674a692a642a6a796a3966394a964) = box12266_11_gram47_run0 :=
  box12266_11_gram47_run0_eq

private def box12266_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram47_run0 0 0 3 6 (150072712657303) false).map Grid.toRows)
private def box12266_11_gram47_left : Option (Grid 12) := box12266_11_gram47_leftRows.map Grid.ofRows
private theorem box12266_11_gram47_left_eq : splitChild? row12266Orientation.signs box12266_11_gram47_run0 0 0 3 6 (150072712657303) false = box12266_11_gram47_left := by decide +kernel

private def box12266_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram47_run0 0 0 3 6 (150072712657303) true).map Grid.toRows)
private def box12266_11_gram47_right : Option (Grid 12) := box12266_11_gram47_rightRows.map Grid.ofRows
private theorem box12266_11_gram47_right_eq : splitChild? row12266Orientation.signs box12266_11_gram47_run0 0 0 3 6 (150072712657303) true = box12266_11_gram47_right := by decide +kernel

private def box12266_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram47_left.bind (run row12266Orientation.signs 32 0xa293a94393a243a2a342324093a6a296a37692a342a3426343a2a342a932a732324093a64296a37692a34263a342a732324093a64296a376927642767263a34242313240))).map Grid.toRows)
private def box12266_11_gram48_run0 : Option (Grid 12) := box12266_11_gram48_run0Rows.map Grid.ofRows
private theorem box12266_11_gram48_run0_eq : (box12266_11_gram47_left.bind (run row12266Orientation.signs 32 0xa293a94393a243a2a342324093a6a296a37692a342a3426343a2a342a932a732324093a64296a37692a34263a342a732324093a64296a376927642767263a34242313240)) = box12266_11_gram48_run0 := by decide +kernel

private def box12266_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram48_run0.bind (run row12266Orientation.signs 2 0xa293a943))).map Grid.toRows)
private def box12266_11_gram48_run32 : Option (Grid 12) := box12266_11_gram48_run32Rows.map Grid.ofRows
private theorem box12266_11_gram48_run32_eq : (box12266_11_gram48_run0.bind (run row12266Orientation.signs 2 0xa293a943)) = box12266_11_gram48_run32 := by decide +kernel

private theorem box12266_11_gram48_run : box12266_11_gram47_left.bind (run row12266Orientation.signs 34 0xa293a94393a243a2a342324093a6a296a37692a342a3426343a2a342a932a732324093a64296a37692a34263a342a732324093a64296a376927642767263a34242313240) = box12266_11_gram48_run32 :=
  run_from_eq row12266Orientation.signs 32 2 0xa293a94393a243a2a342324093a6a296a37692a342a3426343a2a342a932a732324093a64296a37692a34263a342a732324093a64296a376927642767263a34242313240 box12266_11_gram48_run0_eq (box12266_11_gram48_run32_eq)

def box12266_11_gram48 : Tree 12 := .close 34 0xa293a94393a243a2a342324093a6a296a37692a342a3426343a2a342a932a732324093a64296a37692a34263a342a732324093a64296a376927642767263a34242313240
private theorem box12266_11_gram48_checked : box12266_11_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram48_run (by decide +kernel)

private def box12266_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram47_right.bind (run row12266Orientation.signs 14 0x329442939243423132404230213093a64296a3769276327672634263))).map Grid.toRows)
private def box12266_11_gram49_run0 : Option (Grid 12) := box12266_11_gram49_run0Rows.map Grid.ofRows
private theorem box12266_11_gram49_run0_eq : (box12266_11_gram47_right.bind (run row12266Orientation.signs 14 0x329442939243423132404230213093a64296a3769276327672634263)) = box12266_11_gram49_run0 := by decide +kernel

private theorem box12266_11_gram49_run : box12266_11_gram47_right.bind (run row12266Orientation.signs 14 0x329442939243423132404230213093a64296a3769276327672634263) = box12266_11_gram49_run0 :=
  box12266_11_gram49_run0_eq

def box12266_11_gram49 : Tree 12 := .close 14 0x329442939243423132404230213093a64296a3769276327672634263
private theorem box12266_11_gram49_checked : box12266_11_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram49_run (by decide +kernel)

def box12266_11_gram47 : Tree 12 := .split 19 0x42312130324042313240213042313240213042633240429674a692a642a6a796a3966394a964 3 6 (150072712657303) box12266_11_gram48 box12266_11_gram49
private theorem box12266_11_gram47_checked : box12266_11_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram47_run box12266_11_gram47_left_eq box12266_11_gram47_right_eq box12266_11_gram48_checked box12266_11_gram49_checked

private def box12266_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram46_right.bind (run row12266Orientation.signs 4 0x914393a6a394a964))).map Grid.toRows)
private def box12266_11_gram50_run0 : Option (Grid 12) := box12266_11_gram50_run0Rows.map Grid.ofRows
private theorem box12266_11_gram50_run0_eq : (box12266_11_gram46_right.bind (run row12266Orientation.signs 4 0x914393a6a394a964)) = box12266_11_gram50_run0 := by decide +kernel

private theorem box12266_11_gram50_run : box12266_11_gram46_right.bind (run row12266Orientation.signs 4 0x914393a6a394a964) = box12266_11_gram50_run0 :=
  box12266_11_gram50_run0_eq

private def box12266_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram50_run0 0 0 3 6 (159830800097917) false).map Grid.toRows)
private def box12266_11_gram50_left : Option (Grid 12) := box12266_11_gram50_leftRows.map Grid.ofRows
private theorem box12266_11_gram50_left_eq : splitChild? row12266Orientation.signs box12266_11_gram50_run0 0 0 3 6 (159830800097917) false = box12266_11_gram50_left := by decide +kernel

private def box12266_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram50_run0 0 0 3 6 (159830800097917) true).map Grid.toRows)
private def box12266_11_gram50_right : Option (Grid 12) := box12266_11_gram50_rightRows.map Grid.ofRows
private theorem box12266_11_gram50_right_eq : splitChild? row12266Orientation.signs box12266_11_gram50_run0 0 0 3 6 (159830800097917) true = box12266_11_gram50_right := by decide +kernel

private def box12266_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram50_left.bind (run row12266Orientation.signs 6 0x93a6a39493a6a37672637063))).map Grid.toRows)
private def box12266_11_gram51_run0 : Option (Grid 12) := box12266_11_gram51_run0Rows.map Grid.ofRows
private theorem box12266_11_gram51_run0_eq : (box12266_11_gram50_left.bind (run row12266Orientation.signs 6 0x93a6a39493a6a37672637063)) = box12266_11_gram51_run0 := by decide +kernel

private theorem box12266_11_gram51_run : box12266_11_gram50_left.bind (run row12266Orientation.signs 6 0x93a6a39493a6a37672637063) = box12266_11_gram51_run0 :=
  box12266_11_gram51_run0_eq

private def box12266_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram51_run0 0 0 3 4 (94017899261326) false).map Grid.toRows)
private def box12266_11_gram51_left : Option (Grid 12) := box12266_11_gram51_leftRows.map Grid.ofRows
private theorem box12266_11_gram51_left_eq : splitChild? row12266Orientation.signs box12266_11_gram51_run0 0 0 3 4 (94017899261326) false = box12266_11_gram51_left := by decide +kernel

private def box12266_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram51_run0 0 0 3 4 (94017899261326) true).map Grid.toRows)
private def box12266_11_gram51_right : Option (Grid 12) := box12266_11_gram51_rightRows.map Grid.ofRows
private theorem box12266_11_gram51_right_eq : splitChild? row12266Orientation.signs box12266_11_gram51_run0 0 0 3 4 (94017899261326) true = box12266_11_gram51_right := by decide +kernel

private def box12266_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram51_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_11_gram52_run0 : Option (Grid 12) := box12266_11_gram52_run0Rows.map Grid.ofRows
private theorem box12266_11_gram52_run0_eq : (box12266_11_gram51_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_11_gram52_run0 := by decide +kernel

private theorem box12266_11_gram52_run : box12266_11_gram51_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_11_gram52_run0 :=
  box12266_11_gram52_run0_eq

private def box12266_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram52_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box12266_11_gram52_left : Option (Grid 12) := box12266_11_gram52_leftRows.map Grid.ofRows
private theorem box12266_11_gram52_left_eq : splitChild? row12266Orientation.signs box12266_11_gram52_run0 0 0 4 6 (-139699185165479) false = box12266_11_gram52_left := by decide +kernel

private def box12266_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_11_gram52_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box12266_11_gram52_right : Option (Grid 12) := box12266_11_gram52_rightRows.map Grid.ofRows
private theorem box12266_11_gram52_right_eq : splitChild? row12266Orientation.signs box12266_11_gram52_run0 0 0 4 6 (-139699185165479) true = box12266_11_gram52_right := by decide +kernel

private def box12266_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram52_left.bind (run row12266Orientation.signs 16 0x4032423132702170724032407420429642637043324074a692a6a7964296a964))).map Grid.toRows)
private def box12266_11_gram53_run0 : Option (Grid 12) := box12266_11_gram53_run0Rows.map Grid.ofRows
private theorem box12266_11_gram53_run0_eq : (box12266_11_gram52_left.bind (run row12266Orientation.signs 16 0x4032423132702170724032407420429642637043324074a692a6a7964296a964)) = box12266_11_gram53_run0 := by decide +kernel

private theorem box12266_11_gram53_run : box12266_11_gram52_left.bind (run row12266Orientation.signs 16 0x4032423132702170724032407420429642637043324074a692a6a7964296a964) = box12266_11_gram53_run0 :=
  box12266_11_gram53_run0_eq

def box12266_11_gram53 : Tree 12 := .close 16 0x4032423132702170724032407420429642637043324074a692a6a7964296a964
private theorem box12266_11_gram53_checked : box12266_11_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box12266_11_gram53_run (by decide +kernel)

private def box12266_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram52_right.bind (run row12266Orientation.signs 22 0xa076a073a04270426042a73260324231217032402140742042969276a39472637043324074a693a64296a964))).map Grid.toRows)
private def box12266_11_gram54_run0 : Option (Grid 12) := box12266_11_gram54_run0Rows.map Grid.ofRows
private theorem box12266_11_gram54_run0_eq : (box12266_11_gram52_right.bind (run row12266Orientation.signs 22 0xa076a073a04270426042a73260324231217032402140742042969276a39472637043324074a693a64296a964)) = box12266_11_gram54_run0 := by decide +kernel

private theorem box12266_11_gram54_run : box12266_11_gram52_right.bind (run row12266Orientation.signs 22 0xa076a073a04270426042a73260324231217032402140742042969276a39472637043324074a693a64296a964) = box12266_11_gram54_run0 :=
  box12266_11_gram54_run0_eq

def box12266_11_gram54 : Tree 12 := .close 22 0xa076a073a04270426042a73260324231217032402140742042969276a39472637043324074a693a64296a964
private theorem box12266_11_gram54_checked : box12266_11_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram54_run (by decide +kernel)

def box12266_11_gram52 : Tree 12 := .split 3 0x421074314031 4 6 (-139699185165479) box12266_11_gram53 box12266_11_gram54
private theorem box12266_11_gram52_checked : box12266_11_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram52_run box12266_11_gram52_left_eq box12266_11_gram52_right_eq box12266_11_gram53_checked box12266_11_gram54_checked

private def box12266_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram51_right.bind (run row12266Orientation.signs 26 0x74324271724032402130742074a6429672639243a732423132402130429692767263324043104296927140314310421091434031))).map Grid.toRows)
private def box12266_11_gram55_run0 : Option (Grid 12) := box12266_11_gram55_run0Rows.map Grid.ofRows
private theorem box12266_11_gram55_run0_eq : (box12266_11_gram51_right.bind (run row12266Orientation.signs 26 0x74324271724032402130742074a6429672639243a732423132402130429692767263324043104296927140314310421091434031)) = box12266_11_gram55_run0 := by decide +kernel

private theorem box12266_11_gram55_run : box12266_11_gram51_right.bind (run row12266Orientation.signs 26 0x74324271724032402130742074a6429672639243a732423132402130429692767263324043104296927140314310421091434031) = box12266_11_gram55_run0 :=
  box12266_11_gram55_run0_eq

def box12266_11_gram55 : Tree 12 := .close 26 0x74324271724032402130742074a6429672639243a732423132402130429692767263324043104296927140314310421091434031
private theorem box12266_11_gram55_checked : box12266_11_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram55_run (by decide +kernel)

def box12266_11_gram51 : Tree 12 := .split 6 0x93a6a39493a6a37672637063 3 4 (94017899261326) box12266_11_gram52 box12266_11_gram55
private theorem box12266_11_gram51_checked : box12266_11_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram51_run box12266_11_gram51_left_eq box12266_11_gram51_right_eq box12266_11_gram52_checked box12266_11_gram55_checked

private def box12266_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_11_gram50_right.bind (run row12266Orientation.signs 10 0x4320429692717260213032767083608387637063))).map Grid.toRows)
private def box12266_11_gram56_run0 : Option (Grid 12) := box12266_11_gram56_run0Rows.map Grid.ofRows
private theorem box12266_11_gram56_run0_eq : (box12266_11_gram50_right.bind (run row12266Orientation.signs 10 0x4320429692717260213032767083608387637063)) = box12266_11_gram56_run0 := by decide +kernel

private theorem box12266_11_gram56_run : box12266_11_gram50_right.bind (run row12266Orientation.signs 10 0x4320429692717260213032767083608387637063) = box12266_11_gram56_run0 :=
  box12266_11_gram56_run0_eq

def box12266_11_gram56 : Tree 12 := .close 10 0x4320429692717260213032767083608387637063
private theorem box12266_11_gram56_checked : box12266_11_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box12266_11_gram56_run (by decide +kernel)

def box12266_11_gram50 : Tree 12 := .split 4 0x914393a6a394a964 3 6 (159830800097917) box12266_11_gram51 box12266_11_gram56
private theorem box12266_11_gram50_checked : box12266_11_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram50_run box12266_11_gram50_left_eq box12266_11_gram50_right_eq box12266_11_gram51_checked box12266_11_gram56_checked

def box12266_11_gram46 : Tree 12 := .split 1 0x4031 4 6 (-162539828117555) box12266_11_gram47 box12266_11_gram50
private theorem box12266_11_gram46_checked : box12266_11_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram46_run box12266_11_gram46_left_eq box12266_11_gram46_right_eq box12266_11_gram47_checked box12266_11_gram50_checked

def box12266_11_gram36 : Tree 12 := .split 3 0xa37693766083 3 4 (71177256309250) box12266_11_gram37 box12266_11_gram46
private theorem box12266_11_gram36_checked : box12266_11_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_11_gram36_run box12266_11_gram36_left_eq box12266_11_gram36_right_eq box12266_11_gram37_checked box12266_11_gram46_checked

def box12266_11_gram2 : Tree 12 := .split 0 0x0 3 6 (115052523533644) box12266_11_gram3 box12266_11_gram36
theorem box12266_11_gram2_checked : box12266_11_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_11_gram2_run box12266_11_gram2_left_eq box12266_11_gram2_right_eq box12266_11_gram3_checked box12266_11_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
