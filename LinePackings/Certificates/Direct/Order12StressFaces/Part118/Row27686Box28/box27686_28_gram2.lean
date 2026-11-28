module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_28_gram2_run0 : Option (Grid 12) := box27686_28_gram2_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2_run0_eq : (box27686_28_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_28_gram2_run0 := by decide +kernel

private theorem box27686_28_gram2_run : box27686_28_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_28_gram2_run0 :=
  box27686_28_gram2_run0_eq

private def box27686_28_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2_run0 0 0 1 7 (-118961533023875) false).map Grid.toRows)
private def box27686_28_gram2_left : Option (Grid 12) := box27686_28_gram2_leftRows.map Grid.ofRows
private theorem box27686_28_gram2_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2_run0 0 0 1 7 (-118961533023875) false = box27686_28_gram2_left := by decide +kernel

private def box27686_28_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2_run0 0 0 1 7 (-118961533023875) true).map Grid.toRows)
private def box27686_28_gram2_right : Option (Grid 12) := box27686_28_gram2_rightRows.map Grid.ofRows
private theorem box27686_28_gram2_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2_run0 0 0 1 7 (-118961533023875) true = box27686_28_gram2_right := by decide +kernel

private def box27686_28_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2_left.bind (run row27686Orientation.signs 3 0x9174a0737341))).map Grid.toRows)
private def box27686_28_gram3_run0 : Option (Grid 12) := box27686_28_gram3_run0Rows.map Grid.ofRows
private theorem box27686_28_gram3_run0_eq : (box27686_28_gram2_left.bind (run row27686Orientation.signs 3 0x9174a0737341)) = box27686_28_gram3_run0 := by decide +kernel

private theorem box27686_28_gram3_run : box27686_28_gram2_left.bind (run row27686Orientation.signs 3 0x9174a0737341) = box27686_28_gram3_run0 :=
  box27686_28_gram3_run0_eq

private def box27686_28_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram3_run0 0 0 1 10 (118961533023874) false).map Grid.toRows)
private def box27686_28_gram3_left : Option (Grid 12) := box27686_28_gram3_leftRows.map Grid.ofRows
private theorem box27686_28_gram3_left_eq : splitChild? row27686Orientation.signs box27686_28_gram3_run0 0 0 1 10 (118961533023874) false = box27686_28_gram3_left := by decide +kernel

private def box27686_28_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram3_run0 0 0 1 10 (118961533023874) true).map Grid.toRows)
private def box27686_28_gram3_right : Option (Grid 12) := box27686_28_gram3_rightRows.map Grid.ofRows
private theorem box27686_28_gram3_right_eq : splitChild? row27686Orientation.signs box27686_28_gram3_run0 0 0 1 10 (118961533023874) true = box27686_28_gram3_right := by decide +kernel

private theorem box27686_28_gram4_run : box27686_28_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram3_left

private def box27686_28_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram3_left 0 0 1 7 (-164053118406457) false).map Grid.toRows)
private def box27686_28_gram4_left : Option (Grid 12) := box27686_28_gram4_leftRows.map Grid.ofRows
private theorem box27686_28_gram4_left_eq : splitChild? row27686Orientation.signs box27686_28_gram3_left 0 0 1 7 (-164053118406457) false = box27686_28_gram4_left := by decide +kernel

private def box27686_28_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram3_left 0 0 1 7 (-164053118406457) true).map Grid.toRows)
private def box27686_28_gram4_right : Option (Grid 12) := box27686_28_gram4_rightRows.map Grid.ofRows
private theorem box27686_28_gram4_right_eq : splitChild? row27686Orientation.signs box27686_28_gram3_left 0 0 1 7 (-164053118406457) true = box27686_28_gram4_right := by decide +kernel

private def box27686_28_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram4_left.bind (run row27686Orientation.signs 11 0x74317130731043755471703175212170713073107031))).map Grid.toRows)
private def box27686_28_gram5_run0 : Option (Grid 12) := box27686_28_gram5_run0Rows.map Grid.ofRows
private theorem box27686_28_gram5_run0_eq : (box27686_28_gram4_left.bind (run row27686Orientation.signs 11 0x74317130731043755471703175212170713073107031)) = box27686_28_gram5_run0 := by decide +kernel

private theorem box27686_28_gram5_run : box27686_28_gram4_left.bind (run row27686Orientation.signs 11 0x74317130731043755471703175212170713073107031) = box27686_28_gram5_run0 :=
  box27686_28_gram5_run0_eq

def box27686_28_gram5 : Tree 12 := .close 11 0x74317130731043755471703175212170713073107031
private theorem box27686_28_gram5_checked : box27686_28_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram5_run (by decide +kernel)

private theorem box27686_28_gram6_run : box27686_28_gram4_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram4_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram4_right

private def box27686_28_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram4_right 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram6_left : Option (Grid 12) := box27686_28_gram6_leftRows.map Grid.ofRows
private theorem box27686_28_gram6_left_eq : splitChild? row27686Orientation.signs box27686_28_gram4_right 0 0 1 10 (73869947641292) false = box27686_28_gram6_left := by decide +kernel

private def box27686_28_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram4_right 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram6_right : Option (Grid 12) := box27686_28_gram6_rightRows.map Grid.ofRows
private theorem box27686_28_gram6_right_eq : splitChild? row27686Orientation.signs box27686_28_gram4_right 0 0 1 10 (73869947641292) true = box27686_28_gram6_right := by decide +kernel

private def box27686_28_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram6_left.bind (run row27686Orientation.signs 7 0x7341439191749731734143a7a471))).map Grid.toRows)
private def box27686_28_gram7_run0 : Option (Grid 12) := box27686_28_gram7_run0Rows.map Grid.ofRows
private theorem box27686_28_gram7_run0_eq : (box27686_28_gram6_left.bind (run row27686Orientation.signs 7 0x7341439191749731734143a7a471)) = box27686_28_gram7_run0 := by decide +kernel

private theorem box27686_28_gram7_run : box27686_28_gram6_left.bind (run row27686Orientation.signs 7 0x7341439191749731734143a7a471) = box27686_28_gram7_run0 :=
  box27686_28_gram7_run0_eq

def box27686_28_gram7 : Tree 12 := .close 7 0x7341439191749731734143a7a471
private theorem box27686_28_gram7_checked : box27686_28_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram6_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram7_run (by decide +kernel)

private def box27686_28_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram6_right.bind (run row27686Orientation.signs 7 0x7341439191749731734143a7a471))).map Grid.toRows)
private def box27686_28_gram8_run0 : Option (Grid 12) := box27686_28_gram8_run0Rows.map Grid.ofRows
private theorem box27686_28_gram8_run0_eq : (box27686_28_gram6_right.bind (run row27686Orientation.signs 7 0x7341439191749731734143a7a471)) = box27686_28_gram8_run0 := by decide +kernel

private theorem box27686_28_gram8_run : box27686_28_gram6_right.bind (run row27686Orientation.signs 7 0x7341439191749731734143a7a471) = box27686_28_gram8_run0 :=
  box27686_28_gram8_run0_eq

def box27686_28_gram8 : Tree 12 := .close 7 0x7341439191749731734143a7a471
private theorem box27686_28_gram8_checked : box27686_28_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram6_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram8_run (by decide +kernel)

def box27686_28_gram6 : Tree 12 := .split 0 0x0 1 10 (73869947641292) box27686_28_gram7 box27686_28_gram8
private theorem box27686_28_gram6_checked : box27686_28_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram4_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram6_run box27686_28_gram6_left_eq box27686_28_gram6_right_eq box27686_28_gram7_checked box27686_28_gram8_checked

def box27686_28_gram4 : Tree 12 := .split 0 0x0 1 7 (-164053118406457) box27686_28_gram5 box27686_28_gram6
private theorem box27686_28_gram4_checked : box27686_28_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram4_run box27686_28_gram4_left_eq box27686_28_gram4_right_eq box27686_28_gram5_checked box27686_28_gram6_checked

private theorem box27686_28_gram9_run : box27686_28_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram3_right

private def box27686_28_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram3_right 0 0 1 10 (164053118406456) false).map Grid.toRows)
private def box27686_28_gram9_left : Option (Grid 12) := box27686_28_gram9_leftRows.map Grid.ofRows
private theorem box27686_28_gram9_left_eq : splitChild? row27686Orientation.signs box27686_28_gram3_right 0 0 1 10 (164053118406456) false = box27686_28_gram9_left := by decide +kernel

private def box27686_28_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram3_right 0 0 1 10 (164053118406456) true).map Grid.toRows)
private def box27686_28_gram9_right : Option (Grid 12) := box27686_28_gram9_rightRows.map Grid.ofRows
private theorem box27686_28_gram9_right_eq : splitChild? row27686Orientation.signs box27686_28_gram3_right 0 0 1 10 (164053118406456) true = box27686_28_gram9_right := by decide +kernel

private theorem box27686_28_gram10_run : box27686_28_gram9_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram9_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram9_left

private def box27686_28_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram9_left 0 0 1 7 (-164053118406457) false).map Grid.toRows)
private def box27686_28_gram10_left : Option (Grid 12) := box27686_28_gram10_leftRows.map Grid.ofRows
private theorem box27686_28_gram10_left_eq : splitChild? row27686Orientation.signs box27686_28_gram9_left 0 0 1 7 (-164053118406457) false = box27686_28_gram10_left := by decide +kernel

private def box27686_28_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram9_left 0 0 1 7 (-164053118406457) true).map Grid.toRows)
private def box27686_28_gram10_right : Option (Grid 12) := box27686_28_gram10_rightRows.map Grid.ofRows
private theorem box27686_28_gram10_right_eq : splitChild? row27686Orientation.signs box27686_28_gram9_left 0 0 1 7 (-164053118406457) true = box27686_28_gram10_right := by decide +kernel

private def box27686_28_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram10_left.bind (run row27686Orientation.signs 10 0x41734371435173417130731043a754a1a4717031))).map Grid.toRows)
private def box27686_28_gram11_run0 : Option (Grid 12) := box27686_28_gram11_run0Rows.map Grid.ofRows
private theorem box27686_28_gram11_run0_eq : (box27686_28_gram10_left.bind (run row27686Orientation.signs 10 0x41734371435173417130731043a754a1a4717031)) = box27686_28_gram11_run0 := by decide +kernel

private theorem box27686_28_gram11_run : box27686_28_gram10_left.bind (run row27686Orientation.signs 10 0x41734371435173417130731043a754a1a4717031) = box27686_28_gram11_run0 :=
  box27686_28_gram11_run0_eq

def box27686_28_gram11 : Tree 12 := .close 10 0x41734371435173417130731043a754a1a4717031
private theorem box27686_28_gram11_checked : box27686_28_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram10_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram11_run (by decide +kernel)

private def box27686_28_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram10_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341))).map Grid.toRows)
private def box27686_28_gram12_run0 : Option (Grid 12) := box27686_28_gram12_run0Rows.map Grid.ofRows
private theorem box27686_28_gram12_run0_eq : (box27686_28_gram10_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341)) = box27686_28_gram12_run0 := by decide +kernel

private theorem box27686_28_gram12_run : box27686_28_gram10_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341) = box27686_28_gram12_run0 :=
  box27686_28_gram12_run0_eq

def box27686_28_gram12 : Tree 12 := .close 6 0x7341437575a154a1a4717341
private theorem box27686_28_gram12_checked : box27686_28_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram10_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram12_run (by decide +kernel)

def box27686_28_gram10 : Tree 12 := .split 0 0x0 1 7 (-164053118406457) box27686_28_gram11 box27686_28_gram12
private theorem box27686_28_gram10_checked : box27686_28_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram9_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram10_run box27686_28_gram10_left_eq box27686_28_gram10_right_eq box27686_28_gram11_checked box27686_28_gram12_checked

private def box27686_28_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram9_right.bind (run row27686Orientation.signs 1 0x30a1))).map Grid.toRows)
private def box27686_28_gram13_run0 : Option (Grid 12) := box27686_28_gram13_run0Rows.map Grid.ofRows
private theorem box27686_28_gram13_run0_eq : (box27686_28_gram9_right.bind (run row27686Orientation.signs 1 0x30a1)) = box27686_28_gram13_run0 := by decide +kernel

private theorem box27686_28_gram13_run : box27686_28_gram9_right.bind (run row27686Orientation.signs 1 0x30a1) = box27686_28_gram13_run0 :=
  box27686_28_gram13_run0_eq

def box27686_28_gram13 : Tree 12 := .close 1 0x30a1
private theorem box27686_28_gram13_checked : box27686_28_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram9_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram13_run (by decide +kernel)

def box27686_28_gram9 : Tree 12 := .split 0 0x0 1 10 (164053118406456) box27686_28_gram10 box27686_28_gram13
private theorem box27686_28_gram9_checked : box27686_28_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram9_run box27686_28_gram9_left_eq box27686_28_gram9_right_eq box27686_28_gram10_checked box27686_28_gram13_checked

def box27686_28_gram3 : Tree 12 := .split 3 0x9174a0737341 1 10 (118961533023874) box27686_28_gram4 box27686_28_gram9
private theorem box27686_28_gram3_checked : box27686_28_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram3_run box27686_28_gram3_left_eq box27686_28_gram3_right_eq box27686_28_gram4_checked box27686_28_gram9_checked

private theorem box27686_28_gram14_run : box27686_28_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2_right

private def box27686_28_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2_right 0 0 1 10 (118961533023874) false).map Grid.toRows)
private def box27686_28_gram14_left : Option (Grid 12) := box27686_28_gram14_leftRows.map Grid.ofRows
private theorem box27686_28_gram14_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2_right 0 0 1 10 (118961533023874) false = box27686_28_gram14_left := by decide +kernel

private def box27686_28_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2_right 0 0 1 10 (118961533023874) true).map Grid.toRows)
private def box27686_28_gram14_right : Option (Grid 12) := box27686_28_gram14_rightRows.map Grid.ofRows
private theorem box27686_28_gram14_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2_right 0 0 1 10 (118961533023874) true = box27686_28_gram14_right := by decide +kernel

private theorem box27686_28_gram15_run : box27686_28_gram14_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram14_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram14_left

private def box27686_28_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram14_left 0 0 3 7 (-120186121858959) false).map Grid.toRows)
private def box27686_28_gram15_left : Option (Grid 12) := box27686_28_gram15_leftRows.map Grid.ofRows
private theorem box27686_28_gram15_left_eq : splitChild? row27686Orientation.signs box27686_28_gram14_left 0 0 3 7 (-120186121858959) false = box27686_28_gram15_left := by decide +kernel

private def box27686_28_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram14_left 0 0 3 7 (-120186121858959) true).map Grid.toRows)
private def box27686_28_gram15_right : Option (Grid 12) := box27686_28_gram15_rightRows.map Grid.ofRows
private theorem box27686_28_gram15_right_eq : splitChild? row27686Orientation.signs box27686_28_gram14_left 0 0 3 7 (-120186121858959) true = box27686_28_gram15_right := by decide +kernel

private def box27686_28_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram15_left.bind (run row27686Orientation.signs 2 0x73417183))).map Grid.toRows)
private def box27686_28_gram16_run0 : Option (Grid 12) := box27686_28_gram16_run0Rows.map Grid.ofRows
private theorem box27686_28_gram16_run0_eq : (box27686_28_gram15_left.bind (run row27686Orientation.signs 2 0x73417183)) = box27686_28_gram16_run0 := by decide +kernel

private theorem box27686_28_gram16_run : box27686_28_gram15_left.bind (run row27686Orientation.signs 2 0x73417183) = box27686_28_gram16_run0 :=
  box27686_28_gram16_run0_eq

def box27686_28_gram16 : Tree 12 := .close 2 0x73417183
private theorem box27686_28_gram16_checked : box27686_28_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram15_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram16_run (by decide +kernel)

private theorem box27686_28_gram17_run : box27686_28_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram15_right

private def box27686_28_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram15_right 0 0 1 7 (-73869947641293) false).map Grid.toRows)
private def box27686_28_gram17_left : Option (Grid 12) := box27686_28_gram17_leftRows.map Grid.ofRows
private theorem box27686_28_gram17_left_eq : splitChild? row27686Orientation.signs box27686_28_gram15_right 0 0 1 7 (-73869947641293) false = box27686_28_gram17_left := by decide +kernel

private def box27686_28_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram15_right 0 0 1 7 (-73869947641293) true).map Grid.toRows)
private def box27686_28_gram17_right : Option (Grid 12) := box27686_28_gram17_rightRows.map Grid.ofRows
private theorem box27686_28_gram17_right_eq : splitChild? row27686Orientation.signs box27686_28_gram15_right 0 0 1 7 (-73869947641293) true = box27686_28_gram17_right := by decide +kernel

private theorem box27686_28_gram18_run : box27686_28_gram17_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram17_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram17_left

private def box27686_28_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram17_left 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram18_left : Option (Grid 12) := box27686_28_gram18_leftRows.map Grid.ofRows
private theorem box27686_28_gram18_left_eq : splitChild? row27686Orientation.signs box27686_28_gram17_left 0 0 1 10 (73869947641292) false = box27686_28_gram18_left := by decide +kernel

private def box27686_28_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram17_left 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram18_right : Option (Grid 12) := box27686_28_gram18_rightRows.map Grid.ofRows
private theorem box27686_28_gram18_right_eq : splitChild? row27686Orientation.signs box27686_28_gram17_left 0 0 1 10 (73869947641292) true = box27686_28_gram18_right := by decide +kernel

private def box27686_28_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram18_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_28_gram19_run0 : Option (Grid 12) := box27686_28_gram19_run0Rows.map Grid.ofRows
private theorem box27686_28_gram19_run0_eq : (box27686_28_gram18_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_28_gram19_run0 := by decide +kernel

private theorem box27686_28_gram19_run : box27686_28_gram18_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_28_gram19_run0 :=
  box27686_28_gram19_run0_eq

private def box27686_28_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram19_run0 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram19_left : Option (Grid 12) := box27686_28_gram19_leftRows.map Grid.ofRows
private theorem box27686_28_gram19_left_eq : splitChild? row27686Orientation.signs box27686_28_gram19_run0 0 0 1 7 (-96415740332584) false = box27686_28_gram19_left := by decide +kernel

private def box27686_28_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram19_run0 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram19_right : Option (Grid 12) := box27686_28_gram19_rightRows.map Grid.ofRows
private theorem box27686_28_gram19_right_eq : splitChild? row27686Orientation.signs box27686_28_gram19_run0 0 0 1 7 (-96415740332584) true = box27686_28_gram19_right := by decide +kernel

private def box27686_28_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram19_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_28_gram20_run0 : Option (Grid 12) := box27686_28_gram20_run0Rows.map Grid.ofRows
private theorem box27686_28_gram20_run0_eq : (box27686_28_gram19_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_28_gram20_run0 := by decide +kernel

private theorem box27686_28_gram20_run : box27686_28_gram19_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_28_gram20_run0 :=
  box27686_28_gram20_run0_eq

def box27686_28_gram20 : Tree 12 := .close 1 0x7341
private theorem box27686_28_gram20_checked : box27686_28_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram20_run (by decide +kernel)

private def box27686_28_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram19_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_28_gram21_run0 : Option (Grid 12) := box27686_28_gram21_run0Rows.map Grid.ofRows
private theorem box27686_28_gram21_run0_eq : (box27686_28_gram19_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_28_gram21_run0 := by decide +kernel

private theorem box27686_28_gram21_run : box27686_28_gram19_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_28_gram21_run0 :=
  box27686_28_gram21_run0_eq

def box27686_28_gram21 : Tree 12 := .close 1 0x7341
private theorem box27686_28_gram21_checked : box27686_28_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram19_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram21_run (by decide +kernel)

def box27686_28_gram19 : Tree 12 := .split 2 0x43a7a471 1 7 (-96415740332584) box27686_28_gram20 box27686_28_gram21
private theorem box27686_28_gram19_checked : box27686_28_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram18_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram19_run box27686_28_gram19_left_eq box27686_28_gram19_right_eq box27686_28_gram20_checked box27686_28_gram21_checked

private def box27686_28_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram18_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_28_gram22_run0 : Option (Grid 12) := box27686_28_gram22_run0Rows.map Grid.ofRows
private theorem box27686_28_gram22_run0_eq : (box27686_28_gram18_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram22_run0 := by decide +kernel

private theorem box27686_28_gram22_run : box27686_28_gram18_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram22_run0 :=
  box27686_28_gram22_run0_eq

private def box27686_28_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram22_run0 0 0 1 7 (-96415740332584) false).map Grid.toRows)
private def box27686_28_gram22_left : Option (Grid 12) := box27686_28_gram22_leftRows.map Grid.ofRows
private theorem box27686_28_gram22_left_eq : splitChild? row27686Orientation.signs box27686_28_gram22_run0 0 0 1 7 (-96415740332584) false = box27686_28_gram22_left := by decide +kernel

private def box27686_28_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram22_run0 0 0 1 7 (-96415740332584) true).map Grid.toRows)
private def box27686_28_gram22_right : Option (Grid 12) := box27686_28_gram22_rightRows.map Grid.ofRows
private theorem box27686_28_gram22_right_eq : splitChild? row27686Orientation.signs box27686_28_gram22_run0 0 0 1 7 (-96415740332584) true = box27686_28_gram22_right := by decide +kernel

private def box27686_28_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram22_left.bind (run row27686Orientation.signs 6 0x754375a15471537143717341))).map Grid.toRows)
private def box27686_28_gram23_run0 : Option (Grid 12) := box27686_28_gram23_run0Rows.map Grid.ofRows
private theorem box27686_28_gram23_run0_eq : (box27686_28_gram22_left.bind (run row27686Orientation.signs 6 0x754375a15471537143717341)) = box27686_28_gram23_run0 := by decide +kernel

private theorem box27686_28_gram23_run : box27686_28_gram22_left.bind (run row27686Orientation.signs 6 0x754375a15471537143717341) = box27686_28_gram23_run0 :=
  box27686_28_gram23_run0_eq

def box27686_28_gram23 : Tree 12 := .close 6 0x754375a15471537143717341
private theorem box27686_28_gram23_checked : box27686_28_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram22_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram23_run (by decide +kernel)

private def box27686_28_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram22_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341))).map Grid.toRows)
private def box27686_28_gram24_run0 : Option (Grid 12) := box27686_28_gram24_run0Rows.map Grid.ofRows
private theorem box27686_28_gram24_run0_eq : (box27686_28_gram22_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341)) = box27686_28_gram24_run0 := by decide +kernel

private theorem box27686_28_gram24_run : box27686_28_gram22_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341) = box27686_28_gram24_run0 :=
  box27686_28_gram24_run0_eq

def box27686_28_gram24 : Tree 12 := .close 5 0x754375a1547143717341
private theorem box27686_28_gram24_checked : box27686_28_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram22_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram24_run (by decide +kernel)

def box27686_28_gram22 : Tree 12 := .split 1 0x75a1 1 7 (-96415740332584) box27686_28_gram23 box27686_28_gram24
private theorem box27686_28_gram22_checked : box27686_28_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram18_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram22_run box27686_28_gram22_left_eq box27686_28_gram22_right_eq box27686_28_gram23_checked box27686_28_gram24_checked

def box27686_28_gram18 : Tree 12 := .split 0 0x0 1 10 (73869947641292) box27686_28_gram19 box27686_28_gram22
private theorem box27686_28_gram18_checked : box27686_28_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram17_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram18_run box27686_28_gram18_left_eq box27686_28_gram18_right_eq box27686_28_gram19_checked box27686_28_gram22_checked

private theorem box27686_28_gram25_run : box27686_28_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram17_right

private def box27686_28_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram17_right 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram25_left : Option (Grid 12) := box27686_28_gram25_leftRows.map Grid.ofRows
private theorem box27686_28_gram25_left_eq : splitChild? row27686Orientation.signs box27686_28_gram17_right 0 0 1 10 (73869947641292) false = box27686_28_gram25_left := by decide +kernel

private def box27686_28_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram17_right 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram25_right : Option (Grid 12) := box27686_28_gram25_rightRows.map Grid.ofRows
private theorem box27686_28_gram25_right_eq : splitChild? row27686Orientation.signs box27686_28_gram17_right 0 0 1 10 (73869947641292) true = box27686_28_gram25_right := by decide +kernel

private def box27686_28_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram25_left.bind (run row27686Orientation.signs 9 0x21a7a2533210213032102130321021a7a371))).map Grid.toRows)
private def box27686_28_gram26_run0 : Option (Grid 12) := box27686_28_gram26_run0Rows.map Grid.ofRows
private theorem box27686_28_gram26_run0_eq : (box27686_28_gram25_left.bind (run row27686Orientation.signs 9 0x21a7a2533210213032102130321021a7a371)) = box27686_28_gram26_run0 := by decide +kernel

private theorem box27686_28_gram26_run : box27686_28_gram25_left.bind (run row27686Orientation.signs 9 0x21a7a2533210213032102130321021a7a371) = box27686_28_gram26_run0 :=
  box27686_28_gram26_run0_eq

private def box27686_28_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram26_run0 0 0 3 7 (-96662491455531) false).map Grid.toRows)
private def box27686_28_gram26_left : Option (Grid 12) := box27686_28_gram26_leftRows.map Grid.ofRows
private theorem box27686_28_gram26_left_eq : splitChild? row27686Orientation.signs box27686_28_gram26_run0 0 0 3 7 (-96662491455531) false = box27686_28_gram26_left := by decide +kernel

private def box27686_28_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram26_run0 0 0 3 7 (-96662491455531) true).map Grid.toRows)
private def box27686_28_gram26_right : Option (Grid 12) := box27686_28_gram26_rightRows.map Grid.ofRows
private theorem box27686_28_gram26_right_eq : splitChild? row27686Orientation.signs box27686_28_gram26_run0 0 0 3 7 (-96662491455531) true = box27686_28_gram26_right := by decide +kernel

private def box27686_28_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram26_left.bind (run row27686Orientation.signs 5 0x73417132437121303210))).map Grid.toRows)
private def box27686_28_gram27_run0 : Option (Grid 12) := box27686_28_gram27_run0Rows.map Grid.ofRows
private theorem box27686_28_gram27_run0_eq : (box27686_28_gram26_left.bind (run row27686Orientation.signs 5 0x73417132437121303210)) = box27686_28_gram27_run0 := by decide +kernel

private theorem box27686_28_gram27_run : box27686_28_gram26_left.bind (run row27686Orientation.signs 5 0x73417132437121303210) = box27686_28_gram27_run0 :=
  box27686_28_gram27_run0_eq

def box27686_28_gram27 : Tree 12 := .close 5 0x73417132437121303210
private theorem box27686_28_gram27_checked : box27686_28_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram26_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram27_run (by decide +kernel)

private def box27686_28_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram26_right.bind (run row27686Orientation.signs 9 0x732121702130321021737132703270313210))).map Grid.toRows)
private def box27686_28_gram28_run0 : Option (Grid 12) := box27686_28_gram28_run0Rows.map Grid.ofRows
private theorem box27686_28_gram28_run0_eq : (box27686_28_gram26_right.bind (run row27686Orientation.signs 9 0x732121702130321021737132703270313210)) = box27686_28_gram28_run0 := by decide +kernel

private theorem box27686_28_gram28_run : box27686_28_gram26_right.bind (run row27686Orientation.signs 9 0x732121702130321021737132703270313210) = box27686_28_gram28_run0 :=
  box27686_28_gram28_run0_eq

def box27686_28_gram28 : Tree 12 := .close 9 0x732121702130321021737132703270313210
private theorem box27686_28_gram28_checked : box27686_28_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram26_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram28_run (by decide +kernel)

def box27686_28_gram26 : Tree 12 := .split 9 0x21a7a2533210213032102130321021a7a371 3 7 (-96662491455531) box27686_28_gram27 box27686_28_gram28
private theorem box27686_28_gram26_checked : box27686_28_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram26_run box27686_28_gram26_left_eq box27686_28_gram26_right_eq box27686_28_gram27_checked box27686_28_gram28_checked

private def box27686_28_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram25_right.bind (run row27686Orientation.signs 9 0x21303270703232707031734171a3a3714371))).map Grid.toRows)
private def box27686_28_gram29_run0 : Option (Grid 12) := box27686_28_gram29_run0Rows.map Grid.ofRows
private theorem box27686_28_gram29_run0_eq : (box27686_28_gram25_right.bind (run row27686Orientation.signs 9 0x21303270703232707031734171a3a3714371)) = box27686_28_gram29_run0 := by decide +kernel

private theorem box27686_28_gram29_run : box27686_28_gram25_right.bind (run row27686Orientation.signs 9 0x21303270703232707031734171a3a3714371) = box27686_28_gram29_run0 :=
  box27686_28_gram29_run0_eq

private def box27686_28_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram29_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram29_left : Option (Grid 12) := box27686_28_gram29_leftRows.map Grid.ofRows
private theorem box27686_28_gram29_left_eq : splitChild? row27686Orientation.signs box27686_28_gram29_run0 0 0 1 10 (96415740332583) false = box27686_28_gram29_left := by decide +kernel

private def box27686_28_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram29_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram29_right : Option (Grid 12) := box27686_28_gram29_rightRows.map Grid.ofRows
private theorem box27686_28_gram29_right_eq : splitChild? row27686Orientation.signs box27686_28_gram29_run0 0 0 1 10 (96415740332583) true = box27686_28_gram29_right := by decide +kernel

private def box27686_28_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram29_left.bind (run row27686Orientation.signs 27 0x70323271734170317321213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7))).map Grid.toRows)
private def box27686_28_gram30_run0 : Option (Grid 12) := box27686_28_gram30_run0Rows.map Grid.ofRows
private theorem box27686_28_gram30_run0_eq : (box27686_28_gram29_left.bind (run row27686Orientation.signs 27 0x70323271734170317321213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7)) = box27686_28_gram30_run0 := by decide +kernel

private theorem box27686_28_gram30_run : box27686_28_gram29_left.bind (run row27686Orientation.signs 27 0x70323271734170317321213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7) = box27686_28_gram30_run0 :=
  box27686_28_gram30_run0_eq

def box27686_28_gram30 : Tree 12 := .close 27 0x70323271734170317321213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7
private theorem box27686_28_gram30_checked : box27686_28_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram30_run (by decide +kernel)

private def box27686_28_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram29_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_28_gram31_run0 : Option (Grid 12) := box27686_28_gram31_run0Rows.map Grid.ofRows
private theorem box27686_28_gram31_run0_eq : (box27686_28_gram29_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_28_gram31_run0 := by decide +kernel

private theorem box27686_28_gram31_run : box27686_28_gram29_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_28_gram31_run0 :=
  box27686_28_gram31_run0_eq

def box27686_28_gram31 : Tree 12 := .close 2 0x734171a3
private theorem box27686_28_gram31_checked : box27686_28_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram31_run (by decide +kernel)

def box27686_28_gram29 : Tree 12 := .split 9 0x21303270703232707031734171a3a3714371 1 10 (96415740332583) box27686_28_gram30 box27686_28_gram31
private theorem box27686_28_gram29_checked : box27686_28_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram29_run box27686_28_gram29_left_eq box27686_28_gram29_right_eq box27686_28_gram30_checked box27686_28_gram31_checked

def box27686_28_gram25 : Tree 12 := .split 0 0x0 1 10 (73869947641292) box27686_28_gram26 box27686_28_gram29
private theorem box27686_28_gram25_checked : box27686_28_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram25_run box27686_28_gram25_left_eq box27686_28_gram25_right_eq box27686_28_gram26_checked box27686_28_gram29_checked

def box27686_28_gram17 : Tree 12 := .split 0 0x0 1 7 (-73869947641293) box27686_28_gram18 box27686_28_gram25
private theorem box27686_28_gram17_checked : box27686_28_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram17_run box27686_28_gram17_left_eq box27686_28_gram17_right_eq box27686_28_gram18_checked box27686_28_gram25_checked

def box27686_28_gram15 : Tree 12 := .split 0 0x0 3 7 (-120186121858959) box27686_28_gram16 box27686_28_gram17
private theorem box27686_28_gram15_checked : box27686_28_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram14_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram15_run box27686_28_gram15_left_eq box27686_28_gram15_right_eq box27686_28_gram16_checked box27686_28_gram17_checked

private def box27686_28_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram14_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3))).map Grid.toRows)
private def box27686_28_gram32_run0 : Option (Grid 12) := box27686_28_gram32_run0Rows.map Grid.ofRows
private theorem box27686_28_gram32_run0_eq : (box27686_28_gram14_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3)) = box27686_28_gram32_run0 := by decide +kernel

private theorem box27686_28_gram32_run : box27686_28_gram14_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3) = box27686_28_gram32_run0 :=
  box27686_28_gram32_run0_eq

def box27686_28_gram32 : Tree 12 := .close 6 0x9173974391434371734171a3
private theorem box27686_28_gram32_checked : box27686_28_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram14_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram32_run (by decide +kernel)

def box27686_28_gram14 : Tree 12 := .split 0 0x0 1 10 (118961533023874) box27686_28_gram15 box27686_28_gram32
private theorem box27686_28_gram14_checked : box27686_28_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram14_run box27686_28_gram14_left_eq box27686_28_gram14_right_eq box27686_28_gram15_checked box27686_28_gram32_checked

def box27686_28_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-118961533023875) box27686_28_gram3 box27686_28_gram14
theorem box27686_28_gram2_checked : box27686_28_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2_run box27686_28_gram2_left_eq box27686_28_gram2_right_eq box27686_28_gram3_checked box27686_28_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
