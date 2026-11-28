module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_22_gram2_run0 : Option (Grid 12) := box27686_22_gram2_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2_run0_eq : (box27686_22_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_22_gram2_run0 := by decide +kernel

private theorem box27686_22_gram2_run : box27686_22_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_22_gram2_run0 :=
  box27686_22_gram2_run0_eq

private def box27686_22_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2_run0 0 0 1 7 (-116766183236669) false).map Grid.toRows)
private def box27686_22_gram2_left : Option (Grid 12) := box27686_22_gram2_leftRows.map Grid.ofRows
private theorem box27686_22_gram2_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2_run0 0 0 1 7 (-116766183236669) false = box27686_22_gram2_left := by decide +kernel

private def box27686_22_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2_run0 0 0 1 7 (-116766183236669) true).map Grid.toRows)
private def box27686_22_gram2_right : Option (Grid 12) := box27686_22_gram2_rightRows.map Grid.ofRows
private theorem box27686_22_gram2_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2_run0 0 0 1 7 (-116766183236669) true = box27686_22_gram2_right := by decide +kernel

private def box27686_22_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_22_gram3_run0 : Option (Grid 12) := box27686_22_gram3_run0Rows.map Grid.ofRows
private theorem box27686_22_gram3_run0_eq : (box27686_22_gram2_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_22_gram3_run0 := by decide +kernel

private theorem box27686_22_gram3_run : box27686_22_gram2_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_22_gram3_run0 :=
  box27686_22_gram3_run0_eq

private def box27686_22_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram3_run0 0 0 1 10 (116766183236669) false).map Grid.toRows)
private def box27686_22_gram3_left : Option (Grid 12) := box27686_22_gram3_leftRows.map Grid.ofRows
private theorem box27686_22_gram3_left_eq : splitChild? row27686Orientation.signs box27686_22_gram3_run0 0 0 1 10 (116766183236669) false = box27686_22_gram3_left := by decide +kernel

private def box27686_22_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram3_run0 0 0 1 10 (116766183236669) true).map Grid.toRows)
private def box27686_22_gram3_right : Option (Grid 12) := box27686_22_gram3_rightRows.map Grid.ofRows
private theorem box27686_22_gram3_right_eq : splitChild? row27686Orientation.signs box27686_22_gram3_run0 0 0 1 10 (116766183236669) true = box27686_22_gram3_right := by decide +kernel

private theorem box27686_22_gram4_run : box27686_22_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram3_left

private def box27686_22_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram3_left 0 0 1 7 (-162401289652455) false).map Grid.toRows)
private def box27686_22_gram4_left : Option (Grid 12) := box27686_22_gram4_leftRows.map Grid.ofRows
private theorem box27686_22_gram4_left_eq : splitChild? row27686Orientation.signs box27686_22_gram3_left 0 0 1 7 (-162401289652455) false = box27686_22_gram4_left := by decide +kernel

private def box27686_22_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram3_left 0 0 1 7 (-162401289652455) true).map Grid.toRows)
private def box27686_22_gram4_right : Option (Grid 12) := box27686_22_gram4_rightRows.map Grid.ofRows
private theorem box27686_22_gram4_right_eq : splitChild? row27686Orientation.signs box27686_22_gram3_left 0 0 1 7 (-162401289652455) true = box27686_22_gram4_right := by decide +kernel

private def box27686_22_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031))).map Grid.toRows)
private def box27686_22_gram5_run0 : Option (Grid 12) := box27686_22_gram5_run0Rows.map Grid.ofRows
private theorem box27686_22_gram5_run0_eq : (box27686_22_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031)) = box27686_22_gram5_run0 := by decide +kernel

private theorem box27686_22_gram5_run : box27686_22_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031) = box27686_22_gram5_run0 :=
  box27686_22_gram5_run0_eq

def box27686_22_gram5 : Tree 12 := .close 12 0x107371434371734171304397734170319740713073417031
private theorem box27686_22_gram5_checked : box27686_22_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram5_run (by decide +kernel)

private def box27686_22_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram4_right.bind (run row27686Orientation.signs 12 0x7394439197409174974197319173734143a7a47197417031))).map Grid.toRows)
private def box27686_22_gram6_run0 : Option (Grid 12) := box27686_22_gram6_run0Rows.map Grid.ofRows
private theorem box27686_22_gram6_run0_eq : (box27686_22_gram4_right.bind (run row27686Orientation.signs 12 0x7394439197409174974197319173734143a7a47197417031)) = box27686_22_gram6_run0 := by decide +kernel

private theorem box27686_22_gram6_run : box27686_22_gram4_right.bind (run row27686Orientation.signs 12 0x7394439197409174974197319173734143a7a47197417031) = box27686_22_gram6_run0 :=
  box27686_22_gram6_run0_eq

def box27686_22_gram6 : Tree 12 := .close 12 0x7394439197409174974197319173734143a7a47197417031
private theorem box27686_22_gram6_checked : box27686_22_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram6_run (by decide +kernel)

def box27686_22_gram4 : Tree 12 := .split 0 0x0 1 7 (-162401289652455) box27686_22_gram5 box27686_22_gram6
private theorem box27686_22_gram4_checked : box27686_22_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram4_run box27686_22_gram4_left_eq box27686_22_gram4_right_eq box27686_22_gram5_checked box27686_22_gram6_checked

private theorem box27686_22_gram7_run : box27686_22_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram3_right

private def box27686_22_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram3_right 0 0 1 7 (-162401289652455) false).map Grid.toRows)
private def box27686_22_gram7_left : Option (Grid 12) := box27686_22_gram7_leftRows.map Grid.ofRows
private theorem box27686_22_gram7_left_eq : splitChild? row27686Orientation.signs box27686_22_gram3_right 0 0 1 7 (-162401289652455) false = box27686_22_gram7_left := by decide +kernel

private def box27686_22_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram3_right 0 0 1 7 (-162401289652455) true).map Grid.toRows)
private def box27686_22_gram7_right : Option (Grid 12) := box27686_22_gram7_rightRows.map Grid.ofRows
private theorem box27686_22_gram7_right_eq : splitChild? row27686Orientation.signs box27686_22_gram3_right 0 0 1 7 (-162401289652455) true = box27686_22_gram7_right := by decide +kernel

private def box27686_22_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram7_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031))).map Grid.toRows)
private def box27686_22_gram8_run0 : Option (Grid 12) := box27686_22_gram8_run0Rows.map Grid.ofRows
private theorem box27686_22_gram8_run0_eq : (box27686_22_gram7_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031)) = box27686_22_gram8_run0 := by decide +kernel

private theorem box27686_22_gram8_run : box27686_22_gram7_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031) = box27686_22_gram8_run0 :=
  box27686_22_gram8_run0_eq

def box27686_22_gram8 : Tree 12 := .close 12 0x107371434371734171304397734170319740713073417031
private theorem box27686_22_gram8_checked : box27686_22_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram7_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram8_run (by decide +kernel)

private def box27686_22_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram7_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_22_gram9_run0 : Option (Grid 12) := box27686_22_gram9_run0Rows.map Grid.ofRows
private theorem box27686_22_gram9_run0_eq : (box27686_22_gram7_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_22_gram9_run0 := by decide +kernel

private theorem box27686_22_gram9_run : box27686_22_gram7_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_22_gram9_run0 :=
  box27686_22_gram9_run0_eq

private def box27686_22_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram9_run0 0 0 1 10 (161606558537151) false).map Grid.toRows)
private def box27686_22_gram9_left : Option (Grid 12) := box27686_22_gram9_leftRows.map Grid.ofRows
private theorem box27686_22_gram9_left_eq : splitChild? row27686Orientation.signs box27686_22_gram9_run0 0 0 1 10 (161606558537151) false = box27686_22_gram9_left := by decide +kernel

private def box27686_22_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram9_run0 0 0 1 10 (161606558537151) true).map Grid.toRows)
private def box27686_22_gram9_right : Option (Grid 12) := box27686_22_gram9_rightRows.map Grid.ofRows
private theorem box27686_22_gram9_right_eq : splitChild? row27686Orientation.signs box27686_22_gram9_run0 0 0 1 10 (161606558537151) true = box27686_22_gram9_right := by decide +kernel

private def box27686_22_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram9_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram10_run0 : Option (Grid 12) := box27686_22_gram10_run0Rows.map Grid.ofRows
private theorem box27686_22_gram10_run0_eq : (box27686_22_gram9_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_22_gram10_run0 := by decide +kernel

private theorem box27686_22_gram10_run : box27686_22_gram9_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_22_gram10_run0 :=
  box27686_22_gram10_run0_eq

def box27686_22_gram10 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_22_gram10_checked : box27686_22_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram9_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram10_run (by decide +kernel)

private def box27686_22_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram9_right.bind (run row27686Orientation.signs 6 0x7431437571a375a154a1a451))).map Grid.toRows)
private def box27686_22_gram11_run0 : Option (Grid 12) := box27686_22_gram11_run0Rows.map Grid.ofRows
private theorem box27686_22_gram11_run0_eq : (box27686_22_gram9_right.bind (run row27686Orientation.signs 6 0x7431437571a375a154a1a451)) = box27686_22_gram11_run0 := by decide +kernel

private theorem box27686_22_gram11_run : box27686_22_gram9_right.bind (run row27686Orientation.signs 6 0x7431437571a375a154a1a451) = box27686_22_gram11_run0 :=
  box27686_22_gram11_run0_eq

def box27686_22_gram11 : Tree 12 := .close 6 0x7431437571a375a154a1a451
private theorem box27686_22_gram11_checked : box27686_22_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram9_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram11_run (by decide +kernel)

def box27686_22_gram9 : Tree 12 := .split 1 0x7341 1 10 (161606558537151) box27686_22_gram10 box27686_22_gram11
private theorem box27686_22_gram9_checked : box27686_22_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram7_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram9_run box27686_22_gram9_left_eq box27686_22_gram9_right_eq box27686_22_gram10_checked box27686_22_gram11_checked

def box27686_22_gram7 : Tree 12 := .split 0 0x0 1 7 (-162401289652455) box27686_22_gram8 box27686_22_gram9
private theorem box27686_22_gram7_checked : box27686_22_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram7_run box27686_22_gram7_left_eq box27686_22_gram7_right_eq box27686_22_gram8_checked box27686_22_gram9_checked

def box27686_22_gram3 : Tree 12 := .split 1 0x9174 1 10 (116766183236669) box27686_22_gram4 box27686_22_gram7
private theorem box27686_22_gram3_checked : box27686_22_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram3_run box27686_22_gram3_left_eq box27686_22_gram3_right_eq box27686_22_gram4_checked box27686_22_gram7_checked

private theorem box27686_22_gram12_run : box27686_22_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram2_right

private def box27686_22_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2_right 0 0 1 10 (116766183236669) false).map Grid.toRows)
private def box27686_22_gram12_left : Option (Grid 12) := box27686_22_gram12_leftRows.map Grid.ofRows
private theorem box27686_22_gram12_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2_right 0 0 1 10 (116766183236669) false = box27686_22_gram12_left := by decide +kernel

private def box27686_22_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2_right 0 0 1 10 (116766183236669) true).map Grid.toRows)
private def box27686_22_gram12_right : Option (Grid 12) := box27686_22_gram12_rightRows.map Grid.ofRows
private theorem box27686_22_gram12_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2_right 0 0 1 10 (116766183236669) true = box27686_22_gram12_right := by decide +kernel

private theorem box27686_22_gram13_run : box27686_22_gram12_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram12_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram12_left

private def box27686_22_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram12_left 0 0 1 7 (-71131076820884) false).map Grid.toRows)
private def box27686_22_gram13_left : Option (Grid 12) := box27686_22_gram13_leftRows.map Grid.ofRows
private theorem box27686_22_gram13_left_eq : splitChild? row27686Orientation.signs box27686_22_gram12_left 0 0 1 7 (-71131076820884) false = box27686_22_gram13_left := by decide +kernel

private def box27686_22_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram12_left 0 0 1 7 (-71131076820884) true).map Grid.toRows)
private def box27686_22_gram13_right : Option (Grid 12) := box27686_22_gram13_rightRows.map Grid.ofRows
private theorem box27686_22_gram13_right_eq : splitChild? row27686Orientation.signs box27686_22_gram12_left 0 0 1 7 (-71131076820884) true = box27686_22_gram13_right := by decide +kernel

private theorem box27686_22_gram14_run : box27686_22_gram13_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram13_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram13_left

private def box27686_22_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram13_left 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram14_left : Option (Grid 12) := box27686_22_gram14_leftRows.map Grid.ofRows
private theorem box27686_22_gram14_left_eq : splitChild? row27686Orientation.signs box27686_22_gram13_left 0 0 1 10 (71131076820883) false = box27686_22_gram14_left := by decide +kernel

private def box27686_22_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram13_left 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram14_right : Option (Grid 12) := box27686_22_gram14_rightRows.map Grid.ofRows
private theorem box27686_22_gram14_right_eq : splitChild? row27686Orientation.signs box27686_22_gram13_left 0 0 1 10 (71131076820883) true = box27686_22_gram14_right := by decide +kernel

private def box27686_22_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram14_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471))).map Grid.toRows)
private def box27686_22_gram15_run0 : Option (Grid 12) := box27686_22_gram15_run0Rows.map Grid.ofRows
private theorem box27686_22_gram15_run0_eq : (box27686_22_gram14_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471)) = box27686_22_gram15_run0 := by decide +kernel

private theorem box27686_22_gram15_run : box27686_22_gram14_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471) = box27686_22_gram15_run0 :=
  box27686_22_gram15_run0_eq

def box27686_22_gram15 : Tree 12 := .close 6 0x734143919173734143a7a471
private theorem box27686_22_gram15_checked : box27686_22_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram14_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram15_run (by decide +kernel)

private theorem box27686_22_gram16_run : box27686_22_gram14_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram14_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram14_right

private def box27686_22_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram14_right 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram16_left : Option (Grid 12) := box27686_22_gram16_leftRows.map Grid.ofRows
private theorem box27686_22_gram16_left_eq : splitChild? row27686Orientation.signs box27686_22_gram14_right 0 0 1 10 (93948630028776) false = box27686_22_gram16_left := by decide +kernel

private def box27686_22_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram14_right 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram16_right : Option (Grid 12) := box27686_22_gram16_rightRows.map Grid.ofRows
private theorem box27686_22_gram16_right_eq : splitChild? row27686Orientation.signs box27686_22_gram14_right 0 0 1 10 (93948630028776) true = box27686_22_gram16_right := by decide +kernel

private def box27686_22_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram16_left.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341))).map Grid.toRows)
private def box27686_22_gram17_run0 : Option (Grid 12) := box27686_22_gram17_run0Rows.map Grid.ofRows
private theorem box27686_22_gram17_run0_eq : (box27686_22_gram16_left.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341)) = box27686_22_gram17_run0 := by decide +kernel

private theorem box27686_22_gram17_run : box27686_22_gram16_left.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341) = box27686_22_gram17_run0 :=
  box27686_22_gram17_run0_eq

def box27686_22_gram17 : Tree 12 := .close 6 0x7341437575a154a1a4717341
private theorem box27686_22_gram17_checked : box27686_22_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram16_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram17_run (by decide +kernel)

private def box27686_22_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram16_right.bind (run row27686Orientation.signs 5 0x7341437575a154a17341))).map Grid.toRows)
private def box27686_22_gram18_run0 : Option (Grid 12) := box27686_22_gram18_run0Rows.map Grid.ofRows
private theorem box27686_22_gram18_run0_eq : (box27686_22_gram16_right.bind (run row27686Orientation.signs 5 0x7341437575a154a17341)) = box27686_22_gram18_run0 := by decide +kernel

private theorem box27686_22_gram18_run : box27686_22_gram16_right.bind (run row27686Orientation.signs 5 0x7341437575a154a17341) = box27686_22_gram18_run0 :=
  box27686_22_gram18_run0_eq

def box27686_22_gram18 : Tree 12 := .close 5 0x7341437575a154a17341
private theorem box27686_22_gram18_checked : box27686_22_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram16_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram18_run (by decide +kernel)

def box27686_22_gram16 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram17 box27686_22_gram18
private theorem box27686_22_gram16_checked : box27686_22_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram14_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram16_run box27686_22_gram16_left_eq box27686_22_gram16_right_eq box27686_22_gram17_checked box27686_22_gram18_checked

def box27686_22_gram14 : Tree 12 := .split 0 0x0 1 10 (71131076820883) box27686_22_gram15 box27686_22_gram16
private theorem box27686_22_gram14_checked : box27686_22_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram13_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram14_run box27686_22_gram14_left_eq box27686_22_gram14_right_eq box27686_22_gram15_checked box27686_22_gram16_checked

private theorem box27686_22_gram19_run : box27686_22_gram13_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram13_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram13_right

private def box27686_22_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram13_right 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram19_left : Option (Grid 12) := box27686_22_gram19_leftRows.map Grid.ofRows
private theorem box27686_22_gram19_left_eq : splitChild? row27686Orientation.signs box27686_22_gram13_right 0 0 1 10 (71131076820883) false = box27686_22_gram19_left := by decide +kernel

private def box27686_22_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram13_right 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram19_right : Option (Grid 12) := box27686_22_gram19_rightRows.map Grid.ofRows
private theorem box27686_22_gram19_right_eq : splitChild? row27686Orientation.signs box27686_22_gram13_right 0 0 1 10 (71131076820883) true = box27686_22_gram19_right := by decide +kernel

private def box27686_22_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram19_left.bind (run row27686Orientation.signs 5 0x213032102130321021a7))).map Grid.toRows)
private def box27686_22_gram20_run0 : Option (Grid 12) := box27686_22_gram20_run0Rows.map Grid.ofRows
private theorem box27686_22_gram20_run0_eq : (box27686_22_gram19_left.bind (run row27686Orientation.signs 5 0x213032102130321021a7)) = box27686_22_gram20_run0 := by decide +kernel

private theorem box27686_22_gram20_run : box27686_22_gram19_left.bind (run row27686Orientation.signs 5 0x213032102130321021a7) = box27686_22_gram20_run0 :=
  box27686_22_gram20_run0_eq

private def box27686_22_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram20_run0 0 0 3 7 (-104886209614707) false).map Grid.toRows)
private def box27686_22_gram20_left : Option (Grid 12) := box27686_22_gram20_leftRows.map Grid.ofRows
private theorem box27686_22_gram20_left_eq : splitChild? row27686Orientation.signs box27686_22_gram20_run0 0 0 3 7 (-104886209614707) false = box27686_22_gram20_left := by decide +kernel

private def box27686_22_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram20_run0 0 0 3 7 (-104886209614707) true).map Grid.toRows)
private def box27686_22_gram20_right : Option (Grid 12) := box27686_22_gram20_rightRows.map Grid.ofRows
private theorem box27686_22_gram20_right_eq : splitChild? row27686Orientation.signs box27686_22_gram20_run0 0 0 3 7 (-104886209614707) true = box27686_22_gram20_right := by decide +kernel

private def box27686_22_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram20_left.bind (run row27686Orientation.signs 3 0x734171834371))).map Grid.toRows)
private def box27686_22_gram21_run0 : Option (Grid 12) := box27686_22_gram21_run0Rows.map Grid.ofRows
private theorem box27686_22_gram21_run0_eq : (box27686_22_gram20_left.bind (run row27686Orientation.signs 3 0x734171834371)) = box27686_22_gram21_run0 := by decide +kernel

private theorem box27686_22_gram21_run : box27686_22_gram20_left.bind (run row27686Orientation.signs 3 0x734171834371) = box27686_22_gram21_run0 :=
  box27686_22_gram21_run0_eq

def box27686_22_gram21 : Tree 12 := .close 3 0x734171834371
private theorem box27686_22_gram21_checked : box27686_22_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram20_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram21_run (by decide +kernel)

private def box27686_22_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram20_right.bind (run row27686Orientation.signs 9 0x702121702130321021737132703270313210))).map Grid.toRows)
private def box27686_22_gram22_run0 : Option (Grid 12) := box27686_22_gram22_run0Rows.map Grid.ofRows
private theorem box27686_22_gram22_run0_eq : (box27686_22_gram20_right.bind (run row27686Orientation.signs 9 0x702121702130321021737132703270313210)) = box27686_22_gram22_run0 := by decide +kernel

private theorem box27686_22_gram22_run : box27686_22_gram20_right.bind (run row27686Orientation.signs 9 0x702121702130321021737132703270313210) = box27686_22_gram22_run0 :=
  box27686_22_gram22_run0_eq

def box27686_22_gram22 : Tree 12 := .close 9 0x702121702130321021737132703270313210
private theorem box27686_22_gram22_checked : box27686_22_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram20_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram22_run (by decide +kernel)

def box27686_22_gram20 : Tree 12 := .split 5 0x213032102130321021a7 3 7 (-104886209614707) box27686_22_gram21 box27686_22_gram22
private theorem box27686_22_gram20_checked : box27686_22_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram19_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram20_run box27686_22_gram20_left_eq box27686_22_gram20_right_eq box27686_22_gram21_checked box27686_22_gram22_checked

private def box27686_22_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram19_right.bind (run row27686Orientation.signs 10 0x2130321021a771a35471a3712130321021a7a073))).map Grid.toRows)
private def box27686_22_gram23_run0 : Option (Grid 12) := box27686_22_gram23_run0Rows.map Grid.ofRows
private theorem box27686_22_gram23_run0_eq : (box27686_22_gram19_right.bind (run row27686Orientation.signs 10 0x2130321021a771a35471a3712130321021a7a073)) = box27686_22_gram23_run0 := by decide +kernel

private theorem box27686_22_gram23_run : box27686_22_gram19_right.bind (run row27686Orientation.signs 10 0x2130321021a771a35471a3712130321021a7a073) = box27686_22_gram23_run0 :=
  box27686_22_gram23_run0_eq

private def box27686_22_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram23_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram23_left : Option (Grid 12) := box27686_22_gram23_leftRows.map Grid.ofRows
private theorem box27686_22_gram23_left_eq : splitChild? row27686Orientation.signs box27686_22_gram23_run0 0 0 1 10 (93948630028776) false = box27686_22_gram23_left := by decide +kernel

private def box27686_22_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram23_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram23_right : Option (Grid 12) := box27686_22_gram23_rightRows.map Grid.ofRows
private theorem box27686_22_gram23_right_eq : splitChild? row27686Orientation.signs box27686_22_gram23_run0 0 0 1 10 (93948630028776) true = box27686_22_gram23_right := by decide +kernel

private def box27686_22_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram23_left.bind (run row27686Orientation.signs 32 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a45142315470975095402130321042a7217370325071a45154702130321021a75473a253703243715071954170312130321021a7a25370322130321021a775a173a150a1a371a031))).map Grid.toRows)
private def box27686_22_gram24_run0 : Option (Grid 12) := box27686_22_gram24_run0Rows.map Grid.ofRows
private theorem box27686_22_gram24_run0_eq : (box27686_22_gram23_left.bind (run row27686Orientation.signs 32 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a45142315470975095402130321042a7217370325071a45154702130321021a75473a253703243715071954170312130321021a7a25370322130321021a775a173a150a1a371a031)) = box27686_22_gram24_run0 := by decide +kernel

private def box27686_22_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram24_run0.bind (run row27686Orientation.signs 27 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a451423154709750))).map Grid.toRows)
private def box27686_22_gram24_run32 : Option (Grid 12) := box27686_22_gram24_run32Rows.map Grid.ofRows
private theorem box27686_22_gram24_run32_eq : (box27686_22_gram24_run0.bind (run row27686Orientation.signs 27 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a451423154709750)) = box27686_22_gram24_run32 := by decide +kernel

private theorem box27686_22_gram24_run : box27686_22_gram23_left.bind (run row27686Orientation.signs 59 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a45142315470975095402130321042a7217370325071a45154702130321021a75473a253703243715071954170312130321021a7a25370322130321021a775a173a150a1a371a031) = box27686_22_gram24_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a45142315470975095402130321042a7217370325071a45154702130321021a75473a253703243715071954170312130321021a7a25370322130321021a775a173a150a1a371a031 box27686_22_gram24_run0_eq (box27686_22_gram24_run32_eq)

def box27686_22_gram24 : Tree 12 := .close 59 0x7021217021307120321070942173975340727132703275a17341423195402130321042a770942173975343727132a45142315470975095402130321042a7217370325071a45154702130321021a75473a253703243715071954170312130321021a7a25370322130321021a775a173a150a1a371a031
private theorem box27686_22_gram24_checked : box27686_22_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram24_run (by decide +kernel)

private def box27686_22_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram23_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a173a1))).map Grid.toRows)
private def box27686_22_gram25_run0 : Option (Grid 12) := box27686_22_gram25_run0Rows.map Grid.ofRows
private theorem box27686_22_gram25_run0_eq : (box27686_22_gram23_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a173a1)) = box27686_22_gram25_run0 := by decide +kernel

private theorem box27686_22_gram25_run : box27686_22_gram23_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a173a1) = box27686_22_gram25_run0 :=
  box27686_22_gram25_run0_eq

def box27686_22_gram25 : Tree 12 := .close 6 0x7341437571a375a154a173a1
private theorem box27686_22_gram25_checked : box27686_22_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram23_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram25_run (by decide +kernel)

def box27686_22_gram23 : Tree 12 := .split 10 0x2130321021a771a35471a3712130321021a7a073 1 10 (93948630028776) box27686_22_gram24 box27686_22_gram25
private theorem box27686_22_gram23_checked : box27686_22_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram23_run box27686_22_gram23_left_eq box27686_22_gram23_right_eq box27686_22_gram24_checked box27686_22_gram25_checked

def box27686_22_gram19 : Tree 12 := .split 0 0x0 1 10 (71131076820883) box27686_22_gram20 box27686_22_gram23
private theorem box27686_22_gram19_checked : box27686_22_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram13_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram19_run box27686_22_gram19_left_eq box27686_22_gram19_right_eq box27686_22_gram20_checked box27686_22_gram23_checked

def box27686_22_gram13 : Tree 12 := .split 0 0x0 1 7 (-71131076820884) box27686_22_gram14 box27686_22_gram19
private theorem box27686_22_gram13_checked : box27686_22_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram12_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram13_run box27686_22_gram13_left_eq box27686_22_gram13_right_eq box27686_22_gram14_checked box27686_22_gram19_checked

private def box27686_22_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3))).map Grid.toRows)
private def box27686_22_gram26_run0 : Option (Grid 12) := box27686_22_gram26_run0Rows.map Grid.ofRows
private theorem box27686_22_gram26_run0_eq : (box27686_22_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3)) = box27686_22_gram26_run0 := by decide +kernel

private theorem box27686_22_gram26_run : box27686_22_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3) = box27686_22_gram26_run0 :=
  box27686_22_gram26_run0_eq

def box27686_22_gram26 : Tree 12 := .close 5 0x917391434371734171a3
private theorem box27686_22_gram26_checked : box27686_22_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram26_run (by decide +kernel)

def box27686_22_gram12 : Tree 12 := .split 0 0x0 1 10 (116766183236669) box27686_22_gram13 box27686_22_gram26
private theorem box27686_22_gram12_checked : box27686_22_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram12_run box27686_22_gram12_left_eq box27686_22_gram12_right_eq box27686_22_gram13_checked box27686_22_gram26_checked

def box27686_22_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-116766183236669) box27686_22_gram3 box27686_22_gram12
theorem box27686_22_gram2_checked : box27686_22_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2_run box27686_22_gram2_left_eq box27686_22_gram2_right_eq box27686_22_gram3_checked box27686_22_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
