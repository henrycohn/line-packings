module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_23_gram2_run0 : Option (Grid 12) := box27686_23_gram2_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2_run0_eq : (box27686_23_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_23_gram2_run0 := by decide +kernel

private theorem box27686_23_gram2_run : box27686_23_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_23_gram2_run0 :=
  box27686_23_gram2_run0_eq

private def box27686_23_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2_run0 0 0 1 7 (-117131468762085) false).map Grid.toRows)
private def box27686_23_gram2_left : Option (Grid 12) := box27686_23_gram2_leftRows.map Grid.ofRows
private theorem box27686_23_gram2_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2_run0 0 0 1 7 (-117131468762085) false = box27686_23_gram2_left := by decide +kernel

private def box27686_23_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2_run0 0 0 1 7 (-117131468762085) true).map Grid.toRows)
private def box27686_23_gram2_right : Option (Grid 12) := box27686_23_gram2_rightRows.map Grid.ofRows
private theorem box27686_23_gram2_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2_run0 0 0 1 7 (-117131468762085) true = box27686_23_gram2_right := by decide +kernel

private def box27686_23_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2_left.bind (run row27686Orientation.signs 3 0x9174a0737341))).map Grid.toRows)
private def box27686_23_gram3_run0 : Option (Grid 12) := box27686_23_gram3_run0Rows.map Grid.ofRows
private theorem box27686_23_gram3_run0_eq : (box27686_23_gram2_left.bind (run row27686Orientation.signs 3 0x9174a0737341)) = box27686_23_gram3_run0 := by decide +kernel

private theorem box27686_23_gram3_run : box27686_23_gram2_left.bind (run row27686Orientation.signs 3 0x9174a0737341) = box27686_23_gram3_run0 :=
  box27686_23_gram3_run0_eq

private def box27686_23_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram3_run0 0 0 1 10 (117131468762084) false).map Grid.toRows)
private def box27686_23_gram3_left : Option (Grid 12) := box27686_23_gram3_leftRows.map Grid.ofRows
private theorem box27686_23_gram3_left_eq : splitChild? row27686Orientation.signs box27686_23_gram3_run0 0 0 1 10 (117131468762084) false = box27686_23_gram3_left := by decide +kernel

private def box27686_23_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram3_run0 0 0 1 10 (117131468762084) true).map Grid.toRows)
private def box27686_23_gram3_right : Option (Grid 12) := box27686_23_gram3_rightRows.map Grid.ofRows
private theorem box27686_23_gram3_right_eq : splitChild? row27686Orientation.signs box27686_23_gram3_run0 0 0 1 10 (117131468762084) true = box27686_23_gram3_right := by decide +kernel

private theorem box27686_23_gram4_run : box27686_23_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram3_left

private def box27686_23_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram3_left 0 0 1 7 (-162676291391896) false).map Grid.toRows)
private def box27686_23_gram4_left : Option (Grid 12) := box27686_23_gram4_leftRows.map Grid.ofRows
private theorem box27686_23_gram4_left_eq : splitChild? row27686Orientation.signs box27686_23_gram3_left 0 0 1 7 (-162676291391896) false = box27686_23_gram4_left := by decide +kernel

private def box27686_23_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram3_left 0 0 1 7 (-162676291391896) true).map Grid.toRows)
private def box27686_23_gram4_right : Option (Grid 12) := box27686_23_gram4_rightRows.map Grid.ofRows
private theorem box27686_23_gram4_right_eq : splitChild? row27686Orientation.signs box27686_23_gram3_left 0 0 1 7 (-162676291391896) true = box27686_23_gram4_right := by decide +kernel

private def box27686_23_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031))).map Grid.toRows)
private def box27686_23_gram5_run0 : Option (Grid 12) := box27686_23_gram5_run0Rows.map Grid.ofRows
private theorem box27686_23_gram5_run0_eq : (box27686_23_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031)) = box27686_23_gram5_run0 := by decide +kernel

private theorem box27686_23_gram5_run : box27686_23_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031) = box27686_23_gram5_run0 :=
  box27686_23_gram5_run0_eq

def box27686_23_gram5 : Tree 12 := .close 12 0x107371434371734171304397734170319740713073417031
private theorem box27686_23_gram5_checked : box27686_23_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram5_run (by decide +kernel)

private def box27686_23_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram4_right.bind (run row27686Orientation.signs 12 0x7394439197409174974197319173734143a7a47197417031))).map Grid.toRows)
private def box27686_23_gram6_run0 : Option (Grid 12) := box27686_23_gram6_run0Rows.map Grid.ofRows
private theorem box27686_23_gram6_run0_eq : (box27686_23_gram4_right.bind (run row27686Orientation.signs 12 0x7394439197409174974197319173734143a7a47197417031)) = box27686_23_gram6_run0 := by decide +kernel

private theorem box27686_23_gram6_run : box27686_23_gram4_right.bind (run row27686Orientation.signs 12 0x7394439197409174974197319173734143a7a47197417031) = box27686_23_gram6_run0 :=
  box27686_23_gram6_run0_eq

def box27686_23_gram6 : Tree 12 := .close 12 0x7394439197409174974197319173734143a7a47197417031
private theorem box27686_23_gram6_checked : box27686_23_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram6_run (by decide +kernel)

def box27686_23_gram4 : Tree 12 := .split 0 0x0 1 7 (-162676291391896) box27686_23_gram5 box27686_23_gram6
private theorem box27686_23_gram4_checked : box27686_23_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram4_run box27686_23_gram4_left_eq box27686_23_gram4_right_eq box27686_23_gram5_checked box27686_23_gram6_checked

private def box27686_23_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram3_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_23_gram7_run0 : Option (Grid 12) := box27686_23_gram7_run0Rows.map Grid.ofRows
private theorem box27686_23_gram7_run0_eq : (box27686_23_gram3_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_23_gram7_run0 := by decide +kernel

private theorem box27686_23_gram7_run : box27686_23_gram3_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_23_gram7_run0 :=
  box27686_23_gram7_run0_eq

private def box27686_23_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram7_run0 0 0 1 10 (162676291391895) false).map Grid.toRows)
private def box27686_23_gram7_left : Option (Grid 12) := box27686_23_gram7_leftRows.map Grid.ofRows
private theorem box27686_23_gram7_left_eq : splitChild? row27686Orientation.signs box27686_23_gram7_run0 0 0 1 10 (162676291391895) false = box27686_23_gram7_left := by decide +kernel

private def box27686_23_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram7_run0 0 0 1 10 (162676291391895) true).map Grid.toRows)
private def box27686_23_gram7_right : Option (Grid 12) := box27686_23_gram7_rightRows.map Grid.ofRows
private theorem box27686_23_gram7_right_eq : splitChild? row27686Orientation.signs box27686_23_gram7_run0 0 0 1 10 (162676291391895) true = box27686_23_gram7_right := by decide +kernel

private def box27686_23_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram7_left.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram8_run0 : Option (Grid 12) := box27686_23_gram8_run0Rows.map Grid.ofRows
private theorem box27686_23_gram8_run0_eq : (box27686_23_gram7_left.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram8_run0 := by decide +kernel

private theorem box27686_23_gram8_run : box27686_23_gram7_left.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram8_run0 :=
  box27686_23_gram8_run0_eq

private def box27686_23_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram8_run0 0 0 1 7 (-162676291391896) false).map Grid.toRows)
private def box27686_23_gram8_left : Option (Grid 12) := box27686_23_gram8_leftRows.map Grid.ofRows
private theorem box27686_23_gram8_left_eq : splitChild? row27686Orientation.signs box27686_23_gram8_run0 0 0 1 7 (-162676291391896) false = box27686_23_gram8_left := by decide +kernel

private def box27686_23_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram8_run0 0 0 1 7 (-162676291391896) true).map Grid.toRows)
private def box27686_23_gram8_right : Option (Grid 12) := box27686_23_gram8_rightRows.map Grid.ofRows
private theorem box27686_23_gram8_right_eq : splitChild? row27686Orientation.signs box27686_23_gram8_run0 0 0 1 7 (-162676291391896) true = box27686_23_gram8_right := by decide +kernel

private def box27686_23_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram8_left.bind (run row27686Orientation.signs 13 0x74314370713043a773417031a470713043a7a073a47173417031))).map Grid.toRows)
private def box27686_23_gram9_run0 : Option (Grid 12) := box27686_23_gram9_run0Rows.map Grid.ofRows
private theorem box27686_23_gram9_run0_eq : (box27686_23_gram8_left.bind (run row27686Orientation.signs 13 0x74314370713043a773417031a470713043a7a073a47173417031)) = box27686_23_gram9_run0 := by decide +kernel

private theorem box27686_23_gram9_run : box27686_23_gram8_left.bind (run row27686Orientation.signs 13 0x74314370713043a773417031a470713043a7a073a47173417031) = box27686_23_gram9_run0 :=
  box27686_23_gram9_run0_eq

def box27686_23_gram9 : Tree 12 := .close 13 0x74314370713043a773417031a470713043a7a073a47173417031
private theorem box27686_23_gram9_checked : box27686_23_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram8_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram9_run (by decide +kernel)

private def box27686_23_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram8_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram10_run0 : Option (Grid 12) := box27686_23_gram10_run0Rows.map Grid.ofRows
private theorem box27686_23_gram10_run0_eq : (box27686_23_gram8_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_23_gram10_run0 := by decide +kernel

private theorem box27686_23_gram10_run : box27686_23_gram8_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_23_gram10_run0 :=
  box27686_23_gram10_run0_eq

def box27686_23_gram10 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_23_gram10_checked : box27686_23_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram8_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram10_run (by decide +kernel)

def box27686_23_gram8 : Tree 12 := .split 1 0xa031 1 7 (-162676291391896) box27686_23_gram9 box27686_23_gram10
private theorem box27686_23_gram8_checked : box27686_23_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram7_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram8_run box27686_23_gram8_left_eq box27686_23_gram8_right_eq box27686_23_gram9_checked box27686_23_gram10_checked

private def box27686_23_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram7_right.bind (run row27686Orientation.signs 10 0x73407310431040a7a073703173a0a41071a3a031))).map Grid.toRows)
private def box27686_23_gram11_run0 : Option (Grid 12) := box27686_23_gram11_run0Rows.map Grid.ofRows
private theorem box27686_23_gram11_run0_eq : (box27686_23_gram7_right.bind (run row27686Orientation.signs 10 0x73407310431040a7a073703173a0a41071a3a031)) = box27686_23_gram11_run0 := by decide +kernel

private theorem box27686_23_gram11_run : box27686_23_gram7_right.bind (run row27686Orientation.signs 10 0x73407310431040a7a073703173a0a41071a3a031) = box27686_23_gram11_run0 :=
  box27686_23_gram11_run0_eq

def box27686_23_gram11 : Tree 12 := .close 10 0x73407310431040a7a073703173a0a41071a3a031
private theorem box27686_23_gram11_checked : box27686_23_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram7_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram11_run (by decide +kernel)

def box27686_23_gram7 : Tree 12 := .split 1 0xa351 1 10 (162676291391895) box27686_23_gram8 box27686_23_gram11
private theorem box27686_23_gram7_checked : box27686_23_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram7_run box27686_23_gram7_left_eq box27686_23_gram7_right_eq box27686_23_gram8_checked box27686_23_gram11_checked

def box27686_23_gram3 : Tree 12 := .split 3 0x9174a0737341 1 10 (117131468762084) box27686_23_gram4 box27686_23_gram7
private theorem box27686_23_gram3_checked : box27686_23_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram3_run box27686_23_gram3_left_eq box27686_23_gram3_right_eq box27686_23_gram4_checked box27686_23_gram7_checked

private theorem box27686_23_gram12_run : box27686_23_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2_right

private def box27686_23_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2_right 0 0 1 10 (117131468762084) false).map Grid.toRows)
private def box27686_23_gram12_left : Option (Grid 12) := box27686_23_gram12_leftRows.map Grid.ofRows
private theorem box27686_23_gram12_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2_right 0 0 1 10 (117131468762084) false = box27686_23_gram12_left := by decide +kernel

private def box27686_23_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2_right 0 0 1 10 (117131468762084) true).map Grid.toRows)
private def box27686_23_gram12_right : Option (Grid 12) := box27686_23_gram12_rightRows.map Grid.ofRows
private theorem box27686_23_gram12_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2_right 0 0 1 10 (117131468762084) true = box27686_23_gram12_right := by decide +kernel

private theorem box27686_23_gram13_run : box27686_23_gram12_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram12_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram12_left

private def box27686_23_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram12_left 0 0 3 7 (-121626362543156) false).map Grid.toRows)
private def box27686_23_gram13_left : Option (Grid 12) := box27686_23_gram13_leftRows.map Grid.ofRows
private theorem box27686_23_gram13_left_eq : splitChild? row27686Orientation.signs box27686_23_gram12_left 0 0 3 7 (-121626362543156) false = box27686_23_gram13_left := by decide +kernel

private def box27686_23_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram12_left 0 0 3 7 (-121626362543156) true).map Grid.toRows)
private def box27686_23_gram13_right : Option (Grid 12) := box27686_23_gram13_rightRows.map Grid.ofRows
private theorem box27686_23_gram13_right_eq : splitChild? row27686Orientation.signs box27686_23_gram12_left 0 0 3 7 (-121626362543156) true = box27686_23_gram13_right := by decide +kernel

private def box27686_23_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram13_left.bind (run row27686Orientation.signs 2 0x73417183))).map Grid.toRows)
private def box27686_23_gram14_run0 : Option (Grid 12) := box27686_23_gram14_run0Rows.map Grid.ofRows
private theorem box27686_23_gram14_run0_eq : (box27686_23_gram13_left.bind (run row27686Orientation.signs 2 0x73417183)) = box27686_23_gram14_run0 := by decide +kernel

private theorem box27686_23_gram14_run : box27686_23_gram13_left.bind (run row27686Orientation.signs 2 0x73417183) = box27686_23_gram14_run0 :=
  box27686_23_gram14_run0_eq

def box27686_23_gram14 : Tree 12 := .close 2 0x73417183
private theorem box27686_23_gram14_checked : box27686_23_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram13_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram14_run (by decide +kernel)

private theorem box27686_23_gram15_run : box27686_23_gram13_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram13_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram13_right

private def box27686_23_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram13_right 0 0 1 7 (-71586646132274) false).map Grid.toRows)
private def box27686_23_gram15_left : Option (Grid 12) := box27686_23_gram15_leftRows.map Grid.ofRows
private theorem box27686_23_gram15_left_eq : splitChild? row27686Orientation.signs box27686_23_gram13_right 0 0 1 7 (-71586646132274) false = box27686_23_gram15_left := by decide +kernel

private def box27686_23_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram13_right 0 0 1 7 (-71586646132274) true).map Grid.toRows)
private def box27686_23_gram15_right : Option (Grid 12) := box27686_23_gram15_rightRows.map Grid.ofRows
private theorem box27686_23_gram15_right_eq : splitChild? row27686Orientation.signs box27686_23_gram13_right 0 0 1 7 (-71586646132274) true = box27686_23_gram15_right := by decide +kernel

private theorem box27686_23_gram16_run : box27686_23_gram15_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram15_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram15_left

private def box27686_23_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram15_left 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram16_left : Option (Grid 12) := box27686_23_gram16_leftRows.map Grid.ofRows
private theorem box27686_23_gram16_left_eq : splitChild? row27686Orientation.signs box27686_23_gram15_left 0 0 1 10 (71586646132273) false = box27686_23_gram16_left := by decide +kernel

private def box27686_23_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram15_left 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram16_right : Option (Grid 12) := box27686_23_gram16_rightRows.map Grid.ofRows
private theorem box27686_23_gram16_right_eq : splitChild? row27686Orientation.signs box27686_23_gram15_left 0 0 1 10 (71586646132273) true = box27686_23_gram16_right := by decide +kernel

private def box27686_23_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram16_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471))).map Grid.toRows)
private def box27686_23_gram17_run0 : Option (Grid 12) := box27686_23_gram17_run0Rows.map Grid.ofRows
private theorem box27686_23_gram17_run0_eq : (box27686_23_gram16_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471)) = box27686_23_gram17_run0 := by decide +kernel

private theorem box27686_23_gram17_run : box27686_23_gram16_left.bind (run row27686Orientation.signs 6 0x734143919173734143a7a471) = box27686_23_gram17_run0 :=
  box27686_23_gram17_run0_eq

def box27686_23_gram17 : Tree 12 := .close 6 0x734143919173734143a7a471
private theorem box27686_23_gram17_checked : box27686_23_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram16_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram17_run (by decide +kernel)

private def box27686_23_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram16_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_23_gram18_run0 : Option (Grid 12) := box27686_23_gram18_run0Rows.map Grid.ofRows
private theorem box27686_23_gram18_run0_eq : (box27686_23_gram16_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_23_gram18_run0 := by decide +kernel

private theorem box27686_23_gram18_run : box27686_23_gram16_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_23_gram18_run0 :=
  box27686_23_gram18_run0_eq

private def box27686_23_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram18_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram18_left : Option (Grid 12) := box27686_23_gram18_leftRows.map Grid.ofRows
private theorem box27686_23_gram18_left_eq : splitChild? row27686Orientation.signs box27686_23_gram18_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram18_left := by decide +kernel

private def box27686_23_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram18_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram18_right : Option (Grid 12) := box27686_23_gram18_rightRows.map Grid.ofRows
private theorem box27686_23_gram18_right_eq : splitChild? row27686Orientation.signs box27686_23_gram18_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram18_right := by decide +kernel

private def box27686_23_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram18_left.bind (run row27686Orientation.signs 5 0x75435471537143717341))).map Grid.toRows)
private def box27686_23_gram19_run0 : Option (Grid 12) := box27686_23_gram19_run0Rows.map Grid.ofRows
private theorem box27686_23_gram19_run0_eq : (box27686_23_gram18_left.bind (run row27686Orientation.signs 5 0x75435471537143717341)) = box27686_23_gram19_run0 := by decide +kernel

private theorem box27686_23_gram19_run : box27686_23_gram18_left.bind (run row27686Orientation.signs 5 0x75435471537143717341) = box27686_23_gram19_run0 :=
  box27686_23_gram19_run0_eq

def box27686_23_gram19 : Tree 12 := .close 5 0x75435471537143717341
private theorem box27686_23_gram19_checked : box27686_23_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram18_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram19_run (by decide +kernel)

private def box27686_23_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram18_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341))).map Grid.toRows)
private def box27686_23_gram20_run0 : Option (Grid 12) := box27686_23_gram20_run0Rows.map Grid.ofRows
private theorem box27686_23_gram20_run0_eq : (box27686_23_gram18_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341)) = box27686_23_gram20_run0 := by decide +kernel

private theorem box27686_23_gram20_run : box27686_23_gram18_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341) = box27686_23_gram20_run0 :=
  box27686_23_gram20_run0_eq

def box27686_23_gram20 : Tree 12 := .close 5 0x754375a1547143717341
private theorem box27686_23_gram20_checked : box27686_23_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram18_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram20_run (by decide +kernel)

def box27686_23_gram18 : Tree 12 := .split 1 0x75a1 1 7 (-94359057447180) box27686_23_gram19 box27686_23_gram20
private theorem box27686_23_gram18_checked : box27686_23_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram16_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram18_run box27686_23_gram18_left_eq box27686_23_gram18_right_eq box27686_23_gram19_checked box27686_23_gram20_checked

def box27686_23_gram16 : Tree 12 := .split 0 0x0 1 10 (71586646132273) box27686_23_gram17 box27686_23_gram18
private theorem box27686_23_gram16_checked : box27686_23_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram15_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram16_run box27686_23_gram16_left_eq box27686_23_gram16_right_eq box27686_23_gram17_checked box27686_23_gram18_checked

private def box27686_23_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram15_right.bind (run row27686Orientation.signs 5 0x21303270a07343717031))).map Grid.toRows)
private def box27686_23_gram21_run0 : Option (Grid 12) := box27686_23_gram21_run0Rows.map Grid.ofRows
private theorem box27686_23_gram21_run0_eq : (box27686_23_gram15_right.bind (run row27686Orientation.signs 5 0x21303270a07343717031)) = box27686_23_gram21_run0 := by decide +kernel

private theorem box27686_23_gram21_run : box27686_23_gram15_right.bind (run row27686Orientation.signs 5 0x21303270a07343717031) = box27686_23_gram21_run0 :=
  box27686_23_gram21_run0_eq

private def box27686_23_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram21_run0 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram21_left : Option (Grid 12) := box27686_23_gram21_leftRows.map Grid.ofRows
private theorem box27686_23_gram21_left_eq : splitChild? row27686Orientation.signs box27686_23_gram21_run0 0 0 1 10 (71586646132273) false = box27686_23_gram21_left := by decide +kernel

private def box27686_23_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram21_run0 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram21_right : Option (Grid 12) := box27686_23_gram21_rightRows.map Grid.ofRows
private theorem box27686_23_gram21_right_eq : splitChild? row27686Orientation.signs box27686_23_gram21_run0 0 0 1 10 (71586646132273) true = box27686_23_gram21_right := by decide +kernel

private def box27686_23_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram21_left.bind (run row27686Orientation.signs 13 0x31202173327173412130321021a77132213032102130321021a7))).map Grid.toRows)
private def box27686_23_gram22_run0 : Option (Grid 12) := box27686_23_gram22_run0Rows.map Grid.ofRows
private theorem box27686_23_gram22_run0_eq : (box27686_23_gram21_left.bind (run row27686Orientation.signs 13 0x31202173327173412130321021a77132213032102130321021a7)) = box27686_23_gram22_run0 := by decide +kernel

private theorem box27686_23_gram22_run : box27686_23_gram21_left.bind (run row27686Orientation.signs 13 0x31202173327173412130321021a77132213032102130321021a7) = box27686_23_gram22_run0 :=
  box27686_23_gram22_run0_eq

def box27686_23_gram22 : Tree 12 := .close 13 0x31202173327173412130321021a77132213032102130321021a7
private theorem box27686_23_gram22_checked : box27686_23_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram21_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram22_run (by decide +kernel)

private def box27686_23_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram21_right.bind (run row27686Orientation.signs 12 0x21303270703232707032703132707032734171a35471a371))).map Grid.toRows)
private def box27686_23_gram23_run0 : Option (Grid 12) := box27686_23_gram23_run0Rows.map Grid.ofRows
private theorem box27686_23_gram23_run0_eq : (box27686_23_gram21_right.bind (run row27686Orientation.signs 12 0x21303270703232707032703132707032734171a35471a371)) = box27686_23_gram23_run0 := by decide +kernel

private theorem box27686_23_gram23_run : box27686_23_gram21_right.bind (run row27686Orientation.signs 12 0x21303270703232707032703132707032734171a35471a371) = box27686_23_gram23_run0 :=
  box27686_23_gram23_run0_eq

private def box27686_23_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram23_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram23_left : Option (Grid 12) := box27686_23_gram23_leftRows.map Grid.ofRows
private theorem box27686_23_gram23_left_eq : splitChild? row27686Orientation.signs box27686_23_gram23_run0 0 0 1 10 (94359057447178) false = box27686_23_gram23_left := by decide +kernel

private def box27686_23_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram23_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram23_right : Option (Grid 12) := box27686_23_gram23_rightRows.map Grid.ofRows
private theorem box27686_23_gram23_right_eq : splitChild? row27686Orientation.signs box27686_23_gram23_run0 0 0 1 10 (94359057447178) true = box27686_23_gram23_right := by decide +kernel

private def box27686_23_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram23_left.bind (run row27686Orientation.signs 32 0x1073713270323271734121303210217343727132734142312130321042a721737132a45154702130321021732130321021a75473a253507173412130321021a771a3a253703275a150a1a37143712130321021a771a3a371a031))).map Grid.toRows)
private def box27686_23_gram24_run0 : Option (Grid 12) := box27686_23_gram24_run0Rows.map Grid.ofRows
private theorem box27686_23_gram24_run0_eq : (box27686_23_gram23_left.bind (run row27686Orientation.signs 32 0x1073713270323271734121303210217343727132734142312130321042a721737132a45154702130321021732130321021a75473a253507173412130321021a771a3a253703275a150a1a37143712130321021a771a3a371a031)) = box27686_23_gram24_run0 := by decide +kernel

private def box27686_23_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram24_run0.bind (run row27686Orientation.signs 13 0x1073713270323271734121303210217343727132734142312130))).map Grid.toRows)
private def box27686_23_gram24_run32 : Option (Grid 12) := box27686_23_gram24_run32Rows.map Grid.ofRows
private theorem box27686_23_gram24_run32_eq : (box27686_23_gram24_run0.bind (run row27686Orientation.signs 13 0x1073713270323271734121303210217343727132734142312130)) = box27686_23_gram24_run32 := by decide +kernel

private theorem box27686_23_gram24_run : box27686_23_gram23_left.bind (run row27686Orientation.signs 45 0x1073713270323271734121303210217343727132734142312130321042a721737132a45154702130321021732130321021a75473a253507173412130321021a771a3a253703275a150a1a37143712130321021a771a3a371a031) = box27686_23_gram24_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x1073713270323271734121303210217343727132734142312130321042a721737132a45154702130321021732130321021a75473a253507173412130321021a771a3a253703275a150a1a37143712130321021a771a3a371a031 box27686_23_gram24_run0_eq (box27686_23_gram24_run32_eq)

def box27686_23_gram24 : Tree 12 := .close 45 0x1073713270323271734121303210217343727132734142312130321042a721737132a45154702130321021732130321021a75473a253507173412130321021a771a3a253703275a150a1a37143712130321021a771a3a371a031
private theorem box27686_23_gram24_checked : box27686_23_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram24_run (by decide +kernel)

private def box27686_23_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram23_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_23_gram25_run0 : Option (Grid 12) := box27686_23_gram25_run0Rows.map Grid.ofRows
private theorem box27686_23_gram25_run0_eq : (box27686_23_gram23_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_23_gram25_run0 := by decide +kernel

private theorem box27686_23_gram25_run : box27686_23_gram23_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_23_gram25_run0 :=
  box27686_23_gram25_run0_eq

def box27686_23_gram25 : Tree 12 := .close 2 0x734171a3
private theorem box27686_23_gram25_checked : box27686_23_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram23_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram25_run (by decide +kernel)

def box27686_23_gram23 : Tree 12 := .split 12 0x21303270703232707032703132707032734171a35471a371 1 10 (94359057447178) box27686_23_gram24 box27686_23_gram25
private theorem box27686_23_gram23_checked : box27686_23_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram23_run box27686_23_gram23_left_eq box27686_23_gram23_right_eq box27686_23_gram24_checked box27686_23_gram25_checked

def box27686_23_gram21 : Tree 12 := .split 5 0x21303270a07343717031 1 10 (71586646132273) box27686_23_gram22 box27686_23_gram23
private theorem box27686_23_gram21_checked : box27686_23_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram21_run box27686_23_gram21_left_eq box27686_23_gram21_right_eq box27686_23_gram22_checked box27686_23_gram23_checked

def box27686_23_gram15 : Tree 12 := .split 0 0x0 1 7 (-71586646132274) box27686_23_gram16 box27686_23_gram21
private theorem box27686_23_gram15_checked : box27686_23_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram13_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram15_run box27686_23_gram15_left_eq box27686_23_gram15_right_eq box27686_23_gram16_checked box27686_23_gram21_checked

def box27686_23_gram13 : Tree 12 := .split 0 0x0 3 7 (-121626362543156) box27686_23_gram14 box27686_23_gram15
private theorem box27686_23_gram13_checked : box27686_23_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram12_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram13_run box27686_23_gram13_left_eq box27686_23_gram13_right_eq box27686_23_gram14_checked box27686_23_gram15_checked

private def box27686_23_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram12_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3))).map Grid.toRows)
private def box27686_23_gram26_run0 : Option (Grid 12) := box27686_23_gram26_run0Rows.map Grid.ofRows
private theorem box27686_23_gram26_run0_eq : (box27686_23_gram12_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3)) = box27686_23_gram26_run0 := by decide +kernel

private theorem box27686_23_gram26_run : box27686_23_gram12_right.bind (run row27686Orientation.signs 6 0x9173974391434371734171a3) = box27686_23_gram26_run0 :=
  box27686_23_gram26_run0_eq

def box27686_23_gram26 : Tree 12 := .close 6 0x9173974391434371734171a3
private theorem box27686_23_gram26_checked : box27686_23_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram26_run (by decide +kernel)

def box27686_23_gram12 : Tree 12 := .split 0 0x0 1 10 (117131468762084) box27686_23_gram13 box27686_23_gram26
private theorem box27686_23_gram12_checked : box27686_23_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram12_run box27686_23_gram12_left_eq box27686_23_gram12_right_eq box27686_23_gram13_checked box27686_23_gram26_checked

def box27686_23_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-117131468762085) box27686_23_gram3 box27686_23_gram12
theorem box27686_23_gram2_checked : box27686_23_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2_run box27686_23_gram2_left_eq box27686_23_gram2_right_eq box27686_23_gram3_checked box27686_23_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
