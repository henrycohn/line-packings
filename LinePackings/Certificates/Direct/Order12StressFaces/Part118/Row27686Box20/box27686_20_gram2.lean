module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_20_gram2_run0 : Option (Grid 12) := box27686_20_gram2_run0Rows.map Grid.ofRows
private theorem box27686_20_gram2_run0_eq : (box27686_20_gram1_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_20_gram2_run0 := by decide +kernel

private theorem box27686_20_gram2_run : box27686_20_gram1_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_20_gram2_run0 :=
  box27686_20_gram2_run0_eq

private def box27686_20_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram2_run0 0 0 1 7 (-116036339512779) false).map Grid.toRows)
private def box27686_20_gram2_left : Option (Grid 12) := box27686_20_gram2_leftRows.map Grid.ofRows
private theorem box27686_20_gram2_left_eq : splitChild? row27686Orientation.signs box27686_20_gram2_run0 0 0 1 7 (-116036339512779) false = box27686_20_gram2_left := by decide +kernel

private def box27686_20_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram2_run0 0 0 1 7 (-116036339512779) true).map Grid.toRows)
private def box27686_20_gram2_right : Option (Grid 12) := box27686_20_gram2_rightRows.map Grid.ofRows
private theorem box27686_20_gram2_right_eq : splitChild? row27686Orientation.signs box27686_20_gram2_run0 0 0 1 7 (-116036339512779) true = box27686_20_gram2_right := by decide +kernel

private def box27686_20_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram2_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_20_gram3_run0 : Option (Grid 12) := box27686_20_gram3_run0Rows.map Grid.ofRows
private theorem box27686_20_gram3_run0_eq : (box27686_20_gram2_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_20_gram3_run0 := by decide +kernel

private theorem box27686_20_gram3_run : box27686_20_gram2_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_20_gram3_run0 :=
  box27686_20_gram3_run0_eq

private def box27686_20_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram3_run0 0 0 1 10 (116036339512778) false).map Grid.toRows)
private def box27686_20_gram3_left : Option (Grid 12) := box27686_20_gram3_leftRows.map Grid.ofRows
private theorem box27686_20_gram3_left_eq : splitChild? row27686Orientation.signs box27686_20_gram3_run0 0 0 1 10 (116036339512778) false = box27686_20_gram3_left := by decide +kernel

private def box27686_20_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram3_run0 0 0 1 10 (116036339512778) true).map Grid.toRows)
private def box27686_20_gram3_right : Option (Grid 12) := box27686_20_gram3_rightRows.map Grid.ofRows
private theorem box27686_20_gram3_right_eq : splitChild? row27686Orientation.signs box27686_20_gram3_run0 0 0 1 10 (116036339512778) true = box27686_20_gram3_right := by decide +kernel

private theorem box27686_20_gram4_run : box27686_20_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram3_left

private def box27686_20_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram3_left 0 0 1 7 (-161851649837043) false).map Grid.toRows)
private def box27686_20_gram4_left : Option (Grid 12) := box27686_20_gram4_leftRows.map Grid.ofRows
private theorem box27686_20_gram4_left_eq : splitChild? row27686Orientation.signs box27686_20_gram3_left 0 0 1 7 (-161851649837043) false = box27686_20_gram4_left := by decide +kernel

private def box27686_20_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram3_left 0 0 1 7 (-161851649837043) true).map Grid.toRows)
private def box27686_20_gram4_right : Option (Grid 12) := box27686_20_gram4_rightRows.map Grid.ofRows
private theorem box27686_20_gram4_right_eq : splitChild? row27686Orientation.signs box27686_20_gram3_left 0 0 1 7 (-161851649837043) true = box27686_20_gram4_right := by decide +kernel

private def box27686_20_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031))).map Grid.toRows)
private def box27686_20_gram5_run0 : Option (Grid 12) := box27686_20_gram5_run0Rows.map Grid.ofRows
private theorem box27686_20_gram5_run0_eq : (box27686_20_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031)) = box27686_20_gram5_run0 := by decide +kernel

private theorem box27686_20_gram5_run : box27686_20_gram4_left.bind (run row27686Orientation.signs 12 0x107371434371734171304397734170319740713073417031) = box27686_20_gram5_run0 :=
  box27686_20_gram5_run0_eq

def box27686_20_gram5 : Tree 12 := .close 12 0x107371434371734171304397734170319740713073417031
private theorem box27686_20_gram5_checked : box27686_20_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram5_run (by decide +kernel)

private def box27686_20_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram4_right.bind (run row27686Orientation.signs 7 0x734143919173734143a7a4719741))).map Grid.toRows)
private def box27686_20_gram6_run0 : Option (Grid 12) := box27686_20_gram6_run0Rows.map Grid.ofRows
private theorem box27686_20_gram6_run0_eq : (box27686_20_gram4_right.bind (run row27686Orientation.signs 7 0x734143919173734143a7a4719741)) = box27686_20_gram6_run0 := by decide +kernel

private theorem box27686_20_gram6_run : box27686_20_gram4_right.bind (run row27686Orientation.signs 7 0x734143919173734143a7a4719741) = box27686_20_gram6_run0 :=
  box27686_20_gram6_run0_eq

def box27686_20_gram6 : Tree 12 := .close 7 0x734143919173734143a7a4719741
private theorem box27686_20_gram6_checked : box27686_20_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram6_run (by decide +kernel)

def box27686_20_gram4 : Tree 12 := .split 0 0x0 1 7 (-161851649837043) box27686_20_gram5 box27686_20_gram6
private theorem box27686_20_gram4_checked : box27686_20_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram4_run box27686_20_gram4_left_eq box27686_20_gram4_right_eq box27686_20_gram5_checked box27686_20_gram6_checked

private theorem box27686_20_gram7_run : box27686_20_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram3_right

private def box27686_20_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram3_right 0 0 1 10 (161851649837042) false).map Grid.toRows)
private def box27686_20_gram7_left : Option (Grid 12) := box27686_20_gram7_leftRows.map Grid.ofRows
private theorem box27686_20_gram7_left_eq : splitChild? row27686Orientation.signs box27686_20_gram3_right 0 0 1 10 (161851649837042) false = box27686_20_gram7_left := by decide +kernel

private def box27686_20_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram3_right 0 0 1 10 (161851649837042) true).map Grid.toRows)
private def box27686_20_gram7_right : Option (Grid 12) := box27686_20_gram7_rightRows.map Grid.ofRows
private theorem box27686_20_gram7_right_eq : splitChild? row27686Orientation.signs box27686_20_gram3_right 0 0 1 10 (161851649837042) true = box27686_20_gram7_right := by decide +kernel

private theorem box27686_20_gram8_run : box27686_20_gram7_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram7_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram7_left

private def box27686_20_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram7_left 0 0 1 7 (-161851649837043) false).map Grid.toRows)
private def box27686_20_gram8_left : Option (Grid 12) := box27686_20_gram8_leftRows.map Grid.ofRows
private theorem box27686_20_gram8_left_eq : splitChild? row27686Orientation.signs box27686_20_gram7_left 0 0 1 7 (-161851649837043) false = box27686_20_gram8_left := by decide +kernel

private def box27686_20_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram7_left 0 0 1 7 (-161851649837043) true).map Grid.toRows)
private def box27686_20_gram8_right : Option (Grid 12) := box27686_20_gram8_rightRows.map Grid.ofRows
private theorem box27686_20_gram8_right_eq : splitChild? row27686Orientation.signs box27686_20_gram7_left 0 0 1 7 (-161851649837043) true = box27686_20_gram8_right := by decide +kernel

private def box27686_20_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram8_left.bind (run row27686Orientation.signs 12 0x7431437071304397734170319740713043a7a47173417031))).map Grid.toRows)
private def box27686_20_gram9_run0 : Option (Grid 12) := box27686_20_gram9_run0Rows.map Grid.ofRows
private theorem box27686_20_gram9_run0_eq : (box27686_20_gram8_left.bind (run row27686Orientation.signs 12 0x7431437071304397734170319740713043a7a47173417031)) = box27686_20_gram9_run0 := by decide +kernel

private theorem box27686_20_gram9_run : box27686_20_gram8_left.bind (run row27686Orientation.signs 12 0x7431437071304397734170319740713043a7a47173417031) = box27686_20_gram9_run0 :=
  box27686_20_gram9_run0_eq

def box27686_20_gram9 : Tree 12 := .close 12 0x7431437071304397734170319740713043a7a47173417031
private theorem box27686_20_gram9_checked : box27686_20_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram8_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram9_run (by decide +kernel)

private def box27686_20_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram8_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341))).map Grid.toRows)
private def box27686_20_gram10_run0 : Option (Grid 12) := box27686_20_gram10_run0Rows.map Grid.ofRows
private theorem box27686_20_gram10_run0_eq : (box27686_20_gram8_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341)) = box27686_20_gram10_run0 := by decide +kernel

private theorem box27686_20_gram10_run : box27686_20_gram8_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341) = box27686_20_gram10_run0 :=
  box27686_20_gram10_run0_eq

def box27686_20_gram10 : Tree 12 := .close 6 0x7341437575a154a1a4717341
private theorem box27686_20_gram10_checked : box27686_20_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram8_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram10_run (by decide +kernel)

def box27686_20_gram8 : Tree 12 := .split 0 0x0 1 7 (-161851649837043) box27686_20_gram9 box27686_20_gram10
private theorem box27686_20_gram8_checked : box27686_20_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram7_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram8_run box27686_20_gram8_left_eq box27686_20_gram8_right_eq box27686_20_gram9_checked box27686_20_gram10_checked

private def box27686_20_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram7_right.bind (run row27686Orientation.signs 8 0xa041a470a0737341a031703171a3a351))).map Grid.toRows)
private def box27686_20_gram11_run0 : Option (Grid 12) := box27686_20_gram11_run0Rows.map Grid.ofRows
private theorem box27686_20_gram11_run0_eq : (box27686_20_gram7_right.bind (run row27686Orientation.signs 8 0xa041a470a0737341a031703171a3a351)) = box27686_20_gram11_run0 := by decide +kernel

private theorem box27686_20_gram11_run : box27686_20_gram7_right.bind (run row27686Orientation.signs 8 0xa041a470a0737341a031703171a3a351) = box27686_20_gram11_run0 :=
  box27686_20_gram11_run0_eq

def box27686_20_gram11 : Tree 12 := .close 8 0xa041a470a0737341a031703171a3a351
private theorem box27686_20_gram11_checked : box27686_20_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram7_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram11_run (by decide +kernel)

def box27686_20_gram7 : Tree 12 := .split 0 0x0 1 10 (161851649837042) box27686_20_gram8 box27686_20_gram11
private theorem box27686_20_gram7_checked : box27686_20_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram7_run box27686_20_gram7_left_eq box27686_20_gram7_right_eq box27686_20_gram8_checked box27686_20_gram11_checked

def box27686_20_gram3 : Tree 12 := .split 1 0x9174 1 10 (116036339512778) box27686_20_gram4 box27686_20_gram7
private theorem box27686_20_gram3_checked : box27686_20_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram3_run box27686_20_gram3_left_eq box27686_20_gram3_right_eq box27686_20_gram4_checked box27686_20_gram7_checked

private theorem box27686_20_gram12_run : box27686_20_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram2_right

private def box27686_20_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram2_right 0 0 1 10 (116036339512778) false).map Grid.toRows)
private def box27686_20_gram12_left : Option (Grid 12) := box27686_20_gram12_leftRows.map Grid.ofRows
private theorem box27686_20_gram12_left_eq : splitChild? row27686Orientation.signs box27686_20_gram2_right 0 0 1 10 (116036339512778) false = box27686_20_gram12_left := by decide +kernel

private def box27686_20_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram2_right 0 0 1 10 (116036339512778) true).map Grid.toRows)
private def box27686_20_gram12_right : Option (Grid 12) := box27686_20_gram12_rightRows.map Grid.ofRows
private theorem box27686_20_gram12_right_eq : splitChild? row27686Orientation.signs box27686_20_gram2_right 0 0 1 10 (116036339512778) true = box27686_20_gram12_right := by decide +kernel

private theorem box27686_20_gram13_run : box27686_20_gram12_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram12_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram12_left

private def box27686_20_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram12_left 0 0 1 7 (-70221029188515) false).map Grid.toRows)
private def box27686_20_gram13_left : Option (Grid 12) := box27686_20_gram13_leftRows.map Grid.ofRows
private theorem box27686_20_gram13_left_eq : splitChild? row27686Orientation.signs box27686_20_gram12_left 0 0 1 7 (-70221029188515) false = box27686_20_gram13_left := by decide +kernel

private def box27686_20_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram12_left 0 0 1 7 (-70221029188515) true).map Grid.toRows)
private def box27686_20_gram13_right : Option (Grid 12) := box27686_20_gram13_rightRows.map Grid.ofRows
private theorem box27686_20_gram13_right_eq : splitChild? row27686Orientation.signs box27686_20_gram12_left 0 0 1 7 (-70221029188515) true = box27686_20_gram13_right := by decide +kernel

private def box27686_20_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram13_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_20_gram14_run0 : Option (Grid 12) := box27686_20_gram14_run0Rows.map Grid.ofRows
private theorem box27686_20_gram14_run0_eq : (box27686_20_gram13_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_20_gram14_run0 := by decide +kernel

private theorem box27686_20_gram14_run : box27686_20_gram13_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_20_gram14_run0 :=
  box27686_20_gram14_run0_eq

private def box27686_20_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram14_run0 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram14_left : Option (Grid 12) := box27686_20_gram14_leftRows.map Grid.ofRows
private theorem box27686_20_gram14_left_eq : splitChild? row27686Orientation.signs box27686_20_gram14_run0 0 0 1 10 (70221029188514) false = box27686_20_gram14_left := by decide +kernel

private def box27686_20_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram14_run0 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram14_right : Option (Grid 12) := box27686_20_gram14_rightRows.map Grid.ofRows
private theorem box27686_20_gram14_right_eq : splitChild? row27686Orientation.signs box27686_20_gram14_run0 0 0 1 10 (70221029188514) true = box27686_20_gram14_right := by decide +kernel

private def box27686_20_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram14_left.bind (run row27686Orientation.signs 8 0x73207094974197319173734143a7a471))).map Grid.toRows)
private def box27686_20_gram15_run0 : Option (Grid 12) := box27686_20_gram15_run0Rows.map Grid.ofRows
private theorem box27686_20_gram15_run0_eq : (box27686_20_gram14_left.bind (run row27686Orientation.signs 8 0x73207094974197319173734143a7a471)) = box27686_20_gram15_run0 := by decide +kernel

private theorem box27686_20_gram15_run : box27686_20_gram14_left.bind (run row27686Orientation.signs 8 0x73207094974197319173734143a7a471) = box27686_20_gram15_run0 :=
  box27686_20_gram15_run0_eq

def box27686_20_gram15 : Tree 12 := .close 8 0x73207094974197319173734143a7a471
private theorem box27686_20_gram15_checked : box27686_20_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram14_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram15_run (by decide +kernel)

private def box27686_20_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram14_right.bind (run row27686Orientation.signs 7 0x734143919173734143a7a471a371))).map Grid.toRows)
private def box27686_20_gram16_run0 : Option (Grid 12) := box27686_20_gram16_run0Rows.map Grid.ofRows
private theorem box27686_20_gram16_run0_eq : (box27686_20_gram14_right.bind (run row27686Orientation.signs 7 0x734143919173734143a7a471a371)) = box27686_20_gram16_run0 := by decide +kernel

private theorem box27686_20_gram16_run : box27686_20_gram14_right.bind (run row27686Orientation.signs 7 0x734143919173734143a7a471a371) = box27686_20_gram16_run0 :=
  box27686_20_gram16_run0_eq

def box27686_20_gram16 : Tree 12 := .close 7 0x734143919173734143a7a471a371
private theorem box27686_20_gram16_checked : box27686_20_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram14_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram16_run (by decide +kernel)

def box27686_20_gram14 : Tree 12 := .split 1 0x7341 1 10 (70221029188514) box27686_20_gram15 box27686_20_gram16
private theorem box27686_20_gram14_checked : box27686_20_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram13_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram14_run box27686_20_gram14_left_eq box27686_20_gram14_right_eq box27686_20_gram15_checked box27686_20_gram16_checked

private def box27686_20_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram13_right.bind (run row27686Orientation.signs 2 0x43717341))).map Grid.toRows)
private def box27686_20_gram17_run0 : Option (Grid 12) := box27686_20_gram17_run0Rows.map Grid.ofRows
private theorem box27686_20_gram17_run0_eq : (box27686_20_gram13_right.bind (run row27686Orientation.signs 2 0x43717341)) = box27686_20_gram17_run0 := by decide +kernel

private theorem box27686_20_gram17_run : box27686_20_gram13_right.bind (run row27686Orientation.signs 2 0x43717341) = box27686_20_gram17_run0 :=
  box27686_20_gram17_run0_eq

private def box27686_20_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram17_run0 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram17_left : Option (Grid 12) := box27686_20_gram17_leftRows.map Grid.ofRows
private theorem box27686_20_gram17_left_eq : splitChild? row27686Orientation.signs box27686_20_gram17_run0 0 0 1 10 (70221029188514) false = box27686_20_gram17_left := by decide +kernel

private def box27686_20_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram17_run0 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram17_right : Option (Grid 12) := box27686_20_gram17_rightRows.map Grid.ofRows
private theorem box27686_20_gram17_right_eq : splitChild? row27686Orientation.signs box27686_20_gram17_run0 0 0 1 10 (70221029188514) true = box27686_20_gram17_right := by decide +kernel

private def box27686_20_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram17_left.bind (run row27686Orientation.signs 32 0x3271734121a771322130321021a7a25353212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a12130321021a7a25321303210213032102130321021a7a371))).map Grid.toRows)
private def box27686_20_gram18_run0 : Option (Grid 12) := box27686_20_gram18_run0Rows.map Grid.ofRows
private theorem box27686_20_gram18_run0_eq : (box27686_20_gram17_left.bind (run row27686Orientation.signs 32 0x3271734121a771322130321021a7a25353212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a12130321021a7a25321303210213032102130321021a7a371)) = box27686_20_gram18_run0 := by decide +kernel

private def box27686_20_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram18_run0.bind (run row27686Orientation.signs 12 0x3271734121a771322130321021a7a25353212130321021a7))).map Grid.toRows)
private def box27686_20_gram18_run32 : Option (Grid 12) := box27686_20_gram18_run32Rows.map Grid.ofRows
private theorem box27686_20_gram18_run32_eq : (box27686_20_gram18_run0.bind (run row27686Orientation.signs 12 0x3271734121a771322130321021a7a25353212130321021a7)) = box27686_20_gram18_run32 := by decide +kernel

private theorem box27686_20_gram18_run : box27686_20_gram17_left.bind (run row27686Orientation.signs 44 0x3271734121a771322130321021a7a25353212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a12130321021a7a25321303210213032102130321021a7a371) = box27686_20_gram18_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x3271734121a771322130321021a7a25353212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a12130321021a7a25321303210213032102130321021a7a371 box27686_20_gram18_run0_eq (box27686_20_gram18_run32_eq)

def box27686_20_gram18 : Tree 12 := .close 44 0x3271734121a771322130321021a7a25353212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a153212130321021a7a25352a12130321021a7a25321303210213032102130321021a7a371
private theorem box27686_20_gram18_checked : box27686_20_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram17_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram18_run (by decide +kernel)

private theorem box27686_20_gram19_run : box27686_20_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram17_right

private def box27686_20_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram17_right 0 0 3 7 (-101636911807460) false).map Grid.toRows)
private def box27686_20_gram19_left : Option (Grid 12) := box27686_20_gram19_leftRows.map Grid.ofRows
private theorem box27686_20_gram19_left_eq : splitChild? row27686Orientation.signs box27686_20_gram17_right 0 0 3 7 (-101636911807460) false = box27686_20_gram19_left := by decide +kernel

private def box27686_20_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram17_right 0 0 3 7 (-101636911807460) true).map Grid.toRows)
private def box27686_20_gram19_right : Option (Grid 12) := box27686_20_gram19_rightRows.map Grid.ofRows
private theorem box27686_20_gram19_right_eq : splitChild? row27686Orientation.signs box27686_20_gram17_right 0 0 3 7 (-101636911807460) true = box27686_20_gram19_right := by decide +kernel

private def box27686_20_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram19_left.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_20_gram20_run0 : Option (Grid 12) := box27686_20_gram20_run0Rows.map Grid.ofRows
private theorem box27686_20_gram20_run0_eq : (box27686_20_gram19_left.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_20_gram20_run0 := by decide +kernel

private theorem box27686_20_gram20_run : box27686_20_gram19_left.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_20_gram20_run0 :=
  box27686_20_gram20_run0_eq

def box27686_20_gram20 : Tree 12 := .close 2 0x734171a3
private theorem box27686_20_gram20_checked : box27686_20_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram20_run (by decide +kernel)

private def box27686_20_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram19_right.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
private def box27686_20_gram21_run0 : Option (Grid 12) := box27686_20_gram21_run0Rows.map Grid.ofRows
private theorem box27686_20_gram21_run0_eq : (box27686_20_gram19_right.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_20_gram21_run0 := by decide +kernel

private theorem box27686_20_gram21_run : box27686_20_gram19_right.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_20_gram21_run0 :=
  box27686_20_gram21_run0_eq

private def box27686_20_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram21_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram21_left : Option (Grid 12) := box27686_20_gram21_leftRows.map Grid.ofRows
private theorem box27686_20_gram21_left_eq : splitChild? row27686Orientation.signs box27686_20_gram21_run0 0 0 1 10 (93128684350646) false = box27686_20_gram21_left := by decide +kernel

private def box27686_20_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram21_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram21_right : Option (Grid 12) := box27686_20_gram21_rightRows.map Grid.ofRows
private theorem box27686_20_gram21_right_eq : splitChild? row27686Orientation.signs box27686_20_gram21_run0 0 0 1 10 (93128684350646) true = box27686_20_gram21_right := by decide +kernel

private def box27686_20_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram21_left.bind (run row27686Orientation.signs 14 0x7341732121307120321021737132703270312130321021a771a3a371))).map Grid.toRows)
private def box27686_20_gram22_run0 : Option (Grid 12) := box27686_20_gram22_run0Rows.map Grid.ofRows
private theorem box27686_20_gram22_run0_eq : (box27686_20_gram21_left.bind (run row27686Orientation.signs 14 0x7341732121307120321021737132703270312130321021a771a3a371)) = box27686_20_gram22_run0 := by decide +kernel

private theorem box27686_20_gram22_run : box27686_20_gram21_left.bind (run row27686Orientation.signs 14 0x7341732121307120321021737132703270312130321021a771a3a371) = box27686_20_gram22_run0 :=
  box27686_20_gram22_run0_eq

def box27686_20_gram22 : Tree 12 := .close 14 0x7341732121307120321021737132703270312130321021a771a3a371
private theorem box27686_20_gram22_checked : box27686_20_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram21_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram22_run (by decide +kernel)

private def box27686_20_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram21_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_20_gram23_run0 : Option (Grid 12) := box27686_20_gram23_run0Rows.map Grid.ofRows
private theorem box27686_20_gram23_run0_eq : (box27686_20_gram21_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_20_gram23_run0 := by decide +kernel

private theorem box27686_20_gram23_run : box27686_20_gram21_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_20_gram23_run0 :=
  box27686_20_gram23_run0_eq

def box27686_20_gram23 : Tree 12 := .close 2 0x734171a3
private theorem box27686_20_gram23_checked : box27686_20_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram21_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram23_run (by decide +kernel)

def box27686_20_gram21 : Tree 12 := .split 3 0x213032707031 1 10 (93128684350646) box27686_20_gram22 box27686_20_gram23
private theorem box27686_20_gram21_checked : box27686_20_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram21_run box27686_20_gram21_left_eq box27686_20_gram21_right_eq box27686_20_gram22_checked box27686_20_gram23_checked

def box27686_20_gram19 : Tree 12 := .split 0 0x0 3 7 (-101636911807460) box27686_20_gram20 box27686_20_gram21
private theorem box27686_20_gram19_checked : box27686_20_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram19_run box27686_20_gram19_left_eq box27686_20_gram19_right_eq box27686_20_gram20_checked box27686_20_gram21_checked

def box27686_20_gram17 : Tree 12 := .split 2 0x43717341 1 10 (70221029188514) box27686_20_gram18 box27686_20_gram19
private theorem box27686_20_gram17_checked : box27686_20_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram13_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram17_run box27686_20_gram17_left_eq box27686_20_gram17_right_eq box27686_20_gram18_checked box27686_20_gram19_checked

def box27686_20_gram13 : Tree 12 := .split 0 0x0 1 7 (-70221029188515) box27686_20_gram14 box27686_20_gram17
private theorem box27686_20_gram13_checked : box27686_20_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram12_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram13_run box27686_20_gram13_left_eq box27686_20_gram13_right_eq box27686_20_gram14_checked box27686_20_gram17_checked

private def box27686_20_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3))).map Grid.toRows)
private def box27686_20_gram24_run0 : Option (Grid 12) := box27686_20_gram24_run0Rows.map Grid.ofRows
private theorem box27686_20_gram24_run0_eq : (box27686_20_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3)) = box27686_20_gram24_run0 := by decide +kernel

private theorem box27686_20_gram24_run : box27686_20_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3) = box27686_20_gram24_run0 :=
  box27686_20_gram24_run0_eq

def box27686_20_gram24 : Tree 12 := .close 5 0x917391434371734171a3
private theorem box27686_20_gram24_checked : box27686_20_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram24_run (by decide +kernel)

def box27686_20_gram12 : Tree 12 := .split 0 0x0 1 10 (116036339512778) box27686_20_gram13 box27686_20_gram24
private theorem box27686_20_gram12_checked : box27686_20_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram12_run box27686_20_gram12_left_eq box27686_20_gram12_right_eq box27686_20_gram13_checked box27686_20_gram24_checked

def box27686_20_gram2 : Tree 12 := .split 1 0xa273 1 7 (-116036339512779) box27686_20_gram3 box27686_20_gram12
theorem box27686_20_gram2_checked : box27686_20_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram2_run box27686_20_gram2_left_eq box27686_20_gram2_right_eq box27686_20_gram3_checked box27686_20_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
