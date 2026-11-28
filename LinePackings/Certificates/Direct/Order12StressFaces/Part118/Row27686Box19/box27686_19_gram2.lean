module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_19_gram2_run0 : Option (Grid 12) := box27686_19_gram2_run0Rows.map Grid.ofRows
private theorem box27686_19_gram2_run0_eq : (box27686_19_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_19_gram2_run0 := by decide +kernel

private theorem box27686_19_gram2_run : box27686_19_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_19_gram2_run0 :=
  box27686_19_gram2_run0_eq

private def box27686_19_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram2_run0 0 0 1 7 (-115671781314305) false).map Grid.toRows)
private def box27686_19_gram2_left : Option (Grid 12) := box27686_19_gram2_leftRows.map Grid.ofRows
private theorem box27686_19_gram2_left_eq : splitChild? row27686Orientation.signs box27686_19_gram2_run0 0 0 1 7 (-115671781314305) false = box27686_19_gram2_left := by decide +kernel

private def box27686_19_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram2_run0 0 0 1 7 (-115671781314305) true).map Grid.toRows)
private def box27686_19_gram2_right : Option (Grid 12) := box27686_19_gram2_rightRows.map Grid.ofRows
private theorem box27686_19_gram2_right_eq : splitChild? row27686Orientation.signs box27686_19_gram2_run0 0 0 1 7 (-115671781314305) true = box27686_19_gram2_right := by decide +kernel

private def box27686_19_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram2_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_19_gram3_run0 : Option (Grid 12) := box27686_19_gram3_run0Rows.map Grid.ofRows
private theorem box27686_19_gram3_run0_eq : (box27686_19_gram2_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_19_gram3_run0 := by decide +kernel

private theorem box27686_19_gram3_run : box27686_19_gram2_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_19_gram3_run0 :=
  box27686_19_gram3_run0_eq

private def box27686_19_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram3_run0 0 0 1 10 (115671781314304) false).map Grid.toRows)
private def box27686_19_gram3_left : Option (Grid 12) := box27686_19_gram3_leftRows.map Grid.ofRows
private theorem box27686_19_gram3_left_eq : splitChild? row27686Orientation.signs box27686_19_gram3_run0 0 0 1 10 (115671781314304) false = box27686_19_gram3_left := by decide +kernel

private def box27686_19_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram3_run0 0 0 1 10 (115671781314304) true).map Grid.toRows)
private def box27686_19_gram3_right : Option (Grid 12) := box27686_19_gram3_rightRows.map Grid.ofRows
private theorem box27686_19_gram3_right_eq : splitChild? row27686Orientation.signs box27686_19_gram3_run0 0 0 1 10 (115671781314304) true = box27686_19_gram3_right := by decide +kernel

private theorem box27686_19_gram4_run : box27686_19_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram3_left

private def box27686_19_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram3_left 0 0 1 7 (-161577011761073) false).map Grid.toRows)
private def box27686_19_gram4_left : Option (Grid 12) := box27686_19_gram4_leftRows.map Grid.ofRows
private theorem box27686_19_gram4_left_eq : splitChild? row27686Orientation.signs box27686_19_gram3_left 0 0 1 7 (-161577011761073) false = box27686_19_gram4_left := by decide +kernel

private def box27686_19_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram3_left 0 0 1 7 (-161577011761073) true).map Grid.toRows)
private def box27686_19_gram4_right : Option (Grid 12) := box27686_19_gram4_rightRows.map Grid.ofRows
private theorem box27686_19_gram4_right_eq : splitChild? row27686Orientation.signs box27686_19_gram3_left 0 0 1 7 (-161577011761073) true = box27686_19_gram4_right := by decide +kernel

private def box27686_19_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram4_left.bind (run row27686Orientation.signs 11 0x10737143437173417130439773419740713073417031))).map Grid.toRows)
private def box27686_19_gram5_run0 : Option (Grid 12) := box27686_19_gram5_run0Rows.map Grid.ofRows
private theorem box27686_19_gram5_run0_eq : (box27686_19_gram4_left.bind (run row27686Orientation.signs 11 0x10737143437173417130439773419740713073417031)) = box27686_19_gram5_run0 := by decide +kernel

private theorem box27686_19_gram5_run : box27686_19_gram4_left.bind (run row27686Orientation.signs 11 0x10737143437173417130439773419740713073417031) = box27686_19_gram5_run0 :=
  box27686_19_gram5_run0_eq

def box27686_19_gram5 : Tree 12 := .close 11 0x10737143437173417130439773419740713073417031
private theorem box27686_19_gram5_checked : box27686_19_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram5_run (by decide +kernel)

private def box27686_19_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram4_right.bind (run row27686Orientation.signs 9 0x739443919740974197319173974173417031))).map Grid.toRows)
private def box27686_19_gram6_run0 : Option (Grid 12) := box27686_19_gram6_run0Rows.map Grid.ofRows
private theorem box27686_19_gram6_run0_eq : (box27686_19_gram4_right.bind (run row27686Orientation.signs 9 0x739443919740974197319173974173417031)) = box27686_19_gram6_run0 := by decide +kernel

private theorem box27686_19_gram6_run : box27686_19_gram4_right.bind (run row27686Orientation.signs 9 0x739443919740974197319173974173417031) = box27686_19_gram6_run0 :=
  box27686_19_gram6_run0_eq

def box27686_19_gram6 : Tree 12 := .close 9 0x739443919740974197319173974173417031
private theorem box27686_19_gram6_checked : box27686_19_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram6_run (by decide +kernel)

def box27686_19_gram4 : Tree 12 := .split 0 0x0 1 7 (-161577011761073) box27686_19_gram5 box27686_19_gram6
private theorem box27686_19_gram4_checked : box27686_19_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram4_run box27686_19_gram4_left_eq box27686_19_gram4_right_eq box27686_19_gram5_checked box27686_19_gram6_checked

private theorem box27686_19_gram7_run : box27686_19_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram3_right

private def box27686_19_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram3_right 0 0 1 10 (161577011761072) false).map Grid.toRows)
private def box27686_19_gram7_left : Option (Grid 12) := box27686_19_gram7_leftRows.map Grid.ofRows
private theorem box27686_19_gram7_left_eq : splitChild? row27686Orientation.signs box27686_19_gram3_right 0 0 1 10 (161577011761072) false = box27686_19_gram7_left := by decide +kernel

private def box27686_19_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram3_right 0 0 1 10 (161577011761072) true).map Grid.toRows)
private def box27686_19_gram7_right : Option (Grid 12) := box27686_19_gram7_rightRows.map Grid.ofRows
private theorem box27686_19_gram7_right_eq : splitChild? row27686Orientation.signs box27686_19_gram3_right 0 0 1 10 (161577011761072) true = box27686_19_gram7_right := by decide +kernel

private theorem box27686_19_gram8_run : box27686_19_gram7_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram7_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram7_left

private def box27686_19_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram7_left 0 0 1 7 (-161577011761073) false).map Grid.toRows)
private def box27686_19_gram8_left : Option (Grid 12) := box27686_19_gram8_leftRows.map Grid.ofRows
private theorem box27686_19_gram8_left_eq : splitChild? row27686Orientation.signs box27686_19_gram7_left 0 0 1 7 (-161577011761073) false = box27686_19_gram8_left := by decide +kernel

private def box27686_19_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram7_left 0 0 1 7 (-161577011761073) true).map Grid.toRows)
private def box27686_19_gram8_right : Option (Grid 12) := box27686_19_gram8_rightRows.map Grid.ofRows
private theorem box27686_19_gram8_right_eq : splitChild? row27686Orientation.signs box27686_19_gram7_left 0 0 1 7 (-161577011761073) true = box27686_19_gram8_right := by decide +kernel

private def box27686_19_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram8_left.bind (run row27686Orientation.signs 12 0x7431437071304397734170319740713043a7a47173417031))).map Grid.toRows)
private def box27686_19_gram9_run0 : Option (Grid 12) := box27686_19_gram9_run0Rows.map Grid.ofRows
private theorem box27686_19_gram9_run0_eq : (box27686_19_gram8_left.bind (run row27686Orientation.signs 12 0x7431437071304397734170319740713043a7a47173417031)) = box27686_19_gram9_run0 := by decide +kernel

private theorem box27686_19_gram9_run : box27686_19_gram8_left.bind (run row27686Orientation.signs 12 0x7431437071304397734170319740713043a7a47173417031) = box27686_19_gram9_run0 :=
  box27686_19_gram9_run0_eq

def box27686_19_gram9 : Tree 12 := .close 12 0x7431437071304397734170319740713043a7a47173417031
private theorem box27686_19_gram9_checked : box27686_19_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram8_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram9_run (by decide +kernel)

private def box27686_19_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram8_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341))).map Grid.toRows)
private def box27686_19_gram10_run0 : Option (Grid 12) := box27686_19_gram10_run0Rows.map Grid.ofRows
private theorem box27686_19_gram10_run0_eq : (box27686_19_gram8_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341)) = box27686_19_gram10_run0 := by decide +kernel

private theorem box27686_19_gram10_run : box27686_19_gram8_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341) = box27686_19_gram10_run0 :=
  box27686_19_gram10_run0_eq

def box27686_19_gram10 : Tree 12 := .close 6 0x7341437575a154a1a4717341
private theorem box27686_19_gram10_checked : box27686_19_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram8_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram10_run (by decide +kernel)

def box27686_19_gram8 : Tree 12 := .split 0 0x0 1 7 (-161577011761073) box27686_19_gram9 box27686_19_gram10
private theorem box27686_19_gram8_checked : box27686_19_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram7_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram8_run box27686_19_gram8_left_eq box27686_19_gram8_right_eq box27686_19_gram9_checked box27686_19_gram10_checked

private def box27686_19_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram7_right.bind (run row27686Orientation.signs 15 0x4073704340a14371734143a0a470a1307130a0737341a031703171a3a351))).map Grid.toRows)
private def box27686_19_gram11_run0 : Option (Grid 12) := box27686_19_gram11_run0Rows.map Grid.ofRows
private theorem box27686_19_gram11_run0_eq : (box27686_19_gram7_right.bind (run row27686Orientation.signs 15 0x4073704340a14371734143a0a470a1307130a0737341a031703171a3a351)) = box27686_19_gram11_run0 := by decide +kernel

private theorem box27686_19_gram11_run : box27686_19_gram7_right.bind (run row27686Orientation.signs 15 0x4073704340a14371734143a0a470a1307130a0737341a031703171a3a351) = box27686_19_gram11_run0 :=
  box27686_19_gram11_run0_eq

def box27686_19_gram11 : Tree 12 := .close 15 0x4073704340a14371734143a0a470a1307130a0737341a031703171a3a351
private theorem box27686_19_gram11_checked : box27686_19_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram7_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram11_run (by decide +kernel)

def box27686_19_gram7 : Tree 12 := .split 0 0x0 1 10 (161577011761072) box27686_19_gram8 box27686_19_gram11
private theorem box27686_19_gram7_checked : box27686_19_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram7_run box27686_19_gram7_left_eq box27686_19_gram7_right_eq box27686_19_gram8_checked box27686_19_gram11_checked

def box27686_19_gram3 : Tree 12 := .split 1 0x9174 1 10 (115671781314304) box27686_19_gram4 box27686_19_gram7
private theorem box27686_19_gram3_checked : box27686_19_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram3_run box27686_19_gram3_left_eq box27686_19_gram3_right_eq box27686_19_gram4_checked box27686_19_gram7_checked

private theorem box27686_19_gram12_run : box27686_19_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram2_right

private def box27686_19_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram2_right 0 0 1 10 (115671781314304) false).map Grid.toRows)
private def box27686_19_gram12_left : Option (Grid 12) := box27686_19_gram12_leftRows.map Grid.ofRows
private theorem box27686_19_gram12_left_eq : splitChild? row27686Orientation.signs box27686_19_gram2_right 0 0 1 10 (115671781314304) false = box27686_19_gram12_left := by decide +kernel

private def box27686_19_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram2_right 0 0 1 10 (115671781314304) true).map Grid.toRows)
private def box27686_19_gram12_right : Option (Grid 12) := box27686_19_gram12_rightRows.map Grid.ofRows
private theorem box27686_19_gram12_right_eq : splitChild? row27686Orientation.signs box27686_19_gram2_right 0 0 1 10 (115671781314304) true = box27686_19_gram12_right := by decide +kernel

private theorem box27686_19_gram13_run : box27686_19_gram12_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram12_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram12_left

private def box27686_19_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram12_left 0 0 1 7 (-69766550867537) false).map Grid.toRows)
private def box27686_19_gram13_left : Option (Grid 12) := box27686_19_gram13_leftRows.map Grid.ofRows
private theorem box27686_19_gram13_left_eq : splitChild? row27686Orientation.signs box27686_19_gram12_left 0 0 1 7 (-69766550867537) false = box27686_19_gram13_left := by decide +kernel

private def box27686_19_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram12_left 0 0 1 7 (-69766550867537) true).map Grid.toRows)
private def box27686_19_gram13_right : Option (Grid 12) := box27686_19_gram13_rightRows.map Grid.ofRows
private theorem box27686_19_gram13_right_eq : splitChild? row27686Orientation.signs box27686_19_gram12_left 0 0 1 7 (-69766550867537) true = box27686_19_gram13_right := by decide +kernel

private def box27686_19_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram13_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_19_gram14_run0 : Option (Grid 12) := box27686_19_gram14_run0Rows.map Grid.ofRows
private theorem box27686_19_gram14_run0_eq : (box27686_19_gram13_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_19_gram14_run0 := by decide +kernel

private theorem box27686_19_gram14_run : box27686_19_gram13_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_19_gram14_run0 :=
  box27686_19_gram14_run0_eq

private def box27686_19_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram14_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram14_left : Option (Grid 12) := box27686_19_gram14_leftRows.map Grid.ofRows
private theorem box27686_19_gram14_left_eq : splitChild? row27686Orientation.signs box27686_19_gram14_run0 0 0 1 10 (69766550867536) false = box27686_19_gram14_left := by decide +kernel

private def box27686_19_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram14_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram14_right : Option (Grid 12) := box27686_19_gram14_rightRows.map Grid.ofRows
private theorem box27686_19_gram14_right_eq : splitChild? row27686Orientation.signs box27686_19_gram14_run0 0 0 1 10 (69766550867536) true = box27686_19_gram14_right := by decide +kernel

private def box27686_19_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram14_left.bind (run row27686Orientation.signs 3 0x734143a7a471))).map Grid.toRows)
private def box27686_19_gram15_run0 : Option (Grid 12) := box27686_19_gram15_run0Rows.map Grid.ofRows
private theorem box27686_19_gram15_run0_eq : (box27686_19_gram14_left.bind (run row27686Orientation.signs 3 0x734143a7a471)) = box27686_19_gram15_run0 := by decide +kernel

private theorem box27686_19_gram15_run : box27686_19_gram14_left.bind (run row27686Orientation.signs 3 0x734143a7a471) = box27686_19_gram15_run0 :=
  box27686_19_gram15_run0_eq

def box27686_19_gram15 : Tree 12 := .close 3 0x734143a7a471
private theorem box27686_19_gram15_checked : box27686_19_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram14_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram15_run (by decide +kernel)

private def box27686_19_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram14_right.bind (run row27686Orientation.signs 8 0x73414375734143a775a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram16_run0 : Option (Grid 12) := box27686_19_gram16_run0Rows.map Grid.ofRows
private theorem box27686_19_gram16_run0_eq : (box27686_19_gram14_right.bind (run row27686Orientation.signs 8 0x73414375734143a775a154a1a471a371)) = box27686_19_gram16_run0 := by decide +kernel

private theorem box27686_19_gram16_run : box27686_19_gram14_right.bind (run row27686Orientation.signs 8 0x73414375734143a775a154a1a471a371) = box27686_19_gram16_run0 :=
  box27686_19_gram16_run0_eq

def box27686_19_gram16 : Tree 12 := .close 8 0x73414375734143a775a154a1a471a371
private theorem box27686_19_gram16_checked : box27686_19_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram14_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram16_run (by decide +kernel)

def box27686_19_gram14 : Tree 12 := .split 1 0x7341 1 10 (69766550867536) box27686_19_gram15 box27686_19_gram16
private theorem box27686_19_gram14_checked : box27686_19_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram13_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram14_run box27686_19_gram14_left_eq box27686_19_gram14_right_eq box27686_19_gram15_checked box27686_19_gram16_checked

private def box27686_19_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram13_right.bind (run row27686Orientation.signs 3 0x213043717341))).map Grid.toRows)
private def box27686_19_gram17_run0 : Option (Grid 12) := box27686_19_gram17_run0Rows.map Grid.ofRows
private theorem box27686_19_gram17_run0_eq : (box27686_19_gram13_right.bind (run row27686Orientation.signs 3 0x213043717341)) = box27686_19_gram17_run0 := by decide +kernel

private theorem box27686_19_gram17_run : box27686_19_gram13_right.bind (run row27686Orientation.signs 3 0x213043717341) = box27686_19_gram17_run0 :=
  box27686_19_gram17_run0_eq

private def box27686_19_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram17_run0 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram17_left : Option (Grid 12) := box27686_19_gram17_leftRows.map Grid.ofRows
private theorem box27686_19_gram17_left_eq : splitChild? row27686Orientation.signs box27686_19_gram17_run0 0 0 1 10 (69766550867536) false = box27686_19_gram17_left := by decide +kernel

private def box27686_19_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram17_run0 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram17_right : Option (Grid 12) := box27686_19_gram17_rightRows.map Grid.ofRows
private theorem box27686_19_gram17_right_eq : splitChild? row27686Orientation.signs box27686_19_gram17_run0 0 0 1 10 (69766550867536) true = box27686_19_gram17_right := by decide +kernel

private def box27686_19_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram17_left.bind (run row27686Orientation.signs 18 0x73417321321021a77132321021a7a2532130321021a7a253213032102130321021a7a371))).map Grid.toRows)
private def box27686_19_gram18_run0 : Option (Grid 12) := box27686_19_gram18_run0Rows.map Grid.ofRows
private theorem box27686_19_gram18_run0_eq : (box27686_19_gram17_left.bind (run row27686Orientation.signs 18 0x73417321321021a77132321021a7a2532130321021a7a253213032102130321021a7a371)) = box27686_19_gram18_run0 := by decide +kernel

private theorem box27686_19_gram18_run : box27686_19_gram17_left.bind (run row27686Orientation.signs 18 0x73417321321021a77132321021a7a2532130321021a7a253213032102130321021a7a371) = box27686_19_gram18_run0 :=
  box27686_19_gram18_run0_eq

def box27686_19_gram18 : Tree 12 := .close 18 0x73417321321021a77132321021a7a2532130321021a7a253213032102130321021a7a371
private theorem box27686_19_gram18_checked : box27686_19_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram17_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram18_run (by decide +kernel)

private def box27686_19_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram17_right.bind (run row27686Orientation.signs 6 0x213032102130321021a773a1))).map Grid.toRows)
private def box27686_19_gram19_run0 : Option (Grid 12) := box27686_19_gram19_run0Rows.map Grid.ofRows
private theorem box27686_19_gram19_run0_eq : (box27686_19_gram17_right.bind (run row27686Orientation.signs 6 0x213032102130321021a773a1)) = box27686_19_gram19_run0 := by decide +kernel

private theorem box27686_19_gram19_run : box27686_19_gram17_right.bind (run row27686Orientation.signs 6 0x213032102130321021a773a1) = box27686_19_gram19_run0 :=
  box27686_19_gram19_run0_eq

private def box27686_19_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram19_run0 0 0 3 7 (-102383861465792) false).map Grid.toRows)
private def box27686_19_gram19_left : Option (Grid 12) := box27686_19_gram19_leftRows.map Grid.ofRows
private theorem box27686_19_gram19_left_eq : splitChild? row27686Orientation.signs box27686_19_gram19_run0 0 0 3 7 (-102383861465792) false = box27686_19_gram19_left := by decide +kernel

private def box27686_19_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram19_run0 0 0 3 7 (-102383861465792) true).map Grid.toRows)
private def box27686_19_gram19_right : Option (Grid 12) := box27686_19_gram19_rightRows.map Grid.ofRows
private theorem box27686_19_gram19_right_eq : splitChild? row27686Orientation.signs box27686_19_gram19_run0 0 0 3 7 (-102383861465792) true = box27686_19_gram19_right := by decide +kernel

private def box27686_19_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram19_left.bind (run row27686Orientation.signs 10 0x703170212130321021a771a3a273a1737032a371))).map Grid.toRows)
private def box27686_19_gram20_run0 : Option (Grid 12) := box27686_19_gram20_run0Rows.map Grid.ofRows
private theorem box27686_19_gram20_run0_eq : (box27686_19_gram19_left.bind (run row27686Orientation.signs 10 0x703170212130321021a771a3a273a1737032a371)) = box27686_19_gram20_run0 := by decide +kernel

private theorem box27686_19_gram20_run : box27686_19_gram19_left.bind (run row27686Orientation.signs 10 0x703170212130321021a771a3a273a1737032a371) = box27686_19_gram20_run0 :=
  box27686_19_gram20_run0_eq

def box27686_19_gram20 : Tree 12 := .close 10 0x703170212130321021a771a3a273a1737032a371
private theorem box27686_19_gram20_checked : box27686_19_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram20_run (by decide +kernel)

private theorem box27686_19_gram21_run : box27686_19_gram19_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram19_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram19_right

private def box27686_19_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram19_right 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram21_left : Option (Grid 12) := box27686_19_gram21_leftRows.map Grid.ofRows
private theorem box27686_19_gram21_left_eq : splitChild? row27686Orientation.signs box27686_19_gram19_right 0 0 1 10 (92719166090920) false = box27686_19_gram21_left := by decide +kernel

private def box27686_19_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram19_right 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram21_right : Option (Grid 12) := box27686_19_gram21_rightRows.map Grid.ofRows
private theorem box27686_19_gram21_right_eq : splitChild? row27686Orientation.signs box27686_19_gram19_right 0 0 1 10 (92719166090920) true = box27686_19_gram21_right := by decide +kernel

private def box27686_19_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram21_left.bind (run row27686Orientation.signs 11 0x734173212130712032102173703270312130321021a7))).map Grid.toRows)
private def box27686_19_gram22_run0 : Option (Grid 12) := box27686_19_gram22_run0Rows.map Grid.ofRows
private theorem box27686_19_gram22_run0_eq : (box27686_19_gram21_left.bind (run row27686Orientation.signs 11 0x734173212130712032102173703270312130321021a7)) = box27686_19_gram22_run0 := by decide +kernel

private theorem box27686_19_gram22_run : box27686_19_gram21_left.bind (run row27686Orientation.signs 11 0x734173212130712032102173703270312130321021a7) = box27686_19_gram22_run0 :=
  box27686_19_gram22_run0_eq

def box27686_19_gram22 : Tree 12 := .close 11 0x734173212130712032102173703270312130321021a7
private theorem box27686_19_gram22_checked : box27686_19_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram21_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram22_run (by decide +kernel)

private def box27686_19_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram21_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_19_gram23_run0 : Option (Grid 12) := box27686_19_gram23_run0Rows.map Grid.ofRows
private theorem box27686_19_gram23_run0_eq : (box27686_19_gram21_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_19_gram23_run0 := by decide +kernel

private theorem box27686_19_gram23_run : box27686_19_gram21_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_19_gram23_run0 :=
  box27686_19_gram23_run0_eq

def box27686_19_gram23 : Tree 12 := .close 2 0x734171a3
private theorem box27686_19_gram23_checked : box27686_19_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram21_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram23_run (by decide +kernel)

def box27686_19_gram21 : Tree 12 := .split 0 0x0 1 10 (92719166090920) box27686_19_gram22 box27686_19_gram23
private theorem box27686_19_gram21_checked : box27686_19_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram21_run box27686_19_gram21_left_eq box27686_19_gram21_right_eq box27686_19_gram22_checked box27686_19_gram23_checked

def box27686_19_gram19 : Tree 12 := .split 6 0x213032102130321021a773a1 3 7 (-102383861465792) box27686_19_gram20 box27686_19_gram21
private theorem box27686_19_gram19_checked : box27686_19_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram19_run box27686_19_gram19_left_eq box27686_19_gram19_right_eq box27686_19_gram20_checked box27686_19_gram21_checked

def box27686_19_gram17 : Tree 12 := .split 3 0x213043717341 1 10 (69766550867536) box27686_19_gram18 box27686_19_gram19
private theorem box27686_19_gram17_checked : box27686_19_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram13_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram17_run box27686_19_gram17_left_eq box27686_19_gram17_right_eq box27686_19_gram18_checked box27686_19_gram19_checked

def box27686_19_gram13 : Tree 12 := .split 0 0x0 1 7 (-69766550867537) box27686_19_gram14 box27686_19_gram17
private theorem box27686_19_gram13_checked : box27686_19_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram12_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram13_run box27686_19_gram13_left_eq box27686_19_gram13_right_eq box27686_19_gram14_checked box27686_19_gram17_checked

private def box27686_19_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3))).map Grid.toRows)
private def box27686_19_gram24_run0 : Option (Grid 12) := box27686_19_gram24_run0Rows.map Grid.ofRows
private theorem box27686_19_gram24_run0_eq : (box27686_19_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3)) = box27686_19_gram24_run0 := by decide +kernel

private theorem box27686_19_gram24_run : box27686_19_gram12_right.bind (run row27686Orientation.signs 5 0x917391434371734171a3) = box27686_19_gram24_run0 :=
  box27686_19_gram24_run0_eq

def box27686_19_gram24 : Tree 12 := .close 5 0x917391434371734171a3
private theorem box27686_19_gram24_checked : box27686_19_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram24_run (by decide +kernel)

def box27686_19_gram12 : Tree 12 := .split 0 0x0 1 10 (115671781314304) box27686_19_gram13 box27686_19_gram24
private theorem box27686_19_gram12_checked : box27686_19_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram12_run box27686_19_gram12_left_eq box27686_19_gram12_right_eq box27686_19_gram13_checked box27686_19_gram24_checked

def box27686_19_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-115671781314305) box27686_19_gram3 box27686_19_gram12
theorem box27686_19_gram2_checked : box27686_19_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram2_run box27686_19_gram2_left_eq box27686_19_gram2_right_eq box27686_19_gram3_checked box27686_19_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
