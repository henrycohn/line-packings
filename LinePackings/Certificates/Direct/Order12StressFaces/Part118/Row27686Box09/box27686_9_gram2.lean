module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1_left.bind (run row27686Orientation.signs 4 0x703232707032a273))).map Grid.toRows)
private def box27686_9_gram2_run0 : Option (Grid 12) := box27686_9_gram2_run0Rows.map Grid.ofRows
private theorem box27686_9_gram2_run0_eq : (box27686_9_gram1_left.bind (run row27686Orientation.signs 4 0x703232707032a273)) = box27686_9_gram2_run0 := by decide +kernel

private theorem box27686_9_gram2_run : box27686_9_gram1_left.bind (run row27686Orientation.signs 4 0x703232707032a273) = box27686_9_gram2_run0 :=
  box27686_9_gram2_run0_eq

private def box27686_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram2_run0 0 0 1 7 (-112039533656831) false).map Grid.toRows)
private def box27686_9_gram2_left : Option (Grid 12) := box27686_9_gram2_leftRows.map Grid.ofRows
private theorem box27686_9_gram2_left_eq : splitChild? row27686Orientation.signs box27686_9_gram2_run0 0 0 1 7 (-112039533656831) false = box27686_9_gram2_left := by decide +kernel

private def box27686_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram2_run0 0 0 1 7 (-112039533656831) true).map Grid.toRows)
private def box27686_9_gram2_right : Option (Grid 12) := box27686_9_gram2_rightRows.map Grid.ofRows
private theorem box27686_9_gram2_right_eq : splitChild? row27686Orientation.signs box27686_9_gram2_run0 0 0 1 7 (-112039533656831) true = box27686_9_gram2_right := by decide +kernel

private theorem box27686_9_gram3_run : box27686_9_gram2_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram2_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram2_left

private def box27686_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram2_left 0 0 1 10 (112039533656830) false).map Grid.toRows)
private def box27686_9_gram3_left : Option (Grid 12) := box27686_9_gram3_leftRows.map Grid.ofRows
private theorem box27686_9_gram3_left_eq : splitChild? row27686Orientation.signs box27686_9_gram2_left 0 0 1 10 (112039533656830) false = box27686_9_gram3_left := by decide +kernel

private def box27686_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram2_left 0 0 1 10 (112039533656830) true).map Grid.toRows)
private def box27686_9_gram3_right : Option (Grid 12) := box27686_9_gram3_rightRows.map Grid.ofRows
private theorem box27686_9_gram3_right_eq : splitChild? row27686Orientation.signs box27686_9_gram2_left 0 0 1 10 (112039533656830) true = box27686_9_gram3_right := by decide +kernel

private theorem box27686_9_gram4_run : box27686_9_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram3_left

private def box27686_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram3_left 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram4_left : Option (Grid 12) := box27686_9_gram4_leftRows.map Grid.ofRows
private theorem box27686_9_gram4_left_eq : splitChild? row27686Orientation.signs box27686_9_gram3_left 0 0 1 7 (-158837298165004) false = box27686_9_gram4_left := by decide +kernel

private def box27686_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram3_left 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram4_right : Option (Grid 12) := box27686_9_gram4_rightRows.map Grid.ofRows
private theorem box27686_9_gram4_right_eq : splitChild? row27686Orientation.signs box27686_9_gram3_left 0 0 1 7 (-158837298165004) true = box27686_9_gram4_right := by decide +kernel

private def box27686_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram4_left.bind (run row27686Orientation.signs 5 0x73414397739497407031))).map Grid.toRows)
private def box27686_9_gram5_run0 : Option (Grid 12) := box27686_9_gram5_run0Rows.map Grid.ofRows
private theorem box27686_9_gram5_run0_eq : (box27686_9_gram4_left.bind (run row27686Orientation.signs 5 0x73414397739497407031)) = box27686_9_gram5_run0 := by decide +kernel

private theorem box27686_9_gram5_run : box27686_9_gram4_left.bind (run row27686Orientation.signs 5 0x73414397739497407031) = box27686_9_gram5_run0 :=
  box27686_9_gram5_run0_eq

def box27686_9_gram5 : Tree 12 := .close 5 0x73414397739497407031
private theorem box27686_9_gram5_checked : box27686_9_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram5_run (by decide +kernel)

private def box27686_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471))).map Grid.toRows)
private def box27686_9_gram6_run0 : Option (Grid 12) := box27686_9_gram6_run0Rows.map Grid.ofRows
private theorem box27686_9_gram6_run0_eq : (box27686_9_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471)) = box27686_9_gram6_run0 := by decide +kernel

private theorem box27686_9_gram6_run : box27686_9_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471) = box27686_9_gram6_run0 :=
  box27686_9_gram6_run0_eq

def box27686_9_gram6 : Tree 12 := .close 3 0x734143a7a471
private theorem box27686_9_gram6_checked : box27686_9_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram6_run (by decide +kernel)

def box27686_9_gram4 : Tree 12 := .split 0 0x0 1 7 (-158837298165004) box27686_9_gram5 box27686_9_gram6
private theorem box27686_9_gram4_checked : box27686_9_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram4_run box27686_9_gram4_left_eq box27686_9_gram4_right_eq box27686_9_gram5_checked box27686_9_gram6_checked

private theorem box27686_9_gram7_run : box27686_9_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram3_right

private def box27686_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram3_right 0 0 1 10 (158837298165003) false).map Grid.toRows)
private def box27686_9_gram7_left : Option (Grid 12) := box27686_9_gram7_leftRows.map Grid.ofRows
private theorem box27686_9_gram7_left_eq : splitChild? row27686Orientation.signs box27686_9_gram3_right 0 0 1 10 (158837298165003) false = box27686_9_gram7_left := by decide +kernel

private def box27686_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram3_right 0 0 1 10 (158837298165003) true).map Grid.toRows)
private def box27686_9_gram7_right : Option (Grid 12) := box27686_9_gram7_rightRows.map Grid.ofRows
private theorem box27686_9_gram7_right_eq : splitChild? row27686Orientation.signs box27686_9_gram3_right 0 0 1 10 (158837298165003) true = box27686_9_gram7_right := by decide +kernel

private theorem box27686_9_gram8_run : box27686_9_gram7_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram7_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram7_left

private def box27686_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram7_left 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram8_left : Option (Grid 12) := box27686_9_gram8_leftRows.map Grid.ofRows
private theorem box27686_9_gram8_left_eq : splitChild? row27686Orientation.signs box27686_9_gram7_left 0 0 1 7 (-158837298165004) false = box27686_9_gram8_left := by decide +kernel

private def box27686_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram7_left 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram8_right : Option (Grid 12) := box27686_9_gram8_rightRows.map Grid.ofRows
private theorem box27686_9_gram8_right_eq : splitChild? row27686Orientation.signs box27686_9_gram7_left 0 0 1 7 (-158837298165004) true = box27686_9_gram8_right := by decide +kernel

private def box27686_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram8_left.bind (run row27686Orientation.signs 9 0x7431437071307341713043a7a47173417031))).map Grid.toRows)
private def box27686_9_gram9_run0 : Option (Grid 12) := box27686_9_gram9_run0Rows.map Grid.ofRows
private theorem box27686_9_gram9_run0_eq : (box27686_9_gram8_left.bind (run row27686Orientation.signs 9 0x7431437071307341713043a7a47173417031)) = box27686_9_gram9_run0 := by decide +kernel

private theorem box27686_9_gram9_run : box27686_9_gram8_left.bind (run row27686Orientation.signs 9 0x7431437071307341713043a7a47173417031) = box27686_9_gram9_run0 :=
  box27686_9_gram9_run0_eq

def box27686_9_gram9 : Tree 12 := .close 9 0x7431437071307341713043a7a47173417031
private theorem box27686_9_gram9_checked : box27686_9_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram9_run (by decide +kernel)

private def box27686_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram8_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341))).map Grid.toRows)
private def box27686_9_gram10_run0 : Option (Grid 12) := box27686_9_gram10_run0Rows.map Grid.ofRows
private theorem box27686_9_gram10_run0_eq : (box27686_9_gram8_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341)) = box27686_9_gram10_run0 := by decide +kernel

private theorem box27686_9_gram10_run : box27686_9_gram8_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341) = box27686_9_gram10_run0 :=
  box27686_9_gram10_run0_eq

def box27686_9_gram10 : Tree 12 := .close 6 0x7431437575a154a1a4717341
private theorem box27686_9_gram10_checked : box27686_9_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram10_run (by decide +kernel)

def box27686_9_gram8 : Tree 12 := .split 0 0x0 1 7 (-158837298165004) box27686_9_gram9 box27686_9_gram10
private theorem box27686_9_gram8_checked : box27686_9_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram8_run box27686_9_gram8_left_eq box27686_9_gram8_right_eq box27686_9_gram9_checked box27686_9_gram10_checked

private def box27686_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram7_right.bind (run row27686Orientation.signs 11 0x41734371734143a0a470a0737341a031703171a3a351))).map Grid.toRows)
private def box27686_9_gram11_run0 : Option (Grid 12) := box27686_9_gram11_run0Rows.map Grid.ofRows
private theorem box27686_9_gram11_run0_eq : (box27686_9_gram7_right.bind (run row27686Orientation.signs 11 0x41734371734143a0a470a0737341a031703171a3a351)) = box27686_9_gram11_run0 := by decide +kernel

private theorem box27686_9_gram11_run : box27686_9_gram7_right.bind (run row27686Orientation.signs 11 0x41734371734143a0a470a0737341a031703171a3a351) = box27686_9_gram11_run0 :=
  box27686_9_gram11_run0_eq

def box27686_9_gram11 : Tree 12 := .close 11 0x41734371734143a0a470a0737341a031703171a3a351
private theorem box27686_9_gram11_checked : box27686_9_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram11_run (by decide +kernel)

def box27686_9_gram7 : Tree 12 := .split 0 0x0 1 10 (158837298165003) box27686_9_gram8 box27686_9_gram11
private theorem box27686_9_gram7_checked : box27686_9_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram7_run box27686_9_gram7_left_eq box27686_9_gram7_right_eq box27686_9_gram8_checked box27686_9_gram11_checked

def box27686_9_gram3 : Tree 12 := .split 0 0x0 1 10 (112039533656830) box27686_9_gram4 box27686_9_gram7
private theorem box27686_9_gram3_checked : box27686_9_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram3_run box27686_9_gram3_left_eq box27686_9_gram3_right_eq box27686_9_gram4_checked box27686_9_gram7_checked

private theorem box27686_9_gram12_run : box27686_9_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram2_right

private def box27686_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram2_right 0 0 1 10 (112039533656830) false).map Grid.toRows)
private def box27686_9_gram12_left : Option (Grid 12) := box27686_9_gram12_leftRows.map Grid.ofRows
private theorem box27686_9_gram12_left_eq : splitChild? row27686Orientation.signs box27686_9_gram2_right 0 0 1 10 (112039533656830) false = box27686_9_gram12_left := by decide +kernel

private def box27686_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram2_right 0 0 1 10 (112039533656830) true).map Grid.toRows)
private def box27686_9_gram12_right : Option (Grid 12) := box27686_9_gram12_rightRows.map Grid.ofRows
private theorem box27686_9_gram12_right_eq : splitChild? row27686Orientation.signs box27686_9_gram2_right 0 0 1 10 (112039533656830) true = box27686_9_gram12_right := by decide +kernel

private theorem box27686_9_gram13_run : box27686_9_gram12_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram12_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram12_left

private def box27686_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram12_left 0 0 1 7 (-65241769148658) false).map Grid.toRows)
private def box27686_9_gram13_left : Option (Grid 12) := box27686_9_gram13_leftRows.map Grid.ofRows
private theorem box27686_9_gram13_left_eq : splitChild? row27686Orientation.signs box27686_9_gram12_left 0 0 1 7 (-65241769148658) false = box27686_9_gram13_left := by decide +kernel

private def box27686_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram12_left 0 0 1 7 (-65241769148658) true).map Grid.toRows)
private def box27686_9_gram13_right : Option (Grid 12) := box27686_9_gram13_rightRows.map Grid.ofRows
private theorem box27686_9_gram13_right_eq : splitChild? row27686Orientation.signs box27686_9_gram12_left 0 0 1 7 (-65241769148658) true = box27686_9_gram13_right := by decide +kernel

private def box27686_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram13_left.bind (run row27686Orientation.signs 5 0x90749741973191737341))).map Grid.toRows)
private def box27686_9_gram14_run0 : Option (Grid 12) := box27686_9_gram14_run0Rows.map Grid.ofRows
private theorem box27686_9_gram14_run0_eq : (box27686_9_gram13_left.bind (run row27686Orientation.signs 5 0x90749741973191737341)) = box27686_9_gram14_run0 := by decide +kernel

private theorem box27686_9_gram14_run : box27686_9_gram13_left.bind (run row27686Orientation.signs 5 0x90749741973191737341) = box27686_9_gram14_run0 :=
  box27686_9_gram14_run0_eq

def box27686_9_gram14 : Tree 12 := .close 5 0x90749741973191737341
private theorem box27686_9_gram14_checked : box27686_9_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram14_run (by decide +kernel)

private def box27686_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram13_right.bind (run row27686Orientation.signs 7 0x3210703221303210213021a77341))).map Grid.toRows)
private def box27686_9_gram15_run0 : Option (Grid 12) := box27686_9_gram15_run0Rows.map Grid.ofRows
private theorem box27686_9_gram15_run0_eq : (box27686_9_gram13_right.bind (run row27686Orientation.signs 7 0x3210703221303210213021a77341)) = box27686_9_gram15_run0 := by decide +kernel

private theorem box27686_9_gram15_run : box27686_9_gram13_right.bind (run row27686Orientation.signs 7 0x3210703221303210213021a77341) = box27686_9_gram15_run0 :=
  box27686_9_gram15_run0_eq

private def box27686_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram15_run0 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram15_left : Option (Grid 12) := box27686_9_gram15_leftRows.map Grid.ofRows
private theorem box27686_9_gram15_left_eq : splitChild? row27686Orientation.signs box27686_9_gram15_run0 0 0 1 10 (65241769148657) false = box27686_9_gram15_left := by decide +kernel

private def box27686_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram15_run0 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram15_right : Option (Grid 12) := box27686_9_gram15_rightRows.map Grid.ofRows
private theorem box27686_9_gram15_right_eq : splitChild? row27686Orientation.signs box27686_9_gram15_run0 0 0 1 10 (65241769148657) true = box27686_9_gram15_right := by decide +kernel

private def box27686_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram15_left.bind (run row27686Orientation.signs 10 0x73212130321021a7a273713273212130321021a7))).map Grid.toRows)
private def box27686_9_gram16_run0 : Option (Grid 12) := box27686_9_gram16_run0Rows.map Grid.ofRows
private theorem box27686_9_gram16_run0_eq : (box27686_9_gram15_left.bind (run row27686Orientation.signs 10 0x73212130321021a7a273713273212130321021a7)) = box27686_9_gram16_run0 := by decide +kernel

private theorem box27686_9_gram16_run : box27686_9_gram15_left.bind (run row27686Orientation.signs 10 0x73212130321021a7a273713273212130321021a7) = box27686_9_gram16_run0 :=
  box27686_9_gram16_run0_eq

def box27686_9_gram16 : Tree 12 := .close 10 0x73212130321021a7a273713273212130321021a7
private theorem box27686_9_gram16_checked : box27686_9_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram16_run (by decide +kernel)

private theorem box27686_9_gram17_run : box27686_9_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram15_right

private def box27686_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram15_right 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram17_left : Option (Grid 12) := box27686_9_gram17_leftRows.map Grid.ofRows
private theorem box27686_9_gram17_left_eq : splitChild? row27686Orientation.signs box27686_9_gram15_right 0 0 1 7 (-41842886894571) false = box27686_9_gram17_left := by decide +kernel

private def box27686_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram15_right 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram17_right : Option (Grid 12) := box27686_9_gram17_rightRows.map Grid.ofRows
private theorem box27686_9_gram17_right_eq : splitChild? row27686Orientation.signs box27686_9_gram15_right 0 0 1 7 (-41842886894571) true = box27686_9_gram17_right := by decide +kernel

private def box27686_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram17_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_9_gram18_run0 : Option (Grid 12) := box27686_9_gram18_run0Rows.map Grid.ofRows
private theorem box27686_9_gram18_run0_eq : (box27686_9_gram17_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_9_gram18_run0 := by decide +kernel

private theorem box27686_9_gram18_run : box27686_9_gram17_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_9_gram18_run0 :=
  box27686_9_gram18_run0_eq

def box27686_9_gram18 : Tree 12 := .close 1 0x7341
private theorem box27686_9_gram18_checked : box27686_9_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram18_run (by decide +kernel)

private def box27686_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram17_right.bind (run row27686Orientation.signs 10 0x217021307120321021a7a273a173a37173417031))).map Grid.toRows)
private def box27686_9_gram19_run0 : Option (Grid 12) := box27686_9_gram19_run0Rows.map Grid.ofRows
private theorem box27686_9_gram19_run0_eq : (box27686_9_gram17_right.bind (run row27686Orientation.signs 10 0x217021307120321021a7a273a173a37173417031)) = box27686_9_gram19_run0 := by decide +kernel

private theorem box27686_9_gram19_run : box27686_9_gram17_right.bind (run row27686Orientation.signs 10 0x217021307120321021a7a273a173a37173417031) = box27686_9_gram19_run0 :=
  box27686_9_gram19_run0_eq

def box27686_9_gram19 : Tree 12 := .close 10 0x217021307120321021a7a273a173a37173417031
private theorem box27686_9_gram19_checked : box27686_9_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram19_run (by decide +kernel)

def box27686_9_gram17 : Tree 12 := .split 0 0x0 1 7 (-41842886894571) box27686_9_gram18 box27686_9_gram19
private theorem box27686_9_gram17_checked : box27686_9_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram17_run box27686_9_gram17_left_eq box27686_9_gram17_right_eq box27686_9_gram18_checked box27686_9_gram19_checked

def box27686_9_gram15 : Tree 12 := .split 7 0x3210703221303210213021a77341 1 10 (65241769148657) box27686_9_gram16 box27686_9_gram17
private theorem box27686_9_gram15_checked : box27686_9_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram15_run box27686_9_gram15_left_eq box27686_9_gram15_right_eq box27686_9_gram16_checked box27686_9_gram17_checked

def box27686_9_gram13 : Tree 12 := .split 0 0x0 1 7 (-65241769148658) box27686_9_gram14 box27686_9_gram15
private theorem box27686_9_gram13_checked : box27686_9_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram13_run box27686_9_gram13_left_eq box27686_9_gram13_right_eq box27686_9_gram14_checked box27686_9_gram15_checked

private def box27686_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram12_right.bind (run row27686Orientation.signs 6 0x734143a7a471a371734171a3))).map Grid.toRows)
private def box27686_9_gram20_run0 : Option (Grid 12) := box27686_9_gram20_run0Rows.map Grid.ofRows
private theorem box27686_9_gram20_run0_eq : (box27686_9_gram12_right.bind (run row27686Orientation.signs 6 0x734143a7a471a371734171a3)) = box27686_9_gram20_run0 := by decide +kernel

private theorem box27686_9_gram20_run : box27686_9_gram12_right.bind (run row27686Orientation.signs 6 0x734143a7a471a371734171a3) = box27686_9_gram20_run0 :=
  box27686_9_gram20_run0_eq

def box27686_9_gram20 : Tree 12 := .close 6 0x734143a7a471a371734171a3
private theorem box27686_9_gram20_checked : box27686_9_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram20_run (by decide +kernel)

def box27686_9_gram12 : Tree 12 := .split 0 0x0 1 10 (112039533656830) box27686_9_gram13 box27686_9_gram20
private theorem box27686_9_gram12_checked : box27686_9_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram12_run box27686_9_gram12_left_eq box27686_9_gram12_right_eq box27686_9_gram13_checked box27686_9_gram20_checked

def box27686_9_gram2 : Tree 12 := .split 4 0x703232707032a273 1 7 (-112039533656831) box27686_9_gram3 box27686_9_gram12
theorem box27686_9_gram2_checked : box27686_9_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram2_run box27686_9_gram2_left_eq box27686_9_gram2_right_eq box27686_9_gram3_checked box27686_9_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
