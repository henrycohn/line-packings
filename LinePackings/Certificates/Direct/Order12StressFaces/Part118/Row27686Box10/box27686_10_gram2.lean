module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1_left.bind (run row27686Orientation.signs 3 0xa27370323270))).map Grid.toRows)
private def box27686_10_gram2_run0 : Option (Grid 12) := box27686_10_gram2_run0Rows.map Grid.ofRows
private theorem box27686_10_gram2_run0_eq : (box27686_10_gram1_left.bind (run row27686Orientation.signs 3 0xa27370323270)) = box27686_10_gram2_run0 := by decide +kernel

private theorem box27686_10_gram2_run : box27686_10_gram1_left.bind (run row27686Orientation.signs 3 0xa27370323270) = box27686_10_gram2_run0 :=
  box27686_10_gram2_run0_eq

private def box27686_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram2_run0 0 0 1 7 (-112401667432165) false).map Grid.toRows)
private def box27686_10_gram2_left : Option (Grid 12) := box27686_10_gram2_leftRows.map Grid.ofRows
private theorem box27686_10_gram2_left_eq : splitChild? row27686Orientation.signs box27686_10_gram2_run0 0 0 1 7 (-112401667432165) false = box27686_10_gram2_left := by decide +kernel

private def box27686_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram2_run0 0 0 1 7 (-112401667432165) true).map Grid.toRows)
private def box27686_10_gram2_right : Option (Grid 12) := box27686_10_gram2_rightRows.map Grid.ofRows
private theorem box27686_10_gram2_right_eq : splitChild? row27686Orientation.signs box27686_10_gram2_run0 0 0 1 7 (-112401667432165) true = box27686_10_gram2_right := by decide +kernel

private theorem box27686_10_gram3_run : box27686_10_gram2_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram2_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram2_left

private def box27686_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram2_left 0 0 1 10 (112401667432164) false).map Grid.toRows)
private def box27686_10_gram3_left : Option (Grid 12) := box27686_10_gram3_leftRows.map Grid.ofRows
private theorem box27686_10_gram3_left_eq : splitChild? row27686Orientation.signs box27686_10_gram2_left 0 0 1 10 (112401667432164) false = box27686_10_gram3_left := by decide +kernel

private def box27686_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram2_left 0 0 1 10 (112401667432164) true).map Grid.toRows)
private def box27686_10_gram3_right : Option (Grid 12) := box27686_10_gram3_rightRows.map Grid.ofRows
private theorem box27686_10_gram3_right_eq : splitChild? row27686Orientation.signs box27686_10_gram2_left 0 0 1 10 (112401667432164) true = box27686_10_gram3_right := by decide +kernel

private theorem box27686_10_gram4_run : box27686_10_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram3_left

private def box27686_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram3_left 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram4_left : Option (Grid 12) := box27686_10_gram4_leftRows.map Grid.ofRows
private theorem box27686_10_gram4_left_eq : splitChild? row27686Orientation.signs box27686_10_gram3_left 0 0 1 7 (-159110724029404) false = box27686_10_gram4_left := by decide +kernel

private def box27686_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram3_left 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram4_right : Option (Grid 12) := box27686_10_gram4_rightRows.map Grid.ofRows
private theorem box27686_10_gram4_right_eq : splitChild? row27686Orientation.signs box27686_10_gram3_left 0 0 1 7 (-159110724029404) true = box27686_10_gram4_right := by decide +kernel

private def box27686_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram4_left.bind (run row27686Orientation.signs 6 0x734171304397739497407031))).map Grid.toRows)
private def box27686_10_gram5_run0 : Option (Grid 12) := box27686_10_gram5_run0Rows.map Grid.ofRows
private theorem box27686_10_gram5_run0_eq : (box27686_10_gram4_left.bind (run row27686Orientation.signs 6 0x734171304397739497407031)) = box27686_10_gram5_run0 := by decide +kernel

private theorem box27686_10_gram5_run : box27686_10_gram4_left.bind (run row27686Orientation.signs 6 0x734171304397739497407031) = box27686_10_gram5_run0 :=
  box27686_10_gram5_run0_eq

def box27686_10_gram5 : Tree 12 := .close 6 0x734171304397739497407031
private theorem box27686_10_gram5_checked : box27686_10_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram5_run (by decide +kernel)

private def box27686_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471))).map Grid.toRows)
private def box27686_10_gram6_run0 : Option (Grid 12) := box27686_10_gram6_run0Rows.map Grid.ofRows
private theorem box27686_10_gram6_run0_eq : (box27686_10_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471)) = box27686_10_gram6_run0 := by decide +kernel

private theorem box27686_10_gram6_run : box27686_10_gram4_right.bind (run row27686Orientation.signs 3 0x734143a7a471) = box27686_10_gram6_run0 :=
  box27686_10_gram6_run0_eq

def box27686_10_gram6 : Tree 12 := .close 3 0x734143a7a471
private theorem box27686_10_gram6_checked : box27686_10_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram6_run (by decide +kernel)

def box27686_10_gram4 : Tree 12 := .split 0 0x0 1 7 (-159110724029404) box27686_10_gram5 box27686_10_gram6
private theorem box27686_10_gram4_checked : box27686_10_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram4_run box27686_10_gram4_left_eq box27686_10_gram4_right_eq box27686_10_gram5_checked box27686_10_gram6_checked

private theorem box27686_10_gram7_run : box27686_10_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram3_right

private def box27686_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram3_right 0 0 1 10 (159110724029403) false).map Grid.toRows)
private def box27686_10_gram7_left : Option (Grid 12) := box27686_10_gram7_leftRows.map Grid.ofRows
private theorem box27686_10_gram7_left_eq : splitChild? row27686Orientation.signs box27686_10_gram3_right 0 0 1 10 (159110724029403) false = box27686_10_gram7_left := by decide +kernel

private def box27686_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram3_right 0 0 1 10 (159110724029403) true).map Grid.toRows)
private def box27686_10_gram7_right : Option (Grid 12) := box27686_10_gram7_rightRows.map Grid.ofRows
private theorem box27686_10_gram7_right_eq : splitChild? row27686Orientation.signs box27686_10_gram3_right 0 0 1 10 (159110724029403) true = box27686_10_gram7_right := by decide +kernel

private theorem box27686_10_gram8_run : box27686_10_gram7_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram7_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram7_left

private def box27686_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram7_left 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram8_left : Option (Grid 12) := box27686_10_gram8_leftRows.map Grid.ofRows
private theorem box27686_10_gram8_left_eq : splitChild? row27686Orientation.signs box27686_10_gram7_left 0 0 1 7 (-159110724029404) false = box27686_10_gram8_left := by decide +kernel

private def box27686_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram7_left 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram8_right : Option (Grid 12) := box27686_10_gram8_rightRows.map Grid.ofRows
private theorem box27686_10_gram8_right_eq : splitChild? row27686Orientation.signs box27686_10_gram7_left 0 0 1 7 (-159110724029404) true = box27686_10_gram8_right := by decide +kernel

private def box27686_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram8_left.bind (run row27686Orientation.signs 13 0x743143707130437575a154a175417341713043a7a47173417031))).map Grid.toRows)
private def box27686_10_gram9_run0 : Option (Grid 12) := box27686_10_gram9_run0Rows.map Grid.ofRows
private theorem box27686_10_gram9_run0_eq : (box27686_10_gram8_left.bind (run row27686Orientation.signs 13 0x743143707130437575a154a175417341713043a7a47173417031)) = box27686_10_gram9_run0 := by decide +kernel

private theorem box27686_10_gram9_run : box27686_10_gram8_left.bind (run row27686Orientation.signs 13 0x743143707130437575a154a175417341713043a7a47173417031) = box27686_10_gram9_run0 :=
  box27686_10_gram9_run0_eq

def box27686_10_gram9 : Tree 12 := .close 13 0x743143707130437575a154a175417341713043a7a47173417031
private theorem box27686_10_gram9_checked : box27686_10_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram9_run (by decide +kernel)

private def box27686_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram8_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341))).map Grid.toRows)
private def box27686_10_gram10_run0 : Option (Grid 12) := box27686_10_gram10_run0Rows.map Grid.ofRows
private theorem box27686_10_gram10_run0_eq : (box27686_10_gram8_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341)) = box27686_10_gram10_run0 := by decide +kernel

private theorem box27686_10_gram10_run : box27686_10_gram8_right.bind (run row27686Orientation.signs 6 0x7431437575a154a1a4717341) = box27686_10_gram10_run0 :=
  box27686_10_gram10_run0_eq

def box27686_10_gram10 : Tree 12 := .close 6 0x7431437575a154a1a4717341
private theorem box27686_10_gram10_checked : box27686_10_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram10_run (by decide +kernel)

def box27686_10_gram8 : Tree 12 := .split 0 0x0 1 7 (-159110724029404) box27686_10_gram9 box27686_10_gram10
private theorem box27686_10_gram8_checked : box27686_10_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram8_run box27686_10_gram8_left_eq box27686_10_gram8_right_eq box27686_10_gram9_checked box27686_10_gram10_checked

private def box27686_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram7_right.bind (run row27686Orientation.signs 11 0x41734371734143a0a470a0737341a031703171a3a351))).map Grid.toRows)
private def box27686_10_gram11_run0 : Option (Grid 12) := box27686_10_gram11_run0Rows.map Grid.ofRows
private theorem box27686_10_gram11_run0_eq : (box27686_10_gram7_right.bind (run row27686Orientation.signs 11 0x41734371734143a0a470a0737341a031703171a3a351)) = box27686_10_gram11_run0 := by decide +kernel

private theorem box27686_10_gram11_run : box27686_10_gram7_right.bind (run row27686Orientation.signs 11 0x41734371734143a0a470a0737341a031703171a3a351) = box27686_10_gram11_run0 :=
  box27686_10_gram11_run0_eq

def box27686_10_gram11 : Tree 12 := .close 11 0x41734371734143a0a470a0737341a031703171a3a351
private theorem box27686_10_gram11_checked : box27686_10_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram11_run (by decide +kernel)

def box27686_10_gram7 : Tree 12 := .split 0 0x0 1 10 (159110724029403) box27686_10_gram8 box27686_10_gram11
private theorem box27686_10_gram7_checked : box27686_10_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram7_run box27686_10_gram7_left_eq box27686_10_gram7_right_eq box27686_10_gram8_checked box27686_10_gram11_checked

def box27686_10_gram3 : Tree 12 := .split 0 0x0 1 10 (112401667432164) box27686_10_gram4 box27686_10_gram7
private theorem box27686_10_gram3_checked : box27686_10_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram3_run box27686_10_gram3_left_eq box27686_10_gram3_right_eq box27686_10_gram4_checked box27686_10_gram7_checked

private theorem box27686_10_gram12_run : box27686_10_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram2_right

private def box27686_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram2_right 0 0 1 10 (112401667432164) false).map Grid.toRows)
private def box27686_10_gram12_left : Option (Grid 12) := box27686_10_gram12_leftRows.map Grid.ofRows
private theorem box27686_10_gram12_left_eq : splitChild? row27686Orientation.signs box27686_10_gram2_right 0 0 1 10 (112401667432164) false = box27686_10_gram12_left := by decide +kernel

private def box27686_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram2_right 0 0 1 10 (112401667432164) true).map Grid.toRows)
private def box27686_10_gram12_right : Option (Grid 12) := box27686_10_gram12_rightRows.map Grid.ofRows
private theorem box27686_10_gram12_right_eq : splitChild? row27686Orientation.signs box27686_10_gram2_right 0 0 1 10 (112401667432164) true = box27686_10_gram12_right := by decide +kernel

private theorem box27686_10_gram13_run : box27686_10_gram12_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram12_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram12_left

private def box27686_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram12_left 0 0 1 7 (-65692610834926) false).map Grid.toRows)
private def box27686_10_gram13_left : Option (Grid 12) := box27686_10_gram13_leftRows.map Grid.ofRows
private theorem box27686_10_gram13_left_eq : splitChild? row27686Orientation.signs box27686_10_gram12_left 0 0 1 7 (-65692610834926) false = box27686_10_gram13_left := by decide +kernel

private def box27686_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram12_left 0 0 1 7 (-65692610834926) true).map Grid.toRows)
private def box27686_10_gram13_right : Option (Grid 12) := box27686_10_gram13_rightRows.map Grid.ofRows
private theorem box27686_10_gram13_right_eq : splitChild? row27686Orientation.signs box27686_10_gram12_left 0 0 1 7 (-65692610834926) true = box27686_10_gram13_right := by decide +kernel

private def box27686_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram13_left.bind (run row27686Orientation.signs 7 0x1094917490749741973191737341))).map Grid.toRows)
private def box27686_10_gram14_run0 : Option (Grid 12) := box27686_10_gram14_run0Rows.map Grid.ofRows
private theorem box27686_10_gram14_run0_eq : (box27686_10_gram13_left.bind (run row27686Orientation.signs 7 0x1094917490749741973191737341)) = box27686_10_gram14_run0 := by decide +kernel

private theorem box27686_10_gram14_run : box27686_10_gram13_left.bind (run row27686Orientation.signs 7 0x1094917490749741973191737341) = box27686_10_gram14_run0 :=
  box27686_10_gram14_run0_eq

def box27686_10_gram14 : Tree 12 := .close 7 0x1094917490749741973191737341
private theorem box27686_10_gram14_checked : box27686_10_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram14_run (by decide +kernel)

private def box27686_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram13_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032102130321021a77341))).map Grid.toRows)
private def box27686_10_gram15_run0 : Option (Grid 12) := box27686_10_gram15_run0Rows.map Grid.ofRows
private theorem box27686_10_gram15_run0_eq : (box27686_10_gram13_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032102130321021a77341)) = box27686_10_gram15_run0 := by decide +kernel

private theorem box27686_10_gram15_run : box27686_10_gram13_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032102130321021a77341) = box27686_10_gram15_run0 :=
  box27686_10_gram15_run0_eq

private def box27686_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram15_run0 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram15_left : Option (Grid 12) := box27686_10_gram15_leftRows.map Grid.ofRows
private theorem box27686_10_gram15_left_eq : splitChild? row27686Orientation.signs box27686_10_gram15_run0 0 0 1 10 (65692610834925) false = box27686_10_gram15_left := by decide +kernel

private def box27686_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram15_run0 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram15_right : Option (Grid 12) := box27686_10_gram15_rightRows.map Grid.ofRows
private theorem box27686_10_gram15_right_eq : splitChild? row27686Orientation.signs box27686_10_gram15_run0 0 0 1 10 (65692610834925) true = box27686_10_gram15_right := by decide +kernel

private def box27686_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram15_left.bind (run row27686Orientation.signs 12 0x703170212130321021a7a2737132703273212130321021a7))).map Grid.toRows)
private def box27686_10_gram16_run0 : Option (Grid 12) := box27686_10_gram16_run0Rows.map Grid.ofRows
private theorem box27686_10_gram16_run0_eq : (box27686_10_gram15_left.bind (run row27686Orientation.signs 12 0x703170212130321021a7a2737132703273212130321021a7)) = box27686_10_gram16_run0 := by decide +kernel

private theorem box27686_10_gram16_run : box27686_10_gram15_left.bind (run row27686Orientation.signs 12 0x703170212130321021a7a2737132703273212130321021a7) = box27686_10_gram16_run0 :=
  box27686_10_gram16_run0_eq

def box27686_10_gram16 : Tree 12 := .close 12 0x703170212130321021a7a2737132703273212130321021a7
private theorem box27686_10_gram16_checked : box27686_10_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram16_run (by decide +kernel)

private def box27686_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram15_right.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
private def box27686_10_gram17_run0 : Option (Grid 12) := box27686_10_gram17_run0Rows.map Grid.ofRows
private theorem box27686_10_gram17_run0_eq : (box27686_10_gram15_right.bind (run row27686Orientation.signs 1 0xa371)) = box27686_10_gram17_run0 := by decide +kernel

private theorem box27686_10_gram17_run : box27686_10_gram15_right.bind (run row27686Orientation.signs 1 0xa371) = box27686_10_gram17_run0 :=
  box27686_10_gram17_run0_eq

private def box27686_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram17_run0 0 0 3 7 (-106103338958436) false).map Grid.toRows)
private def box27686_10_gram17_left : Option (Grid 12) := box27686_10_gram17_leftRows.map Grid.ofRows
private theorem box27686_10_gram17_left_eq : splitChild? row27686Orientation.signs box27686_10_gram17_run0 0 0 3 7 (-106103338958436) false = box27686_10_gram17_left := by decide +kernel

private def box27686_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram17_run0 0 0 3 7 (-106103338958436) true).map Grid.toRows)
private def box27686_10_gram17_right : Option (Grid 12) := box27686_10_gram17_rightRows.map Grid.ofRows
private theorem box27686_10_gram17_right_eq : splitChild? row27686Orientation.signs box27686_10_gram17_run0 0 0 3 7 (-106103338958436) true = box27686_10_gram17_right := by decide +kernel

private def box27686_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram17_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a3a273a173))).map Grid.toRows)
private def box27686_10_gram18_run0 : Option (Grid 12) := box27686_10_gram18_run0Rows.map Grid.ofRows
private theorem box27686_10_gram18_run0_eq : (box27686_10_gram17_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a3a273a173)) = box27686_10_gram18_run0 := by decide +kernel

private theorem box27686_10_gram18_run : box27686_10_gram17_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a3a273a173) = box27686_10_gram18_run0 :=
  box27686_10_gram18_run0_eq

def box27686_10_gram18 : Tree 12 := .close 7 0x73212130321021a771a3a273a173
private theorem box27686_10_gram18_checked : box27686_10_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram18_run (by decide +kernel)

private def box27686_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram17_right.bind (run row27686Orientation.signs 13 0x702121702130712021737032321021a7a273321021a7a2737031))).map Grid.toRows)
private def box27686_10_gram19_run0 : Option (Grid 12) := box27686_10_gram19_run0Rows.map Grid.ofRows
private theorem box27686_10_gram19_run0_eq : (box27686_10_gram17_right.bind (run row27686Orientation.signs 13 0x702121702130712021737032321021a7a273321021a7a2737031)) = box27686_10_gram19_run0 := by decide +kernel

private theorem box27686_10_gram19_run : box27686_10_gram17_right.bind (run row27686Orientation.signs 13 0x702121702130712021737032321021a7a273321021a7a2737031) = box27686_10_gram19_run0 :=
  box27686_10_gram19_run0_eq

def box27686_10_gram19 : Tree 12 := .close 13 0x702121702130712021737032321021a7a273321021a7a2737031
private theorem box27686_10_gram19_checked : box27686_10_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram19_run (by decide +kernel)

def box27686_10_gram17 : Tree 12 := .split 1 0xa371 3 7 (-106103338958436) box27686_10_gram18 box27686_10_gram19
private theorem box27686_10_gram17_checked : box27686_10_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram17_run box27686_10_gram17_left_eq box27686_10_gram17_right_eq box27686_10_gram18_checked box27686_10_gram19_checked

def box27686_10_gram15 : Tree 12 := .split 10 0x2130321021303210213032102130321021a77341 1 10 (65692610834925) box27686_10_gram16 box27686_10_gram17
private theorem box27686_10_gram15_checked : box27686_10_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram15_run box27686_10_gram15_left_eq box27686_10_gram15_right_eq box27686_10_gram16_checked box27686_10_gram17_checked

def box27686_10_gram13 : Tree 12 := .split 0 0x0 1 7 (-65692610834926) box27686_10_gram14 box27686_10_gram15
private theorem box27686_10_gram13_checked : box27686_10_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram13_run box27686_10_gram13_left_eq box27686_10_gram13_right_eq box27686_10_gram14_checked box27686_10_gram15_checked

private def box27686_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram12_right.bind (run row27686Orientation.signs 6 0x734143a7a471a371734171a3))).map Grid.toRows)
private def box27686_10_gram20_run0 : Option (Grid 12) := box27686_10_gram20_run0Rows.map Grid.ofRows
private theorem box27686_10_gram20_run0_eq : (box27686_10_gram12_right.bind (run row27686Orientation.signs 6 0x734143a7a471a371734171a3)) = box27686_10_gram20_run0 := by decide +kernel

private theorem box27686_10_gram20_run : box27686_10_gram12_right.bind (run row27686Orientation.signs 6 0x734143a7a471a371734171a3) = box27686_10_gram20_run0 :=
  box27686_10_gram20_run0_eq

def box27686_10_gram20 : Tree 12 := .close 6 0x734143a7a471a371734171a3
private theorem box27686_10_gram20_checked : box27686_10_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram20_run (by decide +kernel)

def box27686_10_gram12 : Tree 12 := .split 0 0x0 1 10 (112401667432164) box27686_10_gram13 box27686_10_gram20
private theorem box27686_10_gram12_checked : box27686_10_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram12_run box27686_10_gram12_left_eq box27686_10_gram12_right_eq box27686_10_gram13_checked box27686_10_gram20_checked

def box27686_10_gram2 : Tree 12 := .split 3 0xa27370323270 1 7 (-112401667432165) box27686_10_gram3 box27686_10_gram12
theorem box27686_10_gram2_checked : box27686_10_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram2_run box27686_10_gram2_left_eq box27686_10_gram2_right_eq box27686_10_gram3_checked box27686_10_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
