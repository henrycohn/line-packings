module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15.Bounds

/-! # Gram checks for row 12266 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12266_15_gram3_run : box12266_15_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_15_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_15_gram2_left

private def box12266_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram2_left 0 0 3 4 (74831993377561) false).map Grid.toRows)
private def box12266_15_gram3_left : Option (Grid 12) := box12266_15_gram3_leftRows.map Grid.ofRows
private theorem box12266_15_gram3_left_eq : splitChild? row12266Orientation.signs box12266_15_gram2_left 0 0 3 4 (74831993377561) false = box12266_15_gram3_left := by decide +kernel

private def box12266_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram2_left 0 0 3 4 (74831993377561) true).map Grid.toRows)
private def box12266_15_gram3_right : Option (Grid 12) := box12266_15_gram3_rightRows.map Grid.ofRows
private theorem box12266_15_gram3_right_eq : splitChild? row12266Orientation.signs box12266_15_gram2_left 0 0 3 4 (74831993377561) true = box12266_15_gram3_right := by decide +kernel

private theorem box12266_15_gram4_run : box12266_15_gram3_left.bind (run row12266Orientation.signs 0 0x0) = box12266_15_gram3_left :=
  run_from_zero row12266Orientation.signs 0 box12266_15_gram3_left

private def box12266_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram3_left 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box12266_15_gram4_left : Option (Grid 12) := box12266_15_gram4_leftRows.map Grid.ofRows
private theorem box12266_15_gram4_left_eq : splitChild? row12266Orientation.signs box12266_15_gram3_left 0 0 4 6 (-164743236225480) false = box12266_15_gram4_left := by decide +kernel

private def box12266_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram3_left 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box12266_15_gram4_right : Option (Grid 12) := box12266_15_gram4_rightRows.map Grid.ofRows
private theorem box12266_15_gram4_right_eq : splitChild? row12266Orientation.signs box12266_15_gram3_left 0 0 4 6 (-164743236225480) true = box12266_15_gram4_right := by decide +kernel

private def box12266_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram4_left.bind (run row12266Orientation.signs 5 0x429692a642a6a796a964))).map Grid.toRows)
private def box12266_15_gram5_run0 : Option (Grid 12) := box12266_15_gram5_run0Rows.map Grid.ofRows
private theorem box12266_15_gram5_run0_eq : (box12266_15_gram4_left.bind (run row12266Orientation.signs 5 0x429692a642a6a796a964)) = box12266_15_gram5_run0 := by decide +kernel

private theorem box12266_15_gram5_run : box12266_15_gram4_left.bind (run row12266Orientation.signs 5 0x429692a642a6a796a964) = box12266_15_gram5_run0 :=
  box12266_15_gram5_run0_eq

private def box12266_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram5_run0 0 0 3 6 (72610256770087) false).map Grid.toRows)
private def box12266_15_gram5_left : Option (Grid 12) := box12266_15_gram5_leftRows.map Grid.ofRows
private theorem box12266_15_gram5_left_eq : splitChild? row12266Orientation.signs box12266_15_gram5_run0 0 0 3 6 (72610256770087) false = box12266_15_gram5_left := by decide +kernel

private def box12266_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram5_run0 0 0 3 6 (72610256770087) true).map Grid.toRows)
private def box12266_15_gram5_right : Option (Grid 12) := box12266_15_gram5_rightRows.map Grid.ofRows
private theorem box12266_15_gram5_right_eq : splitChild? row12266Orientation.signs box12266_15_gram5_run0 0 0 3 6 (72610256770087) true = box12266_15_gram5_right := by decide +kernel

private def box12266_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_15_gram6_run0 : Option (Grid 12) := box12266_15_gram6_run0Rows.map Grid.ofRows
private theorem box12266_15_gram6_run0_eq : (box12266_15_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_15_gram6_run0 := by decide +kernel

private theorem box12266_15_gram6_run : box12266_15_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_15_gram6_run0 :=
  box12266_15_gram6_run0_eq

private def box12266_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram6_run0 0 0 3 4 (52354182665581) false).map Grid.toRows)
private def box12266_15_gram6_left : Option (Grid 12) := box12266_15_gram6_leftRows.map Grid.ofRows
private theorem box12266_15_gram6_left_eq : splitChild? row12266Orientation.signs box12266_15_gram6_run0 0 0 3 4 (52354182665581) false = box12266_15_gram6_left := by decide +kernel

private def box12266_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram6_run0 0 0 3 4 (52354182665581) true).map Grid.toRows)
private def box12266_15_gram6_right : Option (Grid 12) := box12266_15_gram6_rightRows.map Grid.ofRows
private theorem box12266_15_gram6_right_eq : splitChild? row12266Orientation.signs box12266_15_gram6_run0 0 0 3 4 (52354182665581) true = box12266_15_gram6_right := by decide +kernel

private def box12266_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram6_left.bind (run row12266Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12266_15_gram7_run0 : Option (Grid 12) := box12266_15_gram7_run0Rows.map Grid.ofRows
private theorem box12266_15_gram7_run0_eq : (box12266_15_gram6_left.bind (run row12266Orientation.signs 1 0xa394)) = box12266_15_gram7_run0 := by decide +kernel

private theorem box12266_15_gram7_run : box12266_15_gram6_left.bind (run row12266Orientation.signs 1 0xa394) = box12266_15_gram7_run0 :=
  box12266_15_gram7_run0_eq

private def box12266_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram7_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box12266_15_gram7_left : Option (Grid 12) := box12266_15_gram7_leftRows.map Grid.ofRows
private theorem box12266_15_gram7_left_eq : splitChild? row12266Orientation.signs box12266_15_gram7_run0 0 0 4 6 (-187221046937460) false = box12266_15_gram7_left := by decide +kernel

private def box12266_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram7_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box12266_15_gram7_right : Option (Grid 12) := box12266_15_gram7_rightRows.map Grid.ofRows
private theorem box12266_15_gram7_right_eq : splitChild? row12266Orientation.signs box12266_15_gram7_run0 0 0 4 6 (-187221046937460) true = box12266_15_gram7_right := by decide +kernel

private def box12266_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram7_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364))).map Grid.toRows)
private def box12266_15_gram8_run0 : Option (Grid 12) := box12266_15_gram8_run0Rows.map Grid.ofRows
private theorem box12266_15_gram8_run0_eq : (box12266_15_gram7_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364)) = box12266_15_gram8_run0 := by decide +kernel

private theorem box12266_15_gram8_run : box12266_15_gram7_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364) = box12266_15_gram8_run0 :=
  box12266_15_gram8_run0_eq

def box12266_15_gram8 : Tree 12 := .close 4 0x43a6a37663a4a364
private theorem box12266_15_gram8_checked : box12266_15_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram8_run (by decide +kernel)

private def box12266_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364))).map Grid.toRows)
private def box12266_15_gram9_run0 : Option (Grid 12) := box12266_15_gram9_run0Rows.map Grid.ofRows
private theorem box12266_15_gram9_run0_eq : (box12266_15_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364)) = box12266_15_gram9_run0 := by decide +kernel

private theorem box12266_15_gram9_run : box12266_15_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364) = box12266_15_gram9_run0 :=
  box12266_15_gram9_run0_eq

def box12266_15_gram9 : Tree 12 := .close 4 0x43a6a37663a4a364
private theorem box12266_15_gram9_checked : box12266_15_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram9_run (by decide +kernel)

def box12266_15_gram7 : Tree 12 := .split 1 0xa394 4 6 (-187221046937460) box12266_15_gram8 box12266_15_gram9
private theorem box12266_15_gram7_checked : box12266_15_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram7_run box12266_15_gram7_left_eq box12266_15_gram7_right_eq box12266_15_gram8_checked box12266_15_gram9_checked

private def box12266_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram6_right.bind (run row12266Orientation.signs 7 0x74a6726342633240743070634031))).map Grid.toRows)
private def box12266_15_gram10_run0 : Option (Grid 12) := box12266_15_gram10_run0Rows.map Grid.ofRows
private theorem box12266_15_gram10_run0_eq : (box12266_15_gram6_right.bind (run row12266Orientation.signs 7 0x74a6726342633240743070634031)) = box12266_15_gram10_run0 := by decide +kernel

private theorem box12266_15_gram10_run : box12266_15_gram6_right.bind (run row12266Orientation.signs 7 0x74a6726342633240743070634031) = box12266_15_gram10_run0 :=
  box12266_15_gram10_run0_eq

private def box12266_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram10_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box12266_15_gram10_left : Option (Grid 12) := box12266_15_gram10_leftRows.map Grid.ofRows
private theorem box12266_15_gram10_left_eq : splitChild? row12266Orientation.signs box12266_15_gram10_run0 0 0 4 6 (-187221046937460) false = box12266_15_gram10_left := by decide +kernel

private def box12266_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram10_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box12266_15_gram10_right : Option (Grid 12) := box12266_15_gram10_rightRows.map Grid.ofRows
private theorem box12266_15_gram10_right_eq : splitChild? row12266Orientation.signs box12266_15_gram10_run0 0 0 4 6 (-187221046937460) true = box12266_15_gram10_right := by decide +kernel

private def box12266_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram10_left.bind (run row12266Orientation.signs 9 0x207372437043324074a6a796a96442633240))).map Grid.toRows)
private def box12266_15_gram11_run0 : Option (Grid 12) := box12266_15_gram11_run0Rows.map Grid.ofRows
private theorem box12266_15_gram11_run0_eq : (box12266_15_gram10_left.bind (run row12266Orientation.signs 9 0x207372437043324074a6a796a96442633240)) = box12266_15_gram11_run0 := by decide +kernel

private theorem box12266_15_gram11_run : box12266_15_gram10_left.bind (run row12266Orientation.signs 9 0x207372437043324074a6a796a96442633240) = box12266_15_gram11_run0 :=
  box12266_15_gram11_run0_eq

def box12266_15_gram11 : Tree 12 := .close 9 0x207372437043324074a6a796a96442633240
private theorem box12266_15_gram11_checked : box12266_15_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram11_run (by decide +kernel)

private def box12266_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram10_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043))).map Grid.toRows)
private def box12266_15_gram12_run0 : Option (Grid 12) := box12266_15_gram12_run0Rows.map Grid.ofRows
private theorem box12266_15_gram12_run0_eq : (box12266_15_gram10_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043)) = box12266_15_gram12_run0 := by decide +kernel

private theorem box12266_15_gram12_run : box12266_15_gram10_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043) = box12266_15_gram12_run0 :=
  box12266_15_gram12_run0_eq

def box12266_15_gram12 : Tree 12 := .close 6 0x704374a6a794a96470636043
private theorem box12266_15_gram12_checked : box12266_15_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram12_run (by decide +kernel)

def box12266_15_gram10 : Tree 12 := .split 7 0x74a6726342633240743070634031 4 6 (-187221046937460) box12266_15_gram11 box12266_15_gram12
private theorem box12266_15_gram10_checked : box12266_15_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram10_run box12266_15_gram10_left_eq box12266_15_gram10_right_eq box12266_15_gram11_checked box12266_15_gram12_checked

def box12266_15_gram6 : Tree 12 := .split 1 0xa376 3 4 (52354182665581) box12266_15_gram7 box12266_15_gram10
private theorem box12266_15_gram6_checked : box12266_15_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram6_run box12266_15_gram6_left_eq box12266_15_gram6_right_eq box12266_15_gram7_checked box12266_15_gram10_checked

private def box12266_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_15_gram13_run0 : Option (Grid 12) := box12266_15_gram13_run0Rows.map Grid.ofRows
private theorem box12266_15_gram13_run0_eq : (box12266_15_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_15_gram13_run0 := by decide +kernel

private theorem box12266_15_gram13_run : box12266_15_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_15_gram13_run0 :=
  box12266_15_gram13_run0_eq

private def box12266_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram13_run0 0 0 3 4 (52354182665581) false).map Grid.toRows)
private def box12266_15_gram13_left : Option (Grid 12) := box12266_15_gram13_leftRows.map Grid.ofRows
private theorem box12266_15_gram13_left_eq : splitChild? row12266Orientation.signs box12266_15_gram13_run0 0 0 3 4 (52354182665581) false = box12266_15_gram13_left := by decide +kernel

private def box12266_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram13_run0 0 0 3 4 (52354182665581) true).map Grid.toRows)
private def box12266_15_gram13_right : Option (Grid 12) := box12266_15_gram13_rightRows.map Grid.ofRows
private theorem box12266_15_gram13_right_eq : splitChild? row12266Orientation.signs box12266_15_gram13_run0 0 0 3 4 (52354182665581) true = box12266_15_gram13_right := by decide +kernel

private def box12266_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram13_left.bind (run row12266Orientation.signs 15 0x43a6a37663a4a36464a3a3424230321032a42130a37663a432a4a3944031))).map Grid.toRows)
private def box12266_15_gram14_run0 : Option (Grid 12) := box12266_15_gram14_run0Rows.map Grid.ofRows
private theorem box12266_15_gram14_run0_eq : (box12266_15_gram13_left.bind (run row12266Orientation.signs 15 0x43a6a37663a4a36464a3a3424230321032a42130a37663a432a4a3944031)) = box12266_15_gram14_run0 := by decide +kernel

private theorem box12266_15_gram14_run : box12266_15_gram13_left.bind (run row12266Orientation.signs 15 0x43a6a37663a4a36464a3a3424230321032a42130a37663a432a4a3944031) = box12266_15_gram14_run0 :=
  box12266_15_gram14_run0_eq

def box12266_15_gram14 : Tree 12 := .close 15 0x43a6a37663a4a36464a3a3424230321032a42130a37663a432a4a3944031
private theorem box12266_15_gram14_checked : box12266_15_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram14_run (by decide +kernel)

private def box12266_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram13_right.bind (run row12266Orientation.signs 3 0x3240a3944031))).map Grid.toRows)
private def box12266_15_gram15_run0 : Option (Grid 12) := box12266_15_gram15_run0Rows.map Grid.ofRows
private theorem box12266_15_gram15_run0_eq : (box12266_15_gram13_right.bind (run row12266Orientation.signs 3 0x3240a3944031)) = box12266_15_gram15_run0 := by decide +kernel

private theorem box12266_15_gram15_run : box12266_15_gram13_right.bind (run row12266Orientation.signs 3 0x3240a3944031) = box12266_15_gram15_run0 :=
  box12266_15_gram15_run0_eq

private def box12266_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram15_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box12266_15_gram15_left : Option (Grid 12) := box12266_15_gram15_leftRows.map Grid.ofRows
private theorem box12266_15_gram15_left_eq : splitChild? row12266Orientation.signs box12266_15_gram15_run0 0 0 4 6 (-187221046937460) false = box12266_15_gram15_left := by decide +kernel

private def box12266_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram15_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box12266_15_gram15_right : Option (Grid 12) := box12266_15_gram15_rightRows.map Grid.ofRows
private theorem box12266_15_gram15_right_eq : splitChild? row12266Orientation.signs box12266_15_gram15_run0 0 0 4 6 (-187221046937460) true = box12266_15_gram15_right := by decide +kernel

private def box12266_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram15_left.bind (run row12266Orientation.signs 16 0x72407230742072a9429642a3726342637043a342324074a692a6a7964296a964))).map Grid.toRows)
private def box12266_15_gram16_run0 : Option (Grid 12) := box12266_15_gram16_run0Rows.map Grid.ofRows
private theorem box12266_15_gram16_run0_eq : (box12266_15_gram15_left.bind (run row12266Orientation.signs 16 0x72407230742072a9429642a3726342637043a342324074a692a6a7964296a964)) = box12266_15_gram16_run0 := by decide +kernel

private theorem box12266_15_gram16_run : box12266_15_gram15_left.bind (run row12266Orientation.signs 16 0x72407230742072a9429642a3726342637043a342324074a692a6a7964296a964) = box12266_15_gram16_run0 :=
  box12266_15_gram16_run0_eq

def box12266_15_gram16 : Tree 12 := .close 16 0x72407230742072a9429642a3726342637043a342324074a692a6a7964296a964
private theorem box12266_15_gram16_checked : box12266_15_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram16_run (by decide +kernel)

private def box12266_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram15_right.bind (run row12266Orientation.signs 5 0x43a6a37663a4a364a342))).map Grid.toRows)
private def box12266_15_gram17_run0 : Option (Grid 12) := box12266_15_gram17_run0Rows.map Grid.ofRows
private theorem box12266_15_gram17_run0_eq : (box12266_15_gram15_right.bind (run row12266Orientation.signs 5 0x43a6a37663a4a364a342)) = box12266_15_gram17_run0 := by decide +kernel

private theorem box12266_15_gram17_run : box12266_15_gram15_right.bind (run row12266Orientation.signs 5 0x43a6a37663a4a364a342) = box12266_15_gram17_run0 :=
  box12266_15_gram17_run0_eq

def box12266_15_gram17 : Tree 12 := .close 5 0x43a6a37663a4a364a342
private theorem box12266_15_gram17_checked : box12266_15_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram17_run (by decide +kernel)

def box12266_15_gram15 : Tree 12 := .split 3 0x3240a3944031 4 6 (-187221046937460) box12266_15_gram16 box12266_15_gram17
private theorem box12266_15_gram15_checked : box12266_15_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram15_run box12266_15_gram15_left_eq box12266_15_gram15_right_eq box12266_15_gram16_checked box12266_15_gram17_checked

def box12266_15_gram13 : Tree 12 := .split 2 0x93a6a376 3 4 (52354182665581) box12266_15_gram14 box12266_15_gram15
private theorem box12266_15_gram13_checked : box12266_15_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram13_run box12266_15_gram13_left_eq box12266_15_gram13_right_eq box12266_15_gram14_checked box12266_15_gram15_checked

def box12266_15_gram5 : Tree 12 := .split 5 0x429692a642a6a796a964 3 6 (72610256770087) box12266_15_gram6 box12266_15_gram13
private theorem box12266_15_gram5_checked : box12266_15_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram5_run box12266_15_gram5_left_eq box12266_15_gram5_right_eq box12266_15_gram6_checked box12266_15_gram13_checked

private def box12266_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram4_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_15_gram18_run0 : Option (Grid 12) := box12266_15_gram18_run0Rows.map Grid.ofRows
private theorem box12266_15_gram18_run0_eq : (box12266_15_gram4_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_15_gram18_run0 := by decide +kernel

private theorem box12266_15_gram18_run : box12266_15_gram4_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_15_gram18_run0 :=
  box12266_15_gram18_run0_eq

private def box12266_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram18_run0 0 0 3 6 (72610256770087) false).map Grid.toRows)
private def box12266_15_gram18_left : Option (Grid 12) := box12266_15_gram18_leftRows.map Grid.ofRows
private theorem box12266_15_gram18_left_eq : splitChild? row12266Orientation.signs box12266_15_gram18_run0 0 0 3 6 (72610256770087) false = box12266_15_gram18_left := by decide +kernel

private def box12266_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram18_run0 0 0 3 6 (72610256770087) true).map Grid.toRows)
private def box12266_15_gram18_right : Option (Grid 12) := box12266_15_gram18_rightRows.map Grid.ofRows
private theorem box12266_15_gram18_right_eq : splitChild? row12266Orientation.signs box12266_15_gram18_run0 0 0 3 6 (72610256770087) true = box12266_15_gram18_right := by decide +kernel

private def box12266_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram18_left.bind (run row12266Orientation.signs 3 0x74a6a7b27263))).map Grid.toRows)
private def box12266_15_gram19_run0 : Option (Grid 12) := box12266_15_gram19_run0Rows.map Grid.ofRows
private theorem box12266_15_gram19_run0_eq : (box12266_15_gram18_left.bind (run row12266Orientation.signs 3 0x74a6a7b27263)) = box12266_15_gram19_run0 := by decide +kernel

private theorem box12266_15_gram19_run : box12266_15_gram18_left.bind (run row12266Orientation.signs 3 0x74a6a7b27263) = box12266_15_gram19_run0 :=
  box12266_15_gram19_run0_eq

private def box12266_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram19_run0 0 0 3 4 (52354182665581) false).map Grid.toRows)
private def box12266_15_gram19_left : Option (Grid 12) := box12266_15_gram19_leftRows.map Grid.ofRows
private theorem box12266_15_gram19_left_eq : splitChild? row12266Orientation.signs box12266_15_gram19_run0 0 0 3 4 (52354182665581) false = box12266_15_gram19_left := by decide +kernel

private def box12266_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram19_run0 0 0 3 4 (52354182665581) true).map Grid.toRows)
private def box12266_15_gram19_right : Option (Grid 12) := box12266_15_gram19_rightRows.map Grid.ofRows
private theorem box12266_15_gram19_right_eq : splitChild? row12266Orientation.signs box12266_15_gram19_run0 0 0 3 4 (52354182665581) true = box12266_15_gram19_right := by decide +kernel

private def box12266_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram19_left.bind (run row12266Orientation.signs 9 0x30744073704374a6a7947063604374314031))).map Grid.toRows)
private def box12266_15_gram20_run0 : Option (Grid 12) := box12266_15_gram20_run0Rows.map Grid.ofRows
private theorem box12266_15_gram20_run0_eq : (box12266_15_gram19_left.bind (run row12266Orientation.signs 9 0x30744073704374a6a7947063604374314031)) = box12266_15_gram20_run0 := by decide +kernel

private theorem box12266_15_gram20_run : box12266_15_gram19_left.bind (run row12266Orientation.signs 9 0x30744073704374a6a7947063604374314031) = box12266_15_gram20_run0 :=
  box12266_15_gram20_run0_eq

def box12266_15_gram20 : Tree 12 := .close 9 0x30744073704374a6a7947063604374314031
private theorem box12266_15_gram20_checked : box12266_15_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram20_run (by decide +kernel)

private def box12266_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram19_right.bind (run row12266Orientation.signs 5 0x30414073706360434031))).map Grid.toRows)
private def box12266_15_gram21_run0 : Option (Grid 12) := box12266_15_gram21_run0Rows.map Grid.ofRows
private theorem box12266_15_gram21_run0_eq : (box12266_15_gram19_right.bind (run row12266Orientation.signs 5 0x30414073706360434031)) = box12266_15_gram21_run0 := by decide +kernel

private theorem box12266_15_gram21_run : box12266_15_gram19_right.bind (run row12266Orientation.signs 5 0x30414073706360434031) = box12266_15_gram21_run0 :=
  box12266_15_gram21_run0_eq

def box12266_15_gram21 : Tree 12 := .close 5 0x30414073706360434031
private theorem box12266_15_gram21_checked : box12266_15_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram21_run (by decide +kernel)

def box12266_15_gram19 : Tree 12 := .split 3 0x74a6a7b27263 3 4 (52354182665581) box12266_15_gram20 box12266_15_gram21
private theorem box12266_15_gram19_checked : box12266_15_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram19_run box12266_15_gram19_left_eq box12266_15_gram19_right_eq box12266_15_gram20_checked box12266_15_gram21_checked

private def box12266_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram18_right.bind (run row12266Orientation.signs 12 0x63a4a36464a3a37663a4a364a39493a6a39493a6a376a394))).map Grid.toRows)
private def box12266_15_gram22_run0 : Option (Grid 12) := box12266_15_gram22_run0Rows.map Grid.ofRows
private theorem box12266_15_gram22_run0_eq : (box12266_15_gram18_right.bind (run row12266Orientation.signs 12 0x63a4a36464a3a37663a4a364a39493a6a39493a6a376a394)) = box12266_15_gram22_run0 := by decide +kernel

private theorem box12266_15_gram22_run : box12266_15_gram18_right.bind (run row12266Orientation.signs 12 0x63a4a36464a3a37663a4a364a39493a6a39493a6a376a394) = box12266_15_gram22_run0 :=
  box12266_15_gram22_run0_eq

def box12266_15_gram22 : Tree 12 := .close 12 0x63a4a36464a3a37663a4a364a39493a6a39493a6a376a394
private theorem box12266_15_gram22_checked : box12266_15_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram22_run (by decide +kernel)

def box12266_15_gram18 : Tree 12 := .split 1 0xa964 3 6 (72610256770087) box12266_15_gram19 box12266_15_gram22
private theorem box12266_15_gram18_checked : box12266_15_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram18_run box12266_15_gram18_left_eq box12266_15_gram18_right_eq box12266_15_gram19_checked box12266_15_gram22_checked

def box12266_15_gram4 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box12266_15_gram5 box12266_15_gram18
private theorem box12266_15_gram4_checked : box12266_15_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram4_run box12266_15_gram4_left_eq box12266_15_gram4_right_eq box12266_15_gram5_checked box12266_15_gram18_checked

private def box12266_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_15_gram23_run0 : Option (Grid 12) := box12266_15_gram23_run0Rows.map Grid.ofRows
private theorem box12266_15_gram23_run0_eq : (box12266_15_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_15_gram23_run0 := by decide +kernel

private theorem box12266_15_gram23_run : box12266_15_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_15_gram23_run0 :=
  box12266_15_gram23_run0_eq

private def box12266_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram23_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box12266_15_gram23_left : Option (Grid 12) := box12266_15_gram23_leftRows.map Grid.ofRows
private theorem box12266_15_gram23_left_eq : splitChild? row12266Orientation.signs box12266_15_gram23_run0 0 0 4 6 (-164743236225480) false = box12266_15_gram23_left := by decide +kernel

private def box12266_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram23_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box12266_15_gram23_right : Option (Grid 12) := box12266_15_gram23_rightRows.map Grid.ofRows
private theorem box12266_15_gram23_right_eq : splitChild? row12266Orientation.signs box12266_15_gram23_run0 0 0 4 6 (-164743236225480) true = box12266_15_gram23_right := by decide +kernel

private def box12266_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram23_left.bind (run row12266Orientation.signs 3 0x429692a6a964))).map Grid.toRows)
private def box12266_15_gram24_run0 : Option (Grid 12) := box12266_15_gram24_run0Rows.map Grid.ofRows
private theorem box12266_15_gram24_run0_eq : (box12266_15_gram23_left.bind (run row12266Orientation.signs 3 0x429692a6a964)) = box12266_15_gram24_run0 := by decide +kernel

private theorem box12266_15_gram24_run : box12266_15_gram23_left.bind (run row12266Orientation.signs 3 0x429692a6a964) = box12266_15_gram24_run0 :=
  box12266_15_gram24_run0_eq

private def box12266_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram24_run0 0 0 3 6 (72610256770087) false).map Grid.toRows)
private def box12266_15_gram24_left : Option (Grid 12) := box12266_15_gram24_leftRows.map Grid.ofRows
private theorem box12266_15_gram24_left_eq : splitChild? row12266Orientation.signs box12266_15_gram24_run0 0 0 3 6 (72610256770087) false = box12266_15_gram24_left := by decide +kernel

private def box12266_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram24_run0 0 0 3 6 (72610256770087) true).map Grid.toRows)
private def box12266_15_gram24_right : Option (Grid 12) := box12266_15_gram24_rightRows.map Grid.ofRows
private theorem box12266_15_gram24_right_eq : splitChild? row12266Orientation.signs box12266_15_gram24_run0 0 0 3 6 (72610256770087) true = box12266_15_gram24_right := by decide +kernel

private theorem box12266_15_gram25_run : box12266_15_gram24_left.bind (run row12266Orientation.signs 0 0x0) = box12266_15_gram24_left :=
  run_from_zero row12266Orientation.signs 0 box12266_15_gram24_left

private def box12266_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram24_left 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram25_left : Option (Grid 12) := box12266_15_gram25_leftRows.map Grid.ofRows
private theorem box12266_15_gram25_left_eq : splitChild? row12266Orientation.signs box12266_15_gram24_left 0 0 3 4 (97309804089540) false = box12266_15_gram25_left := by decide +kernel

private def box12266_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram24_left 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram25_right : Option (Grid 12) := box12266_15_gram25_rightRows.map Grid.ofRows
private theorem box12266_15_gram25_right_eq : splitChild? row12266Orientation.signs box12266_15_gram24_left 0 0 3 4 (97309804089540) true = box12266_15_gram25_right := by decide +kernel

private def box12266_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram25_left.bind (run row12266Orientation.signs 5 0x74a67430706360434031))).map Grid.toRows)
private def box12266_15_gram26_run0 : Option (Grid 12) := box12266_15_gram26_run0Rows.map Grid.ofRows
private theorem box12266_15_gram26_run0_eq : (box12266_15_gram25_left.bind (run row12266Orientation.signs 5 0x74a67430706360434031)) = box12266_15_gram26_run0 := by decide +kernel

private theorem box12266_15_gram26_run : box12266_15_gram25_left.bind (run row12266Orientation.signs 5 0x74a67430706360434031) = box12266_15_gram26_run0 :=
  box12266_15_gram26_run0_eq

private def box12266_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram26_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box12266_15_gram26_left : Option (Grid 12) := box12266_15_gram26_leftRows.map Grid.ofRows
private theorem box12266_15_gram26_left_eq : splitChild? row12266Orientation.signs box12266_15_gram26_run0 0 0 4 6 (-187221046937460) false = box12266_15_gram26_left := by decide +kernel

private def box12266_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram26_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box12266_15_gram26_right : Option (Grid 12) := box12266_15_gram26_rightRows.map Grid.ofRows
private theorem box12266_15_gram26_right_eq : splitChild? row12266Orientation.signs box12266_15_gram26_run0 0 0 4 6 (-187221046937460) true = box12266_15_gram26_right := by decide +kernel

private def box12266_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram26_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964))).map Grid.toRows)
private def box12266_15_gram27_run0 : Option (Grid 12) := box12266_15_gram27_run0Rows.map Grid.ofRows
private theorem box12266_15_gram27_run0_eq : (box12266_15_gram26_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964)) = box12266_15_gram27_run0 := by decide +kernel

private theorem box12266_15_gram27_run : box12266_15_gram26_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964) = box12266_15_gram27_run0 :=
  box12266_15_gram27_run0_eq

private def box12266_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram27_run0 0 0 3 6 (51243314361844) false).map Grid.toRows)
private def box12266_15_gram27_left : Option (Grid 12) := box12266_15_gram27_leftRows.map Grid.ofRows
private theorem box12266_15_gram27_left_eq : splitChild? row12266Orientation.signs box12266_15_gram27_run0 0 0 3 6 (51243314361844) false = box12266_15_gram27_left := by decide +kernel

private def box12266_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram27_run0 0 0 3 6 (51243314361844) true).map Grid.toRows)
private def box12266_15_gram27_right : Option (Grid 12) := box12266_15_gram27_rightRows.map Grid.ofRows
private theorem box12266_15_gram27_right_eq : splitChild? row12266Orientation.signs box12266_15_gram27_run0 0 0 3 6 (51243314361844) true = box12266_15_gram27_right := by decide +kernel

private def box12266_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram27_left.bind (run row12266Orientation.signs 5 0x70434310407370636043))).map Grid.toRows)
private def box12266_15_gram28_run0 : Option (Grid 12) := box12266_15_gram28_run0Rows.map Grid.ofRows
private theorem box12266_15_gram28_run0_eq : (box12266_15_gram27_left.bind (run row12266Orientation.signs 5 0x70434310407370636043)) = box12266_15_gram28_run0 := by decide +kernel

private theorem box12266_15_gram28_run : box12266_15_gram27_left.bind (run row12266Orientation.signs 5 0x70434310407370636043) = box12266_15_gram28_run0 :=
  box12266_15_gram28_run0_eq

def box12266_15_gram28 : Tree 12 := .close 5 0x70434310407370636043
private theorem box12266_15_gram28_checked : box12266_15_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram28_run (by decide +kernel)

private def box12266_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram27_right.bind (run row12266Orientation.signs 9 0xa243a34232404296a3769274726342633240))).map Grid.toRows)
private def box12266_15_gram29_run0 : Option (Grid 12) := box12266_15_gram29_run0Rows.map Grid.ofRows
private theorem box12266_15_gram29_run0_eq : (box12266_15_gram27_right.bind (run row12266Orientation.signs 9 0xa243a34232404296a3769274726342633240)) = box12266_15_gram29_run0 := by decide +kernel

private theorem box12266_15_gram29_run : box12266_15_gram27_right.bind (run row12266Orientation.signs 9 0xa243a34232404296a3769274726342633240) = box12266_15_gram29_run0 :=
  box12266_15_gram29_run0_eq

def box12266_15_gram29 : Tree 12 := .close 9 0xa243a34232404296a3769274726342633240
private theorem box12266_15_gram29_checked : box12266_15_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram29_run (by decide +kernel)

def box12266_15_gram27 : Tree 12 := .split 5 0x429674a692a6a796a964 3 6 (51243314361844) box12266_15_gram28 box12266_15_gram29
private theorem box12266_15_gram27_checked : box12266_15_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram27_run box12266_15_gram27_left_eq box12266_15_gram27_right_eq box12266_15_gram28_checked box12266_15_gram29_checked

private def box12266_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram26_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043))).map Grid.toRows)
private def box12266_15_gram30_run0 : Option (Grid 12) := box12266_15_gram30_run0Rows.map Grid.ofRows
private theorem box12266_15_gram30_run0_eq : (box12266_15_gram26_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043)) = box12266_15_gram30_run0 := by decide +kernel

private theorem box12266_15_gram30_run : box12266_15_gram26_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043) = box12266_15_gram30_run0 :=
  box12266_15_gram30_run0_eq

def box12266_15_gram30 : Tree 12 := .close 6 0x704374a6a794a96470636043
private theorem box12266_15_gram30_checked : box12266_15_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram30_run (by decide +kernel)

def box12266_15_gram26 : Tree 12 := .split 5 0x74a67430706360434031 4 6 (-187221046937460) box12266_15_gram27 box12266_15_gram30
private theorem box12266_15_gram26_checked : box12266_15_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram26_run box12266_15_gram26_left_eq box12266_15_gram26_right_eq box12266_15_gram27_checked box12266_15_gram30_checked

private def box12266_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram25_right.bind (run row12266Orientation.signs 30 0x706360436032324042314031213043104031324043104231403132402130431042314031324043104231403132402130431042314031324043104031))).map Grid.toRows)
private def box12266_15_gram31_run0 : Option (Grid 12) := box12266_15_gram31_run0Rows.map Grid.ofRows
private theorem box12266_15_gram31_run0_eq : (box12266_15_gram25_right.bind (run row12266Orientation.signs 30 0x706360436032324042314031213043104031324043104231403132402130431042314031324043104231403132402130431042314031324043104031)) = box12266_15_gram31_run0 := by decide +kernel

private theorem box12266_15_gram31_run : box12266_15_gram25_right.bind (run row12266Orientation.signs 30 0x706360436032324042314031213043104031324043104231403132402130431042314031324043104231403132402130431042314031324043104031) = box12266_15_gram31_run0 :=
  box12266_15_gram31_run0_eq

private def box12266_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram31_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box12266_15_gram31_left : Option (Grid 12) := box12266_15_gram31_leftRows.map Grid.ofRows
private theorem box12266_15_gram31_left_eq : splitChild? row12266Orientation.signs box12266_15_gram31_run0 0 0 4 6 (-187221046937460) false = box12266_15_gram31_left := by decide +kernel

private def box12266_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram31_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box12266_15_gram31_right : Option (Grid 12) := box12266_15_gram31_rightRows.map Grid.ofRows
private theorem box12266_15_gram31_right_eq : splitChild? row12266Orientation.signs box12266_15_gram31_run0 0 0 4 6 (-187221046937460) true = box12266_15_gram31_right := by decide +kernel

private def box12266_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram31_left.bind (run row12266Orientation.signs 32 0x1073714370437430709490629271724074a670949174914393629062a7423240743074a642967094927472639062a7426032423132407430213042967094927472636043906242313240743021304296324074a692a6a7964296a964))).map Grid.toRows)
private def box12266_15_gram32_run0 : Option (Grid 12) := box12266_15_gram32_run0Rows.map Grid.ofRows
private theorem box12266_15_gram32_run0_eq : (box12266_15_gram31_left.bind (run row12266Orientation.signs 32 0x1073714370437430709490629271724074a670949174914393629062a7423240743074a642967094927472639062a7426032423132407430213042967094927472636043906242313240743021304296324074a692a6a7964296a964)) = box12266_15_gram32_run0 := by decide +kernel

private def box12266_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram32_run0.bind (run row12266Orientation.signs 14 0x1073714370437430709490629271724074a670949174914393629062))).map Grid.toRows)
private def box12266_15_gram32_run32 : Option (Grid 12) := box12266_15_gram32_run32Rows.map Grid.ofRows
private theorem box12266_15_gram32_run32_eq : (box12266_15_gram32_run0.bind (run row12266Orientation.signs 14 0x1073714370437430709490629271724074a670949174914393629062)) = box12266_15_gram32_run32 := by decide +kernel

private theorem box12266_15_gram32_run : box12266_15_gram31_left.bind (run row12266Orientation.signs 46 0x1073714370437430709490629271724074a670949174914393629062a7423240743074a642967094927472639062a7426032423132407430213042967094927472636043906242313240743021304296324074a692a6a7964296a964) = box12266_15_gram32_run32 :=
  run_from_eq row12266Orientation.signs 32 14 0x1073714370437430709490629271724074a670949174914393629062a7423240743074a642967094927472639062a7426032423132407430213042967094927472636043906242313240743021304296324074a692a6a7964296a964 box12266_15_gram32_run0_eq (box12266_15_gram32_run32_eq)

def box12266_15_gram32 : Tree 12 := .close 46 0x1073714370437430709490629271724074a670949174914393629062a7423240743074a642967094927472639062a7426032423132407430213042967094927472636043906242313240743021304296324074a692a6a7964296a964
private theorem box12266_15_gram32_checked : box12266_15_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram32_run (by decide +kernel)

private def box12266_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram31_right.bind (run row12266Orientation.signs 7 0x704374a6a794a964706360437430))).map Grid.toRows)
private def box12266_15_gram33_run0 : Option (Grid 12) := box12266_15_gram33_run0Rows.map Grid.ofRows
private theorem box12266_15_gram33_run0_eq : (box12266_15_gram31_right.bind (run row12266Orientation.signs 7 0x704374a6a794a964706360437430)) = box12266_15_gram33_run0 := by decide +kernel

private theorem box12266_15_gram33_run : box12266_15_gram31_right.bind (run row12266Orientation.signs 7 0x704374a6a794a964706360437430) = box12266_15_gram33_run0 :=
  box12266_15_gram33_run0_eq

def box12266_15_gram33 : Tree 12 := .close 7 0x704374a6a794a964706360437430
private theorem box12266_15_gram33_checked : box12266_15_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram33_run (by decide +kernel)

def box12266_15_gram31 : Tree 12 := .split 30 0x706360436032324042314031213043104031324043104231403132402130431042314031324043104231403132402130431042314031324043104031 4 6 (-187221046937460) box12266_15_gram32 box12266_15_gram33
private theorem box12266_15_gram31_checked : box12266_15_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram31_run box12266_15_gram31_left_eq box12266_15_gram31_right_eq box12266_15_gram32_checked box12266_15_gram33_checked

def box12266_15_gram25 : Tree 12 := .split 0 0x0 3 4 (97309804089540) box12266_15_gram26 box12266_15_gram31
private theorem box12266_15_gram25_checked : box12266_15_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram25_run box12266_15_gram25_left_eq box12266_15_gram25_right_eq box12266_15_gram26_checked box12266_15_gram31_checked

private def box12266_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram24_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_15_gram34_run0 : Option (Grid 12) := box12266_15_gram34_run0Rows.map Grid.ofRows
private theorem box12266_15_gram34_run0_eq : (box12266_15_gram24_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_15_gram34_run0 := by decide +kernel

private theorem box12266_15_gram34_run : box12266_15_gram24_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_15_gram34_run0 :=
  box12266_15_gram34_run0_eq

private def box12266_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram34_run0 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram34_left : Option (Grid 12) := box12266_15_gram34_leftRows.map Grid.ofRows
private theorem box12266_15_gram34_left_eq : splitChild? row12266Orientation.signs box12266_15_gram34_run0 0 0 3 4 (97309804089540) false = box12266_15_gram34_left := by decide +kernel

private def box12266_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram34_run0 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram34_right : Option (Grid 12) := box12266_15_gram34_rightRows.map Grid.ofRows
private theorem box12266_15_gram34_right_eq : splitChild? row12266Orientation.signs box12266_15_gram34_run0 0 0 3 4 (97309804089540) true = box12266_15_gram34_right := by decide +kernel

private def box12266_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram34_left.bind (run row12266Orientation.signs 18 0x93a6a376a7327263a342423132402130423132402130423132402130a394426340313240))).map Grid.toRows)
private def box12266_15_gram35_run0 : Option (Grid 12) := box12266_15_gram35_run0Rows.map Grid.ofRows
private theorem box12266_15_gram35_run0_eq : (box12266_15_gram34_left.bind (run row12266Orientation.signs 18 0x93a6a376a7327263a342423132402130423132402130423132402130a394426340313240)) = box12266_15_gram35_run0 := by decide +kernel

private theorem box12266_15_gram35_run : box12266_15_gram34_left.bind (run row12266Orientation.signs 18 0x93a6a376a7327263a342423132402130423132402130423132402130a394426340313240) = box12266_15_gram35_run0 :=
  box12266_15_gram35_run0_eq

private def box12266_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram35_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box12266_15_gram35_left : Option (Grid 12) := box12266_15_gram35_leftRows.map Grid.ofRows
private theorem box12266_15_gram35_left_eq : splitChild? row12266Orientation.signs box12266_15_gram35_run0 0 0 4 6 (-187221046937460) false = box12266_15_gram35_left := by decide +kernel

private def box12266_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram35_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box12266_15_gram35_right : Option (Grid 12) := box12266_15_gram35_rightRows.map Grid.ofRows
private theorem box12266_15_gram35_right_eq : splitChild? row12266Orientation.signs box12266_15_gram35_run0 0 0 4 6 (-187221046937460) true = box12266_15_gram35_right := by decide +kernel

private def box12266_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram35_left.bind (run row12266Orientation.signs 12 0x4320429632a492a342a3a34293a64296a37692a6a796a964))).map Grid.toRows)
private def box12266_15_gram36_run0 : Option (Grid 12) := box12266_15_gram36_run0Rows.map Grid.ofRows
private theorem box12266_15_gram36_run0_eq : (box12266_15_gram35_left.bind (run row12266Orientation.signs 12 0x4320429632a492a342a3a34293a64296a37692a6a796a964)) = box12266_15_gram36_run0 := by decide +kernel

private theorem box12266_15_gram36_run : box12266_15_gram35_left.bind (run row12266Orientation.signs 12 0x4320429632a492a342a3a34293a64296a37692a6a796a964) = box12266_15_gram36_run0 :=
  box12266_15_gram36_run0_eq

def box12266_15_gram36 : Tree 12 := .close 12 0x4320429632a492a342a3a34293a64296a37692a6a796a964
private theorem box12266_15_gram36_checked : box12266_15_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram36_run (by decide +kernel)

private def box12266_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram35_right.bind (run row12266Orientation.signs 29 0x207372437043427132407430213074a642964276726370636043a7326032324072a974a692a6a7964296a376a394a9647263a732423132402130))).map Grid.toRows)
private def box12266_15_gram37_run0 : Option (Grid 12) := box12266_15_gram37_run0Rows.map Grid.ofRows
private theorem box12266_15_gram37_run0_eq : (box12266_15_gram35_right.bind (run row12266Orientation.signs 29 0x207372437043427132407430213074a642964276726370636043a7326032324072a974a692a6a7964296a376a394a9647263a732423132402130)) = box12266_15_gram37_run0 := by decide +kernel

private theorem box12266_15_gram37_run : box12266_15_gram35_right.bind (run row12266Orientation.signs 29 0x207372437043427132407430213074a642964276726370636043a7326032324072a974a692a6a7964296a376a394a9647263a732423132402130) = box12266_15_gram37_run0 :=
  box12266_15_gram37_run0_eq

def box12266_15_gram37 : Tree 12 := .close 29 0x207372437043427132407430213074a642964276726370636043a7326032324072a974a692a6a7964296a376a394a9647263a732423132402130
private theorem box12266_15_gram37_checked : box12266_15_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram37_run (by decide +kernel)

def box12266_15_gram35 : Tree 12 := .split 18 0x93a6a376a7327263a342423132402130423132402130423132402130a394426340313240 4 6 (-187221046937460) box12266_15_gram36 box12266_15_gram37
private theorem box12266_15_gram35_checked : box12266_15_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram35_run box12266_15_gram35_left_eq box12266_15_gram35_right_eq box12266_15_gram36_checked box12266_15_gram37_checked

private def box12266_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram34_right.bind (run row12266Orientation.signs 32 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a37672639243a7324231403132402130431074a693a6a3767263a342a732423140313240213043107263a34242314031324021304310a39442634031324043104031))).map Grid.toRows)
private def box12266_15_gram38_run0 : Option (Grid 12) := box12266_15_gram38_run0Rows.map Grid.ofRows
private theorem box12266_15_gram38_run0_eq : (box12266_15_gram34_right.bind (run row12266Orientation.signs 32 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a37672639243a7324231403132402130431074a693a6a3767263a342a732423140313240213043107263a34242314031324021304310a39442634031324043104031)) = box12266_15_gram38_run0 := by decide +kernel

private def box12266_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram38_run0.bind (run row12266Orientation.signs 18 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a376))).map Grid.toRows)
private def box12266_15_gram38_run32 : Option (Grid 12) := box12266_15_gram38_run32Rows.map Grid.ofRows
private theorem box12266_15_gram38_run32_eq : (box12266_15_gram38_run0.bind (run row12266Orientation.signs 18 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a376)) = box12266_15_gram38_run32 := by decide +kernel

private theorem box12266_15_gram38_run : box12266_15_gram34_right.bind (run row12266Orientation.signs 50 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a37672639243a7324231403132402130431074a693a6a3767263a342a732423140313240213043107263a34242314031324021304310a39442634031324043104031) = box12266_15_gram38_run32 :=
  run_from_eq row12266Orientation.signs 32 18 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a37672639243a7324231403132402130431074a693a6a3767263a342a732423140313240213043107263a34242314031324021304310a39442634031324043104031 box12266_15_gram38_run0_eq (box12266_15_gram38_run32_eq)

def box12266_15_gram38 : Tree 12 := .close 50 0x3276729442a3a243a3427432324074a64296a376927442a37263a732743232404296a37672639243a7324231403132402130431074a693a6a3767263a342a732423140313240213043107263a34242314031324021304310a39442634031324043104031
private theorem box12266_15_gram38_checked : box12266_15_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram38_run (by decide +kernel)

def box12266_15_gram34 : Tree 12 := .split 1 0xa376 3 4 (97309804089540) box12266_15_gram35 box12266_15_gram38
private theorem box12266_15_gram34_checked : box12266_15_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram34_run box12266_15_gram34_left_eq box12266_15_gram34_right_eq box12266_15_gram35_checked box12266_15_gram38_checked

def box12266_15_gram24 : Tree 12 := .split 3 0x429692a6a964 3 6 (72610256770087) box12266_15_gram25 box12266_15_gram34
private theorem box12266_15_gram24_checked : box12266_15_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram24_run box12266_15_gram24_left_eq box12266_15_gram24_right_eq box12266_15_gram25_checked box12266_15_gram34_checked

private def box12266_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram23_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_15_gram39_run0 : Option (Grid 12) := box12266_15_gram39_run0Rows.map Grid.ofRows
private theorem box12266_15_gram39_run0_eq : (box12266_15_gram23_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_15_gram39_run0 := by decide +kernel

private theorem box12266_15_gram39_run : box12266_15_gram23_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_15_gram39_run0 :=
  box12266_15_gram39_run0_eq

private def box12266_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram39_run0 0 0 3 6 (72610256770087) false).map Grid.toRows)
private def box12266_15_gram39_left : Option (Grid 12) := box12266_15_gram39_leftRows.map Grid.ofRows
private theorem box12266_15_gram39_left_eq : splitChild? row12266Orientation.signs box12266_15_gram39_run0 0 0 3 6 (72610256770087) false = box12266_15_gram39_left := by decide +kernel

private def box12266_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram39_run0 0 0 3 6 (72610256770087) true).map Grid.toRows)
private def box12266_15_gram39_right : Option (Grid 12) := box12266_15_gram39_rightRows.map Grid.ofRows
private theorem box12266_15_gram39_right_eq : splitChild? row12266Orientation.signs box12266_15_gram39_run0 0 0 3 6 (72610256770087) true = box12266_15_gram39_right := by decide +kernel

private def box12266_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram39_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a79474a6743070636043))).map Grid.toRows)
private def box12266_15_gram40_run0 : Option (Grid 12) := box12266_15_gram40_run0Rows.map Grid.ofRows
private theorem box12266_15_gram40_run0_eq : (box12266_15_gram39_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a79474a6743070636043)) = box12266_15_gram40_run0 := by decide +kernel

private theorem box12266_15_gram40_run : box12266_15_gram39_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a79474a6743070636043) = box12266_15_gram40_run0 :=
  box12266_15_gram40_run0_eq

private def box12266_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram40_run0 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram40_left : Option (Grid 12) := box12266_15_gram40_leftRows.map Grid.ofRows
private theorem box12266_15_gram40_left_eq : splitChild? row12266Orientation.signs box12266_15_gram40_run0 0 0 3 4 (97309804089540) false = box12266_15_gram40_left := by decide +kernel

private def box12266_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram40_run0 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram40_right : Option (Grid 12) := box12266_15_gram40_rightRows.map Grid.ofRows
private theorem box12266_15_gram40_right_eq : splitChild? row12266Orientation.signs box12266_15_gram40_run0 0 0 3 4 (97309804089540) true = box12266_15_gram40_right := by decide +kernel

private def box12266_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram40_left.bind (run row12266Orientation.signs 1 0x7043))).map Grid.toRows)
private def box12266_15_gram41_run0 : Option (Grid 12) := box12266_15_gram41_run0Rows.map Grid.ofRows
private theorem box12266_15_gram41_run0_eq : (box12266_15_gram40_left.bind (run row12266Orientation.signs 1 0x7043)) = box12266_15_gram41_run0 := by decide +kernel

private theorem box12266_15_gram41_run : box12266_15_gram40_left.bind (run row12266Orientation.signs 1 0x7043) = box12266_15_gram41_run0 :=
  box12266_15_gram41_run0_eq

def box12266_15_gram41 : Tree 12 := .close 1 0x7043
private theorem box12266_15_gram41_checked : box12266_15_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram41_run (by decide +kernel)

private def box12266_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram40_right.bind (run row12266Orientation.signs 5 0x70434310706360434031))).map Grid.toRows)
private def box12266_15_gram42_run0 : Option (Grid 12) := box12266_15_gram42_run0Rows.map Grid.ofRows
private theorem box12266_15_gram42_run0_eq : (box12266_15_gram40_right.bind (run row12266Orientation.signs 5 0x70434310706360434031)) = box12266_15_gram42_run0 := by decide +kernel

private theorem box12266_15_gram42_run : box12266_15_gram40_right.bind (run row12266Orientation.signs 5 0x70434310706360434031) = box12266_15_gram42_run0 :=
  box12266_15_gram42_run0_eq

def box12266_15_gram42 : Tree 12 := .close 5 0x70434310706360434031
private theorem box12266_15_gram42_checked : box12266_15_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram42_run (by decide +kernel)

def box12266_15_gram40 : Tree 12 := .split 8 0x74a6a79474a6a79474a6743070636043 3 4 (97309804089540) box12266_15_gram41 box12266_15_gram42
private theorem box12266_15_gram40_checked : box12266_15_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram40_run box12266_15_gram40_left_eq box12266_15_gram40_right_eq box12266_15_gram41_checked box12266_15_gram42_checked

private def box12266_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram39_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_15_gram43_run0 : Option (Grid 12) := box12266_15_gram43_run0Rows.map Grid.ofRows
private theorem box12266_15_gram43_run0_eq : (box12266_15_gram39_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_15_gram43_run0 := by decide +kernel

private theorem box12266_15_gram43_run : box12266_15_gram39_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_15_gram43_run0 :=
  box12266_15_gram43_run0_eq

private def box12266_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram43_run0 0 0 3 4 (97309804089540) false).map Grid.toRows)
private def box12266_15_gram43_left : Option (Grid 12) := box12266_15_gram43_leftRows.map Grid.ofRows
private theorem box12266_15_gram43_left_eq : splitChild? row12266Orientation.signs box12266_15_gram43_run0 0 0 3 4 (97309804089540) false = box12266_15_gram43_left := by decide +kernel

private def box12266_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram43_run0 0 0 3 4 (97309804089540) true).map Grid.toRows)
private def box12266_15_gram43_right : Option (Grid 12) := box12266_15_gram43_rightRows.map Grid.ofRows
private theorem box12266_15_gram43_right_eq : splitChild? row12266Orientation.signs box12266_15_gram43_run0 0 0 3 4 (97309804089540) true = box12266_15_gram43_right := by decide +kernel

private def box12266_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram43_left.bind (run row12266Orientation.signs 2 0xa3944031))).map Grid.toRows)
private def box12266_15_gram44_run0 : Option (Grid 12) := box12266_15_gram44_run0Rows.map Grid.ofRows
private theorem box12266_15_gram44_run0_eq : (box12266_15_gram43_left.bind (run row12266Orientation.signs 2 0xa3944031)) = box12266_15_gram44_run0 := by decide +kernel

private theorem box12266_15_gram44_run : box12266_15_gram43_left.bind (run row12266Orientation.signs 2 0xa3944031) = box12266_15_gram44_run0 :=
  box12266_15_gram44_run0_eq

private def box12266_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram44_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box12266_15_gram44_left : Option (Grid 12) := box12266_15_gram44_leftRows.map Grid.ofRows
private theorem box12266_15_gram44_left_eq : splitChild? row12266Orientation.signs box12266_15_gram44_run0 0 0 4 6 (-142265425513501) false = box12266_15_gram44_left := by decide +kernel

private def box12266_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram44_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box12266_15_gram44_right : Option (Grid 12) := box12266_15_gram44_rightRows.map Grid.ofRows
private theorem box12266_15_gram44_right_eq : splitChild? row12266Orientation.signs box12266_15_gram44_run0 0 0 4 6 (-142265425513501) true = box12266_15_gram44_right := by decide +kernel

private def box12266_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram44_left.bind (run row12266Orientation.signs 22 0x743242717240324074a642969274a732423174302130427672637063604360323240429674a692a6a964a364))).map Grid.toRows)
private def box12266_15_gram45_run0 : Option (Grid 12) := box12266_15_gram45_run0Rows.map Grid.ofRows
private theorem box12266_15_gram45_run0_eq : (box12266_15_gram44_left.bind (run row12266Orientation.signs 22 0x743242717240324074a642969274a732423174302130427672637063604360323240429674a692a6a964a364)) = box12266_15_gram45_run0 := by decide +kernel

private theorem box12266_15_gram45_run : box12266_15_gram44_left.bind (run row12266Orientation.signs 22 0x743242717240324074a642969274a732423174302130427672637063604360323240429674a692a6a964a364) = box12266_15_gram45_run0 :=
  box12266_15_gram45_run0_eq

def box12266_15_gram45 : Tree 12 := .close 22 0x743242717240324074a642969274a732423174302130427672637063604360323240429674a692a6a964a364
private theorem box12266_15_gram45_checked : box12266_15_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram45_run (by decide +kernel)

private def box12266_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram44_right.bind (run row12266Orientation.signs 27 0xa342427172614231324021406130213063a774a6a3764276a794619491747263426391433260743074a693a64296a964a36470636043))).map Grid.toRows)
private def box12266_15_gram46_run0 : Option (Grid 12) := box12266_15_gram46_run0Rows.map Grid.ofRows
private theorem box12266_15_gram46_run0_eq : (box12266_15_gram44_right.bind (run row12266Orientation.signs 27 0xa342427172614231324021406130213063a774a6a3764276a794619491747263426391433260743074a693a64296a964a36470636043)) = box12266_15_gram46_run0 := by decide +kernel

private theorem box12266_15_gram46_run : box12266_15_gram44_right.bind (run row12266Orientation.signs 27 0xa342427172614231324021406130213063a774a6a3764276a794619491747263426391433260743074a693a64296a964a36470636043) = box12266_15_gram46_run0 :=
  box12266_15_gram46_run0_eq

def box12266_15_gram46 : Tree 12 := .close 27 0xa342427172614231324021406130213063a774a6a3764276a794619491747263426391433260743074a693a64296a964a36470636043
private theorem box12266_15_gram46_checked : box12266_15_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram46_run (by decide +kernel)

def box12266_15_gram44 : Tree 12 := .split 2 0xa3944031 4 6 (-142265425513501) box12266_15_gram45 box12266_15_gram46
private theorem box12266_15_gram44_checked : box12266_15_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram44_run box12266_15_gram44_left_eq box12266_15_gram44_right_eq box12266_15_gram45_checked box12266_15_gram46_checked

private def box12266_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram43_right.bind (run row12266Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box12266_15_gram47_run0 : Option (Grid 12) := box12266_15_gram47_run0Rows.map Grid.ofRows
private theorem box12266_15_gram47_run0_eq : (box12266_15_gram43_right.bind (run row12266Orientation.signs 3 0x403143104031)) = box12266_15_gram47_run0 := by decide +kernel

private theorem box12266_15_gram47_run : box12266_15_gram43_right.bind (run row12266Orientation.signs 3 0x403143104031) = box12266_15_gram47_run0 :=
  box12266_15_gram47_run0_eq

private def box12266_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram47_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box12266_15_gram47_left : Option (Grid 12) := box12266_15_gram47_leftRows.map Grid.ofRows
private theorem box12266_15_gram47_left_eq : splitChild? row12266Orientation.signs box12266_15_gram47_run0 0 0 4 6 (-142265425513501) false = box12266_15_gram47_left := by decide +kernel

private def box12266_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_15_gram47_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box12266_15_gram47_right : Option (Grid 12) := box12266_15_gram47_rightRows.map Grid.ofRows
private theorem box12266_15_gram47_right_eq : splitChild? row12266Orientation.signs box12266_15_gram47_run0 0 0 4 6 (-142265425513501) true = box12266_15_gram47_right := by decide +kernel

private def box12266_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram47_left.bind (run row12266Orientation.signs 22 0x74327240324074a6429672639243a732423132402130a39472637063604360324231324093a6429692a6a964))).map Grid.toRows)
private def box12266_15_gram48_run0 : Option (Grid 12) := box12266_15_gram48_run0Rows.map Grid.ofRows
private theorem box12266_15_gram48_run0_eq : (box12266_15_gram47_left.bind (run row12266Orientation.signs 22 0x74327240324074a6429672639243a732423132402130a39472637063604360324231324093a6429692a6a964)) = box12266_15_gram48_run0 := by decide +kernel

private theorem box12266_15_gram48_run : box12266_15_gram47_left.bind (run row12266Orientation.signs 22 0x74327240324074a6429672639243a732423132402130a39472637063604360324231324093a6429692a6a964) = box12266_15_gram48_run0 :=
  box12266_15_gram48_run0_eq

def box12266_15_gram48 : Tree 12 := .close 22 0x74327240324074a6429672639243a732423132402130a39472637063604360324231324093a6429692a6a964
private theorem box12266_15_gram48_checked : box12266_15_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box12266_15_gram48_run (by decide +kernel)

private def box12266_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_15_gram47_right.bind (run row12266Orientation.signs 9 0x604360324031436032606340604340314310))).map Grid.toRows)
private def box12266_15_gram49_run0 : Option (Grid 12) := box12266_15_gram49_run0Rows.map Grid.ofRows
private theorem box12266_15_gram49_run0_eq : (box12266_15_gram47_right.bind (run row12266Orientation.signs 9 0x604360324031436032606340604340314310)) = box12266_15_gram49_run0 := by decide +kernel

private theorem box12266_15_gram49_run : box12266_15_gram47_right.bind (run row12266Orientation.signs 9 0x604360324031436032606340604340314310) = box12266_15_gram49_run0 :=
  box12266_15_gram49_run0_eq

def box12266_15_gram49 : Tree 12 := .close 9 0x604360324031436032606340604340314310
private theorem box12266_15_gram49_checked : box12266_15_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box12266_15_gram49_run (by decide +kernel)

def box12266_15_gram47 : Tree 12 := .split 3 0x403143104031 4 6 (-142265425513501) box12266_15_gram48 box12266_15_gram49
private theorem box12266_15_gram47_checked : box12266_15_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram47_run box12266_15_gram47_left_eq box12266_15_gram47_right_eq box12266_15_gram48_checked box12266_15_gram49_checked

def box12266_15_gram43 : Tree 12 := .split 2 0x93a6a376 3 4 (97309804089540) box12266_15_gram44 box12266_15_gram47
private theorem box12266_15_gram43_checked : box12266_15_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram43_run box12266_15_gram43_left_eq box12266_15_gram43_right_eq box12266_15_gram44_checked box12266_15_gram47_checked

def box12266_15_gram39 : Tree 12 := .split 1 0xa964 3 6 (72610256770087) box12266_15_gram40 box12266_15_gram43
private theorem box12266_15_gram39_checked : box12266_15_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram39_run box12266_15_gram39_left_eq box12266_15_gram39_right_eq box12266_15_gram40_checked box12266_15_gram43_checked

def box12266_15_gram23 : Tree 12 := .split 1 0x4031 4 6 (-164743236225480) box12266_15_gram24 box12266_15_gram39
private theorem box12266_15_gram23_checked : box12266_15_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_15_gram23_run box12266_15_gram23_left_eq box12266_15_gram23_right_eq box12266_15_gram24_checked box12266_15_gram39_checked

def box12266_15_gram3 : Tree 12 := .split 0 0x0 3 4 (74831993377561) box12266_15_gram4 box12266_15_gram23
theorem box12266_15_gram3_checked : box12266_15_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_15_gram3_run box12266_15_gram3_left_eq box12266_15_gram3_right_eq box12266_15_gram4_checked box12266_15_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
