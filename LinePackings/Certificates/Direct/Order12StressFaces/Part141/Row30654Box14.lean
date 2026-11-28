module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30654_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30654_14_start : Option (Grid 12) := box30654_14_startRows.map Grid.ofRows
private theorem box30654_14_start_eq : (some (angleStart row30654Pattern row30654Cuts (208959985835573, 209329421742506))) = box30654_14_start := by decide +kernel

private def box30654_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_start.bind (run row30654Orientation.signs 4 0x53b842a7b47376a2))).map Grid.toRows)
private def box30654_14_gram0_run0 : Option (Grid 12) := box30654_14_gram0_run0Rows.map Grid.ofRows
private theorem box30654_14_gram0_run0_eq : (box30654_14_start.bind (run row30654Orientation.signs 4 0x53b842a7b47376a2)) = box30654_14_gram0_run0 := by decide +kernel

private theorem box30654_14_gram0_run : box30654_14_start.bind (run row30654Orientation.signs 4 0x53b842a7b47376a2) = box30654_14_gram0_run0 :=
  box30654_14_gram0_run0_eq

private def box30654_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram0_run0 0 0 6 7 (115280204358797) false).map Grid.toRows)
private def box30654_14_gram0_left : Option (Grid 12) := box30654_14_gram0_leftRows.map Grid.ofRows
private theorem box30654_14_gram0_left_eq : splitChild? row30654Orientation.signs box30654_14_gram0_run0 0 0 6 7 (115280204358797) false = box30654_14_gram0_left := by decide +kernel

private def box30654_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram0_run0 0 0 6 7 (115280204358797) true).map Grid.toRows)
private def box30654_14_gram0_right : Option (Grid 12) := box30654_14_gram0_rightRows.map Grid.ofRows
private theorem box30654_14_gram0_right_eq : splitChild? row30654Orientation.signs box30654_14_gram0_run0 0 0 6 7 (115280204358797) true = box30654_14_gram0_right := by decide +kernel

private theorem box30654_14_gram1_run : box30654_14_gram0_left.bind (run row30654Orientation.signs 0 0x0) = box30654_14_gram0_left :=
  run_from_zero row30654Orientation.signs 0 box30654_14_gram0_left

private def box30654_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram0_left 0 0 6 8 (-115280204358798) false).map Grid.toRows)
private def box30654_14_gram1_left : Option (Grid 12) := box30654_14_gram1_leftRows.map Grid.ofRows
private theorem box30654_14_gram1_left_eq : splitChild? row30654Orientation.signs box30654_14_gram0_left 0 0 6 8 (-115280204358798) false = box30654_14_gram1_left := by decide +kernel

private def box30654_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram0_left 0 0 6 8 (-115280204358798) true).map Grid.toRows)
private def box30654_14_gram1_right : Option (Grid 12) := box30654_14_gram1_rightRows.map Grid.ofRows
private theorem box30654_14_gram1_right_eq : splitChild? row30654Orientation.signs box30654_14_gram0_left 0 0 6 8 (-115280204358798) true = box30654_14_gram1_right := by decide +kernel

private def box30654_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram1_left.bind (run row30654Orientation.signs 2 0x63b882a6))).map Grid.toRows)
private def box30654_14_gram2_run0 : Option (Grid 12) := box30654_14_gram2_run0Rows.map Grid.ofRows
private theorem box30654_14_gram2_run0_eq : (box30654_14_gram1_left.bind (run row30654Orientation.signs 2 0x63b882a6)) = box30654_14_gram2_run0 := by decide +kernel

private theorem box30654_14_gram2_run : box30654_14_gram1_left.bind (run row30654Orientation.signs 2 0x63b882a6) = box30654_14_gram2_run0 :=
  box30654_14_gram2_run0_eq

private def box30654_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram2_run0 0 0 6 7 (72029283308753) false).map Grid.toRows)
private def box30654_14_gram2_left : Option (Grid 12) := box30654_14_gram2_leftRows.map Grid.ofRows
private theorem box30654_14_gram2_left_eq : splitChild? row30654Orientation.signs box30654_14_gram2_run0 0 0 6 7 (72029283308753) false = box30654_14_gram2_left := by decide +kernel

private def box30654_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram2_run0 0 0 6 7 (72029283308753) true).map Grid.toRows)
private def box30654_14_gram2_right : Option (Grid 12) := box30654_14_gram2_rightRows.map Grid.ofRows
private theorem box30654_14_gram2_right_eq : splitChild? row30654Orientation.signs box30654_14_gram2_run0 0 0 6 7 (72029283308753) true = box30654_14_gram2_right := by decide +kernel

private def box30654_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram2_left.bind (run row30654Orientation.signs 3 0xb27676b2b276))).map Grid.toRows)
private def box30654_14_gram3_run0 : Option (Grid 12) := box30654_14_gram3_run0Rows.map Grid.ofRows
private theorem box30654_14_gram3_run0_eq : (box30654_14_gram2_left.bind (run row30654Orientation.signs 3 0xb27676b2b276)) = box30654_14_gram3_run0 := by decide +kernel

private theorem box30654_14_gram3_run : box30654_14_gram2_left.bind (run row30654Orientation.signs 3 0xb27676b2b276) = box30654_14_gram3_run0 :=
  box30654_14_gram3_run0_eq

def box30654_14_gram3 : Tree 12 := .close 3 0xb27676b2b276
private theorem box30654_14_gram3_checked : box30654_14_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram3_run (by decide +kernel)

private def box30654_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram2_right.bind (run row30654Orientation.signs 19 0xa583a56363b853b863a853a8a586a38686b3b86363a886b363a8a36563a886a7a576a3848472))).map Grid.toRows)
private def box30654_14_gram4_run0 : Option (Grid 12) := box30654_14_gram4_run0Rows.map Grid.ofRows
private theorem box30654_14_gram4_run0_eq : (box30654_14_gram2_right.bind (run row30654Orientation.signs 19 0xa583a56363b853b863a853a8a586a38686b3b86363a886b363a8a36563a886a7a576a3848472)) = box30654_14_gram4_run0 := by decide +kernel

private theorem box30654_14_gram4_run : box30654_14_gram2_right.bind (run row30654Orientation.signs 19 0xa583a56363b853b863a853a8a586a38686b3b86363a886b363a8a36563a886a7a576a3848472) = box30654_14_gram4_run0 :=
  box30654_14_gram4_run0_eq

def box30654_14_gram4 : Tree 12 := .close 19 0xa583a56363b853b863a853a8a586a38686b3b86363a886b363a8a36563a886a7a576a3848472
private theorem box30654_14_gram4_checked : box30654_14_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram4_run (by decide +kernel)

def box30654_14_gram2 : Tree 12 := .split 2 0x63b882a6 6 7 (72029283308753) box30654_14_gram3 box30654_14_gram4
private theorem box30654_14_gram2_checked : box30654_14_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram2_run box30654_14_gram2_left_eq box30654_14_gram2_right_eq box30654_14_gram3_checked box30654_14_gram4_checked

private def box30654_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram1_right.bind (run row30654Orientation.signs 1 0x6385))).map Grid.toRows)
private def box30654_14_gram5_run0 : Option (Grid 12) := box30654_14_gram5_run0Rows.map Grid.ofRows
private theorem box30654_14_gram5_run0_eq : (box30654_14_gram1_right.bind (run row30654Orientation.signs 1 0x6385)) = box30654_14_gram5_run0 := by decide +kernel

private theorem box30654_14_gram5_run : box30654_14_gram1_right.bind (run row30654Orientation.signs 1 0x6385) = box30654_14_gram5_run0 :=
  box30654_14_gram5_run0_eq

private def box30654_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram5_run0 0 0 6 8 (-72029283308754) false).map Grid.toRows)
private def box30654_14_gram5_left : Option (Grid 12) := box30654_14_gram5_leftRows.map Grid.ofRows
private theorem box30654_14_gram5_left_eq : splitChild? row30654Orientation.signs box30654_14_gram5_run0 0 0 6 8 (-72029283308754) false = box30654_14_gram5_left := by decide +kernel

private def box30654_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram5_run0 0 0 6 8 (-72029283308754) true).map Grid.toRows)
private def box30654_14_gram5_right : Option (Grid 12) := box30654_14_gram5_rightRows.map Grid.ofRows
private theorem box30654_14_gram5_right_eq : splitChild? row30654Orientation.signs box30654_14_gram5_run0 0 0 6 8 (-72029283308754) true = box30654_14_gram5_right := by decide +kernel

private def box30654_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram5_left.bind (run row30654Orientation.signs 3 0xa36563b8a586))).map Grid.toRows)
private def box30654_14_gram6_run0 : Option (Grid 12) := box30654_14_gram6_run0Rows.map Grid.ofRows
private theorem box30654_14_gram6_run0_eq : (box30654_14_gram5_left.bind (run row30654Orientation.signs 3 0xa36563b8a586)) = box30654_14_gram6_run0 := by decide +kernel

private theorem box30654_14_gram6_run : box30654_14_gram5_left.bind (run row30654Orientation.signs 3 0xa36563b8a586) = box30654_14_gram6_run0 :=
  box30654_14_gram6_run0_eq

private def box30654_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram6_run0 0 0 6 7 (72029283308753) false).map Grid.toRows)
private def box30654_14_gram6_left : Option (Grid 12) := box30654_14_gram6_leftRows.map Grid.ofRows
private theorem box30654_14_gram6_left_eq : splitChild? row30654Orientation.signs box30654_14_gram6_run0 0 0 6 7 (72029283308753) false = box30654_14_gram6_left := by decide +kernel

private def box30654_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram6_run0 0 0 6 7 (72029283308753) true).map Grid.toRows)
private def box30654_14_gram6_right : Option (Grid 12) := box30654_14_gram6_rightRows.map Grid.ofRows
private theorem box30654_14_gram6_right_eq : splitChild? row30654Orientation.signs box30654_14_gram6_run0 0 0 6 7 (72029283308753) true = box30654_14_gram6_right := by decide +kernel

private def box30654_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram6_left.bind (run row30654Orientation.signs 3 0xb27676b2b276))).map Grid.toRows)
private def box30654_14_gram7_run0 : Option (Grid 12) := box30654_14_gram7_run0Rows.map Grid.ofRows
private theorem box30654_14_gram7_run0_eq : (box30654_14_gram6_left.bind (run row30654Orientation.signs 3 0xb27676b2b276)) = box30654_14_gram7_run0 := by decide +kernel

private theorem box30654_14_gram7_run : box30654_14_gram6_left.bind (run row30654Orientation.signs 3 0xb27676b2b276) = box30654_14_gram7_run0 :=
  box30654_14_gram7_run0_eq

def box30654_14_gram7 : Tree 12 := .close 3 0xb27676b2b276
private theorem box30654_14_gram7_checked : box30654_14_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram7_run (by decide +kernel)

private def box30654_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram6_right.bind (run row30654Orientation.signs 4 0xb46264b764a7b276))).map Grid.toRows)
private def box30654_14_gram8_run0 : Option (Grid 12) := box30654_14_gram8_run0Rows.map Grid.ofRows
private theorem box30654_14_gram8_run0_eq : (box30654_14_gram6_right.bind (run row30654Orientation.signs 4 0xb46264b764a7b276)) = box30654_14_gram8_run0 := by decide +kernel

private theorem box30654_14_gram8_run : box30654_14_gram6_right.bind (run row30654Orientation.signs 4 0xb46264b764a7b276) = box30654_14_gram8_run0 :=
  box30654_14_gram8_run0_eq

private def box30654_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram8_run0 0 0 6 7 (93654743833775) false).map Grid.toRows)
private def box30654_14_gram8_left : Option (Grid 12) := box30654_14_gram8_leftRows.map Grid.ofRows
private theorem box30654_14_gram8_left_eq : splitChild? row30654Orientation.signs box30654_14_gram8_run0 0 0 6 7 (93654743833775) false = box30654_14_gram8_left := by decide +kernel

private def box30654_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram8_run0 0 0 6 7 (93654743833775) true).map Grid.toRows)
private def box30654_14_gram8_right : Option (Grid 12) := box30654_14_gram8_rightRows.map Grid.ofRows
private theorem box30654_14_gram8_right_eq : splitChild? row30654Orientation.signs box30654_14_gram8_run0 0 0 6 7 (93654743833775) true = box30654_14_gram8_right := by decide +kernel

private def box30654_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram8_left.bind (run row30654Orientation.signs 2 0xb462b276))).map Grid.toRows)
private def box30654_14_gram9_run0 : Option (Grid 12) := box30654_14_gram9_run0Rows.map Grid.ofRows
private theorem box30654_14_gram9_run0_eq : (box30654_14_gram8_left.bind (run row30654Orientation.signs 2 0xb462b276)) = box30654_14_gram9_run0 := by decide +kernel

private theorem box30654_14_gram9_run : box30654_14_gram8_left.bind (run row30654Orientation.signs 2 0xb462b276) = box30654_14_gram9_run0 :=
  box30654_14_gram9_run0_eq

private def box30654_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram9_run0 0 0 6 8 (-93654743833776) false).map Grid.toRows)
private def box30654_14_gram9_left : Option (Grid 12) := box30654_14_gram9_leftRows.map Grid.ofRows
private theorem box30654_14_gram9_left_eq : splitChild? row30654Orientation.signs box30654_14_gram9_run0 0 0 6 8 (-93654743833776) false = box30654_14_gram9_left := by decide +kernel

private def box30654_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram9_run0 0 0 6 8 (-93654743833776) true).map Grid.toRows)
private def box30654_14_gram9_right : Option (Grid 12) := box30654_14_gram9_rightRows.map Grid.ofRows
private theorem box30654_14_gram9_right_eq : splitChild? row30654Orientation.signs box30654_14_gram9_run0 0 0 6 8 (-93654743833776) true = box30654_14_gram9_right := by decide +kernel

private def box30654_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram9_left.bind (run row30654Orientation.signs 8 0xba53a386ba85b86363b863a853a8a586))).map Grid.toRows)
private def box30654_14_gram10_run0 : Option (Grid 12) := box30654_14_gram10_run0Rows.map Grid.ofRows
private theorem box30654_14_gram10_run0_eq : (box30654_14_gram9_left.bind (run row30654Orientation.signs 8 0xba53a386ba85b86363b863a853a8a586)) = box30654_14_gram10_run0 := by decide +kernel

private theorem box30654_14_gram10_run : box30654_14_gram9_left.bind (run row30654Orientation.signs 8 0xba53a386ba85b86363b863a853a8a586) = box30654_14_gram10_run0 :=
  box30654_14_gram10_run0_eq

private def box30654_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram10_run0 0 0 6 7 (82842013571264) false).map Grid.toRows)
private def box30654_14_gram10_left : Option (Grid 12) := box30654_14_gram10_leftRows.map Grid.ofRows
private theorem box30654_14_gram10_left_eq : splitChild? row30654Orientation.signs box30654_14_gram10_run0 0 0 6 7 (82842013571264) false = box30654_14_gram10_left := by decide +kernel

private def box30654_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram10_run0 0 0 6 7 (82842013571264) true).map Grid.toRows)
private def box30654_14_gram10_right : Option (Grid 12) := box30654_14_gram10_rightRows.map Grid.ofRows
private theorem box30654_14_gram10_right_eq : splitChild? row30654Orientation.signs box30654_14_gram10_run0 0 0 6 7 (82842013571264) true = box30654_14_gram10_right := by decide +kernel

private def box30654_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram10_left.bind (run row30654Orientation.signs 14 0xb06275636072703232b6a4b9b3a964b773b67386ba76b476b2766472))).map Grid.toRows)
private def box30654_14_gram11_run0 : Option (Grid 12) := box30654_14_gram11_run0Rows.map Grid.ofRows
private theorem box30654_14_gram11_run0_eq : (box30654_14_gram10_left.bind (run row30654Orientation.signs 14 0xb06275636072703232b6a4b9b3a964b773b67386ba76b476b2766472)) = box30654_14_gram11_run0 := by decide +kernel

private theorem box30654_14_gram11_run : box30654_14_gram10_left.bind (run row30654Orientation.signs 14 0xb06275636072703232b6a4b9b3a964b773b67386ba76b476b2766472) = box30654_14_gram11_run0 :=
  box30654_14_gram11_run0_eq

private def box30654_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram11_run0 0 0 6 8 (-104467474096287) false).map Grid.toRows)
private def box30654_14_gram11_left : Option (Grid 12) := box30654_14_gram11_leftRows.map Grid.ofRows
private theorem box30654_14_gram11_left_eq : splitChild? row30654Orientation.signs box30654_14_gram11_run0 0 0 6 8 (-104467474096287) false = box30654_14_gram11_left := by decide +kernel

private def box30654_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram11_run0 0 0 6 8 (-104467474096287) true).map Grid.toRows)
private def box30654_14_gram11_right : Option (Grid 12) := box30654_14_gram11_rightRows.map Grid.ofRows
private theorem box30654_14_gram11_right_eq : splitChild? row30654Orientation.signs box30654_14_gram11_run0 0 0 6 8 (-104467474096287) true = box30654_14_gram11_right := by decide +kernel

private def box30654_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram11_left.bind (run row30654Orientation.signs 26 0xa043a042a0324032405132b654a64376a36550b3b0828032a4b963b863a853a8a2b682b632b6b5a6ba86a586b38673868276b863))).map Grid.toRows)
private def box30654_14_gram12_run0 : Option (Grid 12) := box30654_14_gram12_run0Rows.map Grid.ofRows
private theorem box30654_14_gram12_run0_eq : (box30654_14_gram11_left.bind (run row30654Orientation.signs 26 0xa043a042a0324032405132b654a64376a36550b3b0828032a4b963b863a853a8a2b682b632b6b5a6ba86a586b38673868276b863)) = box30654_14_gram12_run0 := by decide +kernel

private theorem box30654_14_gram12_run : box30654_14_gram11_left.bind (run row30654Orientation.signs 26 0xa043a042a0324032405132b654a64376a36550b3b0828032a4b963b863a853a8a2b682b632b6b5a6ba86a586b38673868276b863) = box30654_14_gram12_run0 :=
  box30654_14_gram12_run0_eq

def box30654_14_gram12 : Tree 12 := .close 26 0xa043a042a0324032405132b654a64376a36550b3b0828032a4b963b863a853a8a2b682b632b6b5a6ba86a586b38673868276b863
private theorem box30654_14_gram12_checked : box30654_14_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram12_run (by decide +kernel)

private def box30654_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram11_right.bind (run row30654Orientation.signs 32 0xa042405150415431312032b654a64376317571a421a450b3a043b082a07270324051a4b9b3a973b6a2b67386ba7643768276a175a174715480b350b3b0828032b3a963b863a853a864a742a782b6b5a654a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_14_gram13_run0 : Option (Grid 12) := box30654_14_gram13_run0Rows.map Grid.ofRows
private theorem box30654_14_gram13_run0_eq : (box30654_14_gram11_right.bind (run row30654Orientation.signs 32 0xa042405150415431312032b654a64376317571a421a450b3a043b082a07270324051a4b9b3a973b6a2b67386ba7643768276a175a174715480b350b3b0828032b3a963b863a853a864a742a782b6b5a654a6ba86a786a5867586b8768276)) = box30654_14_gram13_run0 := by decide +kernel

private def box30654_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram13_run0.bind (run row30654Orientation.signs 15 0xa042405150415431312032b654a64376317571a421a450b3a043b082a072))).map Grid.toRows)
private def box30654_14_gram13_run32 : Option (Grid 12) := box30654_14_gram13_run32Rows.map Grid.ofRows
private theorem box30654_14_gram13_run32_eq : (box30654_14_gram13_run0.bind (run row30654Orientation.signs 15 0xa042405150415431312032b654a64376317571a421a450b3a043b082a072)) = box30654_14_gram13_run32 := by decide +kernel

private theorem box30654_14_gram13_run : box30654_14_gram11_right.bind (run row30654Orientation.signs 47 0xa042405150415431312032b654a64376317571a421a450b3a043b082a07270324051a4b9b3a973b6a2b67386ba7643768276a175a174715480b350b3b0828032b3a963b863a853a864a742a782b6b5a654a6ba86a786a5867586b8768276) = box30654_14_gram13_run32 :=
  run_from_eq row30654Orientation.signs 32 15 0xa042405150415431312032b654a64376317571a421a450b3a043b082a07270324051a4b9b3a973b6a2b67386ba7643768276a175a174715480b350b3b0828032b3a963b863a853a864a742a782b6b5a654a6ba86a786a5867586b8768276 box30654_14_gram13_run0_eq (box30654_14_gram13_run32_eq)

def box30654_14_gram13 : Tree 12 := .close 47 0xa042405150415431312032b654a64376317571a421a450b3a043b082a07270324051a4b9b3a973b6a2b67386ba7643768276a175a174715480b350b3b0828032b3a963b863a853a864a742a782b6b5a654a6ba86a786a5867586b8768276
private theorem box30654_14_gram13_checked : box30654_14_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram13_run (by decide +kernel)

def box30654_14_gram11 : Tree 12 := .split 14 0xb06275636072703232b6a4b9b3a964b773b67386ba76b476b2766472 6 8 (-104467474096287) box30654_14_gram12 box30654_14_gram13
private theorem box30654_14_gram11_checked : box30654_14_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram11_run box30654_14_gram11_left_eq box30654_14_gram11_right_eq box30654_14_gram12_checked box30654_14_gram13_checked

private def box30654_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram10_right.bind (run row30654Orientation.signs 32 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b350b3b08280b3b08280b3b082a072b062b3a98073b86360727032a2b632b6b5a654a6ba76a7647364a4b9b3a963b8ba764376a76464b742b764a77386b2768276))).map Grid.toRows)
private def box30654_14_gram14_run0 : Option (Grid 12) := box30654_14_gram14_run0Rows.map Grid.ofRows
private theorem box30654_14_gram14_run0_eq : (box30654_14_gram10_right.bind (run row30654Orientation.signs 32 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b350b3b08280b3b08280b3b082a072b062b3a98073b86360727032a2b632b6b5a654a6ba76a7647364a4b9b3a963b8ba764376a76464b742b764a77386b2768276)) = box30654_14_gram14_run0 := by decide +kernel

private def box30654_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram14_run0.bind (run row30654Orientation.signs 19 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b3))).map Grid.toRows)
private def box30654_14_gram14_run32 : Option (Grid 12) := box30654_14_gram14_run32Rows.map Grid.ofRows
private theorem box30654_14_gram14_run32_eq : (box30654_14_gram14_run0.bind (run row30654Orientation.signs 19 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b3)) = box30654_14_gram14_run32 := by decide +kernel

private theorem box30654_14_gram14_run : box30654_14_gram10_right.bind (run row30654Orientation.signs 51 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b350b3b08280b3b08280b3b082a072b062b3a98073b86360727032a2b632b6b5a654a6ba76a7647364a4b9b3a963b8ba764376a76464b742b764a77386b2768276) = box30654_14_gram14_run32 :=
  run_from_eq row30654Orientation.signs 32 19 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b350b3b08280b3b08280b3b082a072b062b3a98073b86360727032a2b632b6b5a654a6ba76a7647364a4b9b3a963b8ba764376a76464b742b764a77386b2768276 box30654_14_gram14_run0_eq (box30654_14_gram14_run32_eq)

def box30654_14_gram14 : Tree 12 := .close 51 0xb053b062604240515041423050b3b043604340a2b082405180b350b3b043a043b082405180b350b3b08280b3b08280b3b082a072b062b3a98073b86360727032a2b632b6b5a654a6ba76a7647364a4b9b3a963b8ba764376a76464b742b764a77386b2768276
private theorem box30654_14_gram14_checked : box30654_14_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram14_run (by decide +kernel)

def box30654_14_gram10 : Tree 12 := .split 8 0xba53a386ba85b86363b863a853a8a586 6 7 (82842013571264) box30654_14_gram11 box30654_14_gram14
private theorem box30654_14_gram10_checked : box30654_14_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram10_run box30654_14_gram10_left_eq box30654_14_gram10_right_eq box30654_14_gram11_checked box30654_14_gram14_checked

private theorem box30654_14_gram15_run : box30654_14_gram9_right.bind (run row30654Orientation.signs 0 0x0) = box30654_14_gram9_right :=
  run_from_zero row30654Orientation.signs 0 box30654_14_gram9_right

private def box30654_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram9_right 0 0 6 7 (82842013571264) false).map Grid.toRows)
private def box30654_14_gram15_left : Option (Grid 12) := box30654_14_gram15_leftRows.map Grid.ofRows
private theorem box30654_14_gram15_left_eq : splitChild? row30654Orientation.signs box30654_14_gram9_right 0 0 6 7 (82842013571264) false = box30654_14_gram15_left := by decide +kernel

private def box30654_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram9_right 0 0 6 7 (82842013571264) true).map Grid.toRows)
private def box30654_14_gram15_right : Option (Grid 12) := box30654_14_gram15_rightRows.map Grid.ofRows
private theorem box30654_14_gram15_right_eq : splitChild? row30654Orientation.signs box30654_14_gram9_right 0 0 6 7 (82842013571264) true = box30654_14_gram15_right := by decide +kernel

private def box30654_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram15_left.bind (run row30654Orientation.signs 6 0x8053ba7264b782b6b876b276))).map Grid.toRows)
private def box30654_14_gram16_run0 : Option (Grid 12) := box30654_14_gram16_run0Rows.map Grid.ofRows
private theorem box30654_14_gram16_run0_eq : (box30654_14_gram15_left.bind (run row30654Orientation.signs 6 0x8053ba7264b782b6b876b276)) = box30654_14_gram16_run0 := by decide +kernel

private theorem box30654_14_gram16_run : box30654_14_gram15_left.bind (run row30654Orientation.signs 6 0x8053ba7264b782b6b876b276) = box30654_14_gram16_run0 :=
  box30654_14_gram16_run0_eq

private def box30654_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram16_run0 0 0 6 8 (-82842013571265) false).map Grid.toRows)
private def box30654_14_gram16_left : Option (Grid 12) := box30654_14_gram16_leftRows.map Grid.ofRows
private theorem box30654_14_gram16_left_eq : splitChild? row30654Orientation.signs box30654_14_gram16_run0 0 0 6 8 (-82842013571265) false = box30654_14_gram16_left := by decide +kernel

private def box30654_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram16_run0 0 0 6 8 (-82842013571265) true).map Grid.toRows)
private def box30654_14_gram16_right : Option (Grid 12) := box30654_14_gram16_rightRows.map Grid.ofRows
private theorem box30654_14_gram16_right_eq : splitChild? row30654Orientation.signs box30654_14_gram16_run0 0 0 6 8 (-82842013571265) true = box30654_14_gram16_right := by decide +kernel

private def box30654_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram16_left.bind (run row30654Orientation.signs 32 0xa0838063a04280426042405150b3b0828042405180b350b3a08340a2b082b06280b3a073b082b072a072607280327032a3b632b654a67386a4b9b3a963b863a853a864a742a7a2b6b5a6ba86a786a586b87684768276))).map Grid.toRows)
private def box30654_14_gram17_run0 : Option (Grid 12) := box30654_14_gram17_run0Rows.map Grid.ofRows
private theorem box30654_14_gram17_run0_eq : (box30654_14_gram16_left.bind (run row30654Orientation.signs 32 0xa0838063a04280426042405150b3b0828042405180b350b3a08340a2b082b06280b3a073b082b072a072607280327032a3b632b654a67386a4b9b3a963b863a853a864a742a7a2b6b5a6ba86a786a586b87684768276)) = box30654_14_gram17_run0 := by decide +kernel

private def box30654_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram17_run0.bind (run row30654Orientation.signs 11 0xa0838063a04280426042405150b3b0828042405180b3))).map Grid.toRows)
private def box30654_14_gram17_run32 : Option (Grid 12) := box30654_14_gram17_run32Rows.map Grid.ofRows
private theorem box30654_14_gram17_run32_eq : (box30654_14_gram17_run0.bind (run row30654Orientation.signs 11 0xa0838063a04280426042405150b3b0828042405180b3)) = box30654_14_gram17_run32 := by decide +kernel

private theorem box30654_14_gram17_run : box30654_14_gram16_left.bind (run row30654Orientation.signs 43 0xa0838063a04280426042405150b3b0828042405180b350b3a08340a2b082b06280b3a073b082b072a072607280327032a3b632b654a67386a4b9b3a963b863a853a864a742a7a2b6b5a6ba86a786a586b87684768276) = box30654_14_gram17_run32 :=
  run_from_eq row30654Orientation.signs 32 11 0xa0838063a04280426042405150b3b0828042405180b350b3a08340a2b082b06280b3a073b082b072a072607280327032a3b632b654a67386a4b9b3a963b863a853a864a742a7a2b6b5a6ba86a786a586b87684768276 box30654_14_gram17_run0_eq (box30654_14_gram17_run32_eq)

def box30654_14_gram17 : Tree 12 := .close 43 0xa0838063a04280426042405150b3b0828042405180b350b3a08340a2b082b06280b3a073b082b072a072607280327032a3b632b654a67386a4b9b3a963b863a853a864a742a7a2b6b5a6ba86a786a586b87684768276
private theorem box30654_14_gram17_checked : box30654_14_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram17_run (by decide +kernel)

private def box30654_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram16_right.bind (run row30654Orientation.signs 32 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a07370a240a26072a07370a2a0737082a08380b3b082b07254a6a3867386847680537082a4b9b3a963b853b863a864a742a7a2b6b5a6ba86a786a5865286b8768276))).map Grid.toRows)
private def box30654_14_gram18_run0 : Option (Grid 12) := box30654_14_gram18_run0Rows.map Grid.ofRows
private theorem box30654_14_gram18_run0_eq : (box30654_14_gram16_right.bind (run row30654Orientation.signs 32 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a07370a240a26072a07370a2a0737082a08380b3b082b07254a6a3867386847680537082a4b9b3a963b853b863a864a742a7a2b6b5a6ba86a786a5865286b8768276)) = box30654_14_gram18_run0 := by decide +kernel

private def box30654_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram18_run0.bind (run row30654Orientation.signs 21 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a073))).map Grid.toRows)
private def box30654_14_gram18_run32 : Option (Grid 12) := box30654_14_gram18_run32Rows.map Grid.ofRows
private theorem box30654_14_gram18_run32_eq : (box30654_14_gram18_run0.bind (run row30654Orientation.signs 21 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a073)) = box30654_14_gram18_run32 := by decide +kernel

private theorem box30654_14_gram18_run : box30654_14_gram16_right.bind (run row30654Orientation.signs 53 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a07370a240a26072a07370a2a0737082a08380b3b082b07254a6a3867386847680537082a4b9b3a963b853b863a864a742a7a2b6b5a6ba86a786a5865286b8768276) = box30654_14_gram18_run32 :=
  run_from_eq row30654Orientation.signs 32 21 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a07370a240a26072a07370a2a0737082a08380b3b082b07254a6a3867386847680537082a4b9b3a963b853b863a864a742a7a2b6b5a6ba86a786a5865286b8768276 box30654_14_gram18_run0_eq (box30654_14_gram18_run32_eq)

def box30654_14_gram18 : Tree 12 := .close 53 0xa083a0428042405180b350b3b053b052504140a2a0525041a0b550b3a07370a240a2b062b0525041a07370a240a26072a07370a2a0737082a08380b3b082b07254a6a3867386847680537082a4b9b3a963b853b863a864a742a7a2b6b5a6ba86a786a5865286b8768276
private theorem box30654_14_gram18_checked : box30654_14_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram18_run (by decide +kernel)

def box30654_14_gram16 : Tree 12 := .split 6 0x8053ba7264b782b6b876b276 6 8 (-82842013571265) box30654_14_gram17 box30654_14_gram18
private theorem box30654_14_gram16_checked : box30654_14_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram16_run box30654_14_gram16_left_eq box30654_14_gram16_right_eq box30654_14_gram17_checked box30654_14_gram18_checked

private def box30654_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram15_right.bind (run row30654Orientation.signs 11 0xa4b964a7ba76a764ba7264b742b782b6b876b276a276))).map Grid.toRows)
private def box30654_14_gram19_run0 : Option (Grid 12) := box30654_14_gram19_run0Rows.map Grid.ofRows
private theorem box30654_14_gram19_run0_eq : (box30654_14_gram15_right.bind (run row30654Orientation.signs 11 0xa4b964a7ba76a764ba7264b742b782b6b876b276a276)) = box30654_14_gram19_run0 := by decide +kernel

private theorem box30654_14_gram19_run : box30654_14_gram15_right.bind (run row30654Orientation.signs 11 0xa4b964a7ba76a764ba7264b742b782b6b876b276a276) = box30654_14_gram19_run0 :=
  box30654_14_gram19_run0_eq

private def box30654_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram19_run0 0 0 6 8 (-82842013571265) false).map Grid.toRows)
private def box30654_14_gram19_left : Option (Grid 12) := box30654_14_gram19_leftRows.map Grid.ofRows
private theorem box30654_14_gram19_left_eq : splitChild? row30654Orientation.signs box30654_14_gram19_run0 0 0 6 8 (-82842013571265) false = box30654_14_gram19_left := by decide +kernel

private def box30654_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram19_run0 0 0 6 8 (-82842013571265) true).map Grid.toRows)
private def box30654_14_gram19_right : Option (Grid 12) := box30654_14_gram19_rightRows.map Grid.ofRows
private theorem box30654_14_gram19_right_eq : splitChild? row30654Orientation.signs box30654_14_gram19_run0 0 0 6 8 (-82842013571265) true = box30654_14_gram19_right := by decide +kernel

private def box30654_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram19_left.bind (run row30654Orientation.signs 32 0x40515041543140313120316521a450b3a1436143b0823120a17571a421a480b3b082b0728032703232b67586a386738643868476a175a16573647154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_14_gram20_run0 : Option (Grid 12) := box30654_14_gram20_run0Rows.map Grid.ofRows
private theorem box30654_14_gram20_run0_eq : (box30654_14_gram19_left.bind (run row30654Orientation.signs 32 0x40515041543140313120316521a450b3a1436143b0823120a17571a421a480b3b082b0728032703232b67586a386738643868476a175a16573647154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b8768276)) = box30654_14_gram20_run0 := by decide +kernel

private def box30654_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram20_run0.bind (run row30654Orientation.signs 13 0x40515041543140313120316521a450b3a1436143b0823120a175))).map Grid.toRows)
private def box30654_14_gram20_run32 : Option (Grid 12) := box30654_14_gram20_run32Rows.map Grid.ofRows
private theorem box30654_14_gram20_run32_eq : (box30654_14_gram20_run0.bind (run row30654Orientation.signs 13 0x40515041543140313120316521a450b3a1436143b0823120a175)) = box30654_14_gram20_run32 := by decide +kernel

private theorem box30654_14_gram20_run : box30654_14_gram19_left.bind (run row30654Orientation.signs 45 0x40515041543140313120316521a450b3a1436143b0823120a17571a421a480b3b082b0728032703232b67586a386738643868476a175a16573647154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b8768276) = box30654_14_gram20_run32 :=
  run_from_eq row30654Orientation.signs 32 13 0x40515041543140313120316521a450b3a1436143b0823120a17571a421a480b3b082b0728032703232b67586a386738643868476a175a16573647154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b8768276 box30654_14_gram20_run0_eq (box30654_14_gram20_run32_eq)

def box30654_14_gram20 : Tree 12 := .close 45 0x40515041543140313120316521a450b3a1436143b0823120a17571a421a480b3b082b0728032703232b67586a386738643868476a175a16573647154a4b9b3a963b863a853a8a2b6b5a675a654a6ba86a786a5867586b8768276
private theorem box30654_14_gram20_checked : box30654_14_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram20_run (by decide +kernel)

private def box30654_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram19_right.bind (run row30654Orientation.signs 32 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b531b5a16521a4b184b1856185a175817571a432b6b4a654a67586a175a1657154a4b9b3a963b863a864a7a2b6b5a675a654a6ba86a786a5867586b87684768276))).map Grid.toRows)
private def box30654_14_gram21_run0 : Option (Grid 12) := box30654_14_gram21_run0Rows.map Grid.ofRows
private theorem box30654_14_gram21_run0_eq : (box30654_14_gram19_right.bind (run row30654Orientation.signs 32 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b531b5a16521a4b184b1856185a175817571a432b6b4a654a67586a175a1657154a4b9b3a963b863a864a7a2b6b5a675a654a6ba86a786a5867586b87684768276)) = box30654_14_gram21_run0 := by decide +kernel

private def box30654_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram21_run0.bind (run row30654Orientation.signs 14 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b5))).map Grid.toRows)
private def box30654_14_gram21_run32 : Option (Grid 12) := box30654_14_gram21_run32Rows.map Grid.ofRows
private theorem box30654_14_gram21_run32_eq : (box30654_14_gram21_run0.bind (run row30654Orientation.signs 14 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b5)) = box30654_14_gram21_run32 := by decide +kernel

private theorem box30654_14_gram21_run : box30654_14_gram19_right.bind (run row30654Orientation.signs 46 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b531b5a16521a4b184b1856185a175817571a432b6b4a654a67586a175a1657154a4b9b3a963b863a864a7a2b6b5a675a654a6ba86a786a5867586b87684768276) = box30654_14_gram21_run32 :=
  run_from_eq row30654Orientation.signs 32 14 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b531b5a16521a4b184b1856185a175817571a432b6b4a654a67586a175a1657154a4b9b3a963b863a864a7a2b6b5a675a654a6ba86a786a5867586b87684768276 box30654_14_gram21_run0_eq (box30654_14_gram21_run32_eq)

def box30654_14_gram21 : Tree 12 := .close 46 0x8052524152312130321031b521a4b18481b3b153b1a22130312081b531b5a16521a4b184b1856185a175817571a432b6b4a654a67586a175a1657154a4b9b3a963b863a864a7a2b6b5a675a654a6ba86a786a5867586b87684768276
private theorem box30654_14_gram21_checked : box30654_14_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram21_run (by decide +kernel)

def box30654_14_gram19 : Tree 12 := .split 11 0xa4b964a7ba76a764ba7264b742b782b6b876b276a276 6 8 (-82842013571265) box30654_14_gram20 box30654_14_gram21
private theorem box30654_14_gram19_checked : box30654_14_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram19_run box30654_14_gram19_left_eq box30654_14_gram19_right_eq box30654_14_gram20_checked box30654_14_gram21_checked

def box30654_14_gram15 : Tree 12 := .split 0 0x0 6 7 (82842013571264) box30654_14_gram16 box30654_14_gram19
private theorem box30654_14_gram15_checked : box30654_14_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram15_run box30654_14_gram15_left_eq box30654_14_gram15_right_eq box30654_14_gram16_checked box30654_14_gram19_checked

def box30654_14_gram9 : Tree 12 := .split 2 0xb462b276 6 8 (-93654743833776) box30654_14_gram10 box30654_14_gram15
private theorem box30654_14_gram9_checked : box30654_14_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram9_run box30654_14_gram9_left_eq box30654_14_gram9_right_eq box30654_14_gram10_checked box30654_14_gram15_checked

private def box30654_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram8_right.bind (run row30654Orientation.signs 18 0xa4b9a2b6ba76a764ba4296a764a742a7a476ba64a7649764b46264b742b796a764a7b276))).map Grid.toRows)
private def box30654_14_gram22_run0 : Option (Grid 12) := box30654_14_gram22_run0Rows.map Grid.ofRows
private theorem box30654_14_gram22_run0_eq : (box30654_14_gram8_right.bind (run row30654Orientation.signs 18 0xa4b9a2b6ba76a764ba4296a764a742a7a476ba64a7649764b46264b742b796a764a7b276)) = box30654_14_gram22_run0 := by decide +kernel

private theorem box30654_14_gram22_run : box30654_14_gram8_right.bind (run row30654Orientation.signs 18 0xa4b9a2b6ba76a764ba4296a764a742a7a476ba64a7649764b46264b742b796a764a7b276) = box30654_14_gram22_run0 :=
  box30654_14_gram22_run0_eq

private def box30654_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram22_run0 0 0 6 8 (-93654743833776) false).map Grid.toRows)
private def box30654_14_gram22_left : Option (Grid 12) := box30654_14_gram22_leftRows.map Grid.ofRows
private theorem box30654_14_gram22_left_eq : splitChild? row30654Orientation.signs box30654_14_gram22_run0 0 0 6 8 (-93654743833776) false = box30654_14_gram22_left := by decide +kernel

private def box30654_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram22_run0 0 0 6 8 (-93654743833776) true).map Grid.toRows)
private def box30654_14_gram22_right : Option (Grid 12) := box30654_14_gram22_rightRows.map Grid.ofRows
private theorem box30654_14_gram22_right_eq : splitChild? row30654Orientation.signs box30654_14_gram22_run0 0 0 6 8 (-93654743833776) true = box30654_14_gram22_right := by decide +kernel

private def box30654_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram22_left.bind (run row30654Orientation.signs 32 0x4321213031203210316521a4a14361433120a165316521a4a1646143312032b6a17521a471547583b3a963b853b84387a3867386a175a17473647154b86363b863a853a854a6a586758643868476))).map Grid.toRows)
private def box30654_14_gram23_run0 : Option (Grid 12) := box30654_14_gram23_run0Rows.map Grid.ofRows
private theorem box30654_14_gram23_run0_eq : (box30654_14_gram22_left.bind (run row30654Orientation.signs 32 0x4321213031203210316521a4a14361433120a165316521a4a1646143312032b6a17521a471547583b3a963b853b84387a3867386a175a17473647154b86363b863a853a854a6a586758643868476)) = box30654_14_gram23_run0 := by decide +kernel

private def box30654_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram23_run0.bind (run row30654Orientation.signs 7 0x4321213031203210316521a4a143))).map Grid.toRows)
private def box30654_14_gram23_run32 : Option (Grid 12) := box30654_14_gram23_run32Rows.map Grid.ofRows
private theorem box30654_14_gram23_run32_eq : (box30654_14_gram23_run0.bind (run row30654Orientation.signs 7 0x4321213031203210316521a4a143)) = box30654_14_gram23_run32 := by decide +kernel

private theorem box30654_14_gram23_run : box30654_14_gram22_left.bind (run row30654Orientation.signs 39 0x4321213031203210316521a4a14361433120a165316521a4a1646143312032b6a17521a471547583b3a963b853b84387a3867386a175a17473647154b86363b863a853a854a6a586758643868476) = box30654_14_gram23_run32 :=
  run_from_eq row30654Orientation.signs 32 7 0x4321213031203210316521a4a14361433120a165316521a4a1646143312032b6a17521a471547583b3a963b853b84387a3867386a175a17473647154b86363b863a853a854a6a586758643868476 box30654_14_gram23_run0_eq (box30654_14_gram23_run32_eq)

def box30654_14_gram23 : Tree 12 := .close 39 0x4321213031203210316521a4a14361433120a165316521a4a1646143312032b6a17521a471547583b3a963b853b84387a3867386a175a17473647154b86363b863a853a854a6a586758643868476
private theorem box30654_14_gram23_checked : box30654_14_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram23_run (by decide +kernel)

private def box30654_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram22_right.bind (run row30654Orientation.signs 7 0xa16563a896b796a797b6a5869764))).map Grid.toRows)
private def box30654_14_gram24_run0 : Option (Grid 12) := box30654_14_gram24_run0Rows.map Grid.ofRows
private theorem box30654_14_gram24_run0_eq : (box30654_14_gram22_right.bind (run row30654Orientation.signs 7 0xa16563a896b796a797b6a5869764)) = box30654_14_gram24_run0 := by decide +kernel

private theorem box30654_14_gram24_run : box30654_14_gram22_right.bind (run row30654Orientation.signs 7 0xa16563a896b796a797b6a5869764) = box30654_14_gram24_run0 :=
  box30654_14_gram24_run0_eq

private def box30654_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram24_run0 0 0 6 7 (104467474096286) false).map Grid.toRows)
private def box30654_14_gram24_left : Option (Grid 12) := box30654_14_gram24_leftRows.map Grid.ofRows
private theorem box30654_14_gram24_left_eq : splitChild? row30654Orientation.signs box30654_14_gram24_run0 0 0 6 7 (104467474096286) false = box30654_14_gram24_left := by decide +kernel

private def box30654_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram24_run0 0 0 6 7 (104467474096286) true).map Grid.toRows)
private def box30654_14_gram24_right : Option (Grid 12) := box30654_14_gram24_rightRows.map Grid.ofRows
private theorem box30654_14_gram24_right_eq : splitChild? row30654Orientation.signs box30654_14_gram24_run0 0 0 6 7 (104467474096286) true = box30654_14_gram24_right := by decide +kernel

private def box30654_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram24_left.bind (run row30654Orientation.signs 32 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a797b6a2b632b6b5a675a64386ba76a175b174a174a76497647154a4b9b3a996b796a764a742a7a3b675a654a6ba768476a7649764a4b964b742b77586ba76b276))).map Grid.toRows)
private def box30654_14_gram25_run0 : Option (Grid 12) := box30654_14_gram25_run0Rows.map Grid.ofRows
private theorem box30654_14_gram25_run0_eq : (box30654_14_gram24_left.bind (run row30654Orientation.signs 32 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a797b6a2b632b6b5a675a64386ba76a175b174a174a76497647154a4b9b3a996b796a764a742a7a3b675a654a6ba768476a7649764a4b964b742b77586ba76b276)) = box30654_14_gram25_run0 := by decide +kernel

private def box30654_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram25_run0.bind (run row30654Orientation.signs 32 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a7))).map Grid.toRows)
private def box30654_14_gram25_run32 : Option (Grid 12) := box30654_14_gram25_run32Rows.map Grid.ofRows
private theorem box30654_14_gram25_run32_eq : (box30654_14_gram25_run0.bind (run row30654Orientation.signs 32 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a7)) = box30654_14_gram25_run32 := by decide +kernel

private def box30654_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram25_run32.bind (run row30654Orientation.signs 32 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6))).map Grid.toRows)
private def box30654_14_gram25_run64 : Option (Grid 12) := box30654_14_gram25_run64Rows.map Grid.ofRows
private theorem box30654_14_gram25_run64_eq : (box30654_14_gram25_run32.bind (run row30654Orientation.signs 32 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6)) = box30654_14_gram25_run64 := by decide +kernel

private def box30654_14_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram25_run64.bind (run row30654Orientation.signs 17 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a4))).map Grid.toRows)
private def box30654_14_gram25_run96 : Option (Grid 12) := box30654_14_gram25_run96Rows.map Grid.ofRows
private theorem box30654_14_gram25_run96_eq : (box30654_14_gram25_run64.bind (run row30654Orientation.signs 17 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a4)) = box30654_14_gram25_run96 := by decide +kernel

private theorem box30654_14_gram25_run : box30654_14_gram24_left.bind (run row30654Orientation.signs 113 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a797b6a2b632b6b5a675a64386ba76a175b174a174a76497647154a4b9b3a996b796a764a742a7a3b675a654a6ba768476a7649764a4b964b742b77586ba76b276) = box30654_14_gram25_run96 :=
  run_from_eq row30654Orientation.signs 32 81 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a797b6a2b632b6b5a675a64386ba76a175b174a174a76497647154a4b9b3a996b796a764a742a7a3b675a654a6ba768476a7649764a4b964b742b77586ba76b276 box30654_14_gram25_run0_eq (run_from_eq row30654Orientation.signs 32 49 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a7 box30654_14_gram25_run32_eq (run_from_eq row30654Orientation.signs 32 17 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6 box30654_14_gram25_run64_eq (box30654_14_gram25_run96_eq)))

def box30654_14_gram25 : Tree 12 := .close 113 0x432121303120321031b521a4b174b15371a2a142534121303120321031b5a16571a421a461b3b153b143a1436143b1a2534121303120321031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120b3a996b796a764a742a797b6b476a17571a421a49764a4b996b796a797b6a2b632b6b5a675a64386ba76a175b174a174a76497647154a4b9b3a996b796a764a742a7a3b675a654a6ba768476a7649764a4b964b742b77586ba76b276
private theorem box30654_14_gram25_checked : box30654_14_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram25_run (by decide +kernel)

private def box30654_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram24_right.bind (run row30654Orientation.signs 22 0x97b676a49764a49296b792b796a742a797b6a2b6ba76a476976496b764b742b796a764a797b6b276a7649764))).map Grid.toRows)
private def box30654_14_gram26_run0 : Option (Grid 12) := box30654_14_gram26_run0Rows.map Grid.ofRows
private theorem box30654_14_gram26_run0_eq : (box30654_14_gram24_right.bind (run row30654Orientation.signs 22 0x97b676a49764a49296b792b796a742a797b6a2b6ba76a476976496b764b742b796a764a797b6b276a7649764)) = box30654_14_gram26_run0 := by decide +kernel

private theorem box30654_14_gram26_run : box30654_14_gram24_right.bind (run row30654Orientation.signs 22 0x97b676a49764a49296b792b796a742a797b6a2b6ba76a476976496b764b742b796a764a797b6b276a7649764) = box30654_14_gram26_run0 :=
  box30654_14_gram26_run0_eq

def box30654_14_gram26 : Tree 12 := .close 22 0x97b676a49764a49296b792b796a742a797b6a2b6ba76a476976496b764b742b796a764a797b6b276a7649764
private theorem box30654_14_gram26_checked : box30654_14_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram26_run (by decide +kernel)

def box30654_14_gram24 : Tree 12 := .split 7 0xa16563a896b796a797b6a5869764 6 7 (104467474096286) box30654_14_gram25 box30654_14_gram26
private theorem box30654_14_gram24_checked : box30654_14_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram24_run box30654_14_gram24_left_eq box30654_14_gram24_right_eq box30654_14_gram25_checked box30654_14_gram26_checked

def box30654_14_gram22 : Tree 12 := .split 18 0xa4b9a2b6ba76a764ba4296a764a742a7a476ba64a7649764b46264b742b796a764a7b276 6 8 (-93654743833776) box30654_14_gram23 box30654_14_gram24
private theorem box30654_14_gram22_checked : box30654_14_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram22_run box30654_14_gram22_left_eq box30654_14_gram22_right_eq box30654_14_gram23_checked box30654_14_gram24_checked

def box30654_14_gram8 : Tree 12 := .split 4 0xb46264b764a7b276 6 7 (93654743833775) box30654_14_gram9 box30654_14_gram22
private theorem box30654_14_gram8_checked : box30654_14_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram8_run box30654_14_gram8_left_eq box30654_14_gram8_right_eq box30654_14_gram9_checked box30654_14_gram22_checked

def box30654_14_gram6 : Tree 12 := .split 3 0xa36563b8a586 6 7 (72029283308753) box30654_14_gram7 box30654_14_gram8
private theorem box30654_14_gram6_checked : box30654_14_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram6_run box30654_14_gram6_left_eq box30654_14_gram6_right_eq box30654_14_gram7_checked box30654_14_gram8_checked

private def box30654_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram5_right.bind (run row30654Orientation.signs 3 0xa58686a5a586))).map Grid.toRows)
private def box30654_14_gram27_run0 : Option (Grid 12) := box30654_14_gram27_run0Rows.map Grid.ofRows
private theorem box30654_14_gram27_run0_eq : (box30654_14_gram5_right.bind (run row30654Orientation.signs 3 0xa58686a5a586)) = box30654_14_gram27_run0 := by decide +kernel

private theorem box30654_14_gram27_run : box30654_14_gram5_right.bind (run row30654Orientation.signs 3 0xa58686a5a586) = box30654_14_gram27_run0 :=
  box30654_14_gram27_run0_eq

def box30654_14_gram27 : Tree 12 := .close 3 0xa58686a5a586
private theorem box30654_14_gram27_checked : box30654_14_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram27_run (by decide +kernel)

def box30654_14_gram5 : Tree 12 := .split 1 0x6385 6 8 (-72029283308754) box30654_14_gram6 box30654_14_gram27
private theorem box30654_14_gram5_checked : box30654_14_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram5_run box30654_14_gram5_left_eq box30654_14_gram5_right_eq box30654_14_gram6_checked box30654_14_gram27_checked

def box30654_14_gram1 : Tree 12 := .split 0 0x0 6 8 (-115280204358798) box30654_14_gram2 box30654_14_gram5
private theorem box30654_14_gram1_checked : box30654_14_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_14_gram1_run box30654_14_gram1_left_eq box30654_14_gram1_right_eq box30654_14_gram2_checked box30654_14_gram5_checked

private def box30654_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram0_right.bind (run row30654Orientation.signs 32 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a464b776a464b776a464b776a464b776a4b47364b77385638576a486b764b764a775b6))).map Grid.toRows)
private def box30654_14_gram28_run0 : Option (Grid 12) := box30654_14_gram28_run0Rows.map Grid.ofRows
private theorem box30654_14_gram28_run0_eq : (box30654_14_gram0_right.bind (run row30654Orientation.signs 32 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a464b776a464b776a464b776a464b776a4b47364b77385638576a486b764b764a775b6)) = box30654_14_gram28_run0 := by decide +kernel

private def box30654_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram28_run0.bind (run row30654Orientation.signs 12 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6))).map Grid.toRows)
private def box30654_14_gram28_run32 : Option (Grid 12) := box30654_14_gram28_run32Rows.map Grid.ofRows
private theorem box30654_14_gram28_run32_eq : (box30654_14_gram28_run0.bind (run row30654Orientation.signs 12 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6)) = box30654_14_gram28_run32 := by decide +kernel

private theorem box30654_14_gram28_run : box30654_14_gram0_right.bind (run row30654Orientation.signs 44 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a464b776a464b776a464b776a464b776a4b47364b77385638576a486b764b764a775b6) = box30654_14_gram28_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a464b776a464b776a464b776a464b776a4b47364b77385638576a486b764b764a775b6 box30654_14_gram28_run0_eq (box30654_14_gram28_run32_eq)

private def box30654_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram28_run32 0 0 6 8 (-83334883042753) false).map Grid.toRows)
private def box30654_14_gram28_left : Option (Grid 12) := box30654_14_gram28_leftRows.map Grid.ofRows
private theorem box30654_14_gram28_left_eq : splitChild? row30654Orientation.signs box30654_14_gram28_run32 0 0 6 8 (-83334883042753) false = box30654_14_gram28_left := by decide +kernel

private def box30654_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_14_gram28_run32 0 0 6 8 (-83334883042753) true).map Grid.toRows)
private def box30654_14_gram28_right : Option (Grid 12) := box30654_14_gram28_rightRows.map Grid.ofRows
private theorem box30654_14_gram28_right_eq : splitChild? row30654Orientation.signs box30654_14_gram28_run32 0 0 6 8 (-83334883042753) true = box30654_14_gram28_right := by decide +kernel

private def box30654_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram28_left.bind (run row30654Orientation.signs 32 0xb364b462b3a963a864b742b786a764a7638743877386ba768476b27676a48674a764a36473648463ba42764263a864b742b764a742a743877386b4768476b27676a48674a764846363a864b78476a365b46276b863b8b286a576))).map Grid.toRows)
private def box30654_14_gram29_run0 : Option (Grid 12) := box30654_14_gram29_run0Rows.map Grid.ofRows
private theorem box30654_14_gram29_run0_eq : (box30654_14_gram28_left.bind (run row30654Orientation.signs 32 0xb364b462b3a963a864b742b786a764a7638743877386ba768476b27676a48674a764a36473648463ba42764263a864b742b764a742a743877386b4768476b27676a48674a764846363a864b78476a365b46276b863b8b286a576)) = box30654_14_gram29_run0 := by decide +kernel

private def box30654_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram29_run0.bind (run row30654Orientation.signs 13 0xb364b462b3a963a864b742b786a764a7638743877386ba768476))).map Grid.toRows)
private def box30654_14_gram29_run32 : Option (Grid 12) := box30654_14_gram29_run32Rows.map Grid.ofRows
private theorem box30654_14_gram29_run32_eq : (box30654_14_gram29_run0.bind (run row30654Orientation.signs 13 0xb364b462b3a963a864b742b786a764a7638743877386ba768476)) = box30654_14_gram29_run32 := by decide +kernel

private theorem box30654_14_gram29_run : box30654_14_gram28_left.bind (run row30654Orientation.signs 45 0xb364b462b3a963a864b742b786a764a7638743877386ba768476b27676a48674a764a36473648463ba42764263a864b742b764a742a743877386b4768476b27676a48674a764846363a864b78476a365b46276b863b8b286a576) = box30654_14_gram29_run32 :=
  run_from_eq row30654Orientation.signs 32 13 0xb364b462b3a963a864b742b786a764a7638743877386ba768476b27676a48674a764a36473648463ba42764263a864b742b764a742a743877386b4768476b27676a48674a764846363a864b78476a365b46276b863b8b286a576 box30654_14_gram29_run0_eq (box30654_14_gram29_run32_eq)

def box30654_14_gram29 : Tree 12 := .close 45 0xb364b462b3a963a864b742b786a764a7638743877386ba768476b27676a48674a764a36473648463ba42764263a864b742b764a742a743877386b4768476b27676a48674a764846363a864b78476a365b46276b863b8b286a576
private theorem box30654_14_gram29_checked : box30654_14_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box30654_14_gram29_run (by decide +kernel)

private def box30654_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_14_gram28_right.bind (run row30654Orientation.signs 21 0xb764b46264b742b7b476b27676a464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738576a4b473))).map Grid.toRows)
private def box30654_14_gram30_run0 : Option (Grid 12) := box30654_14_gram30_run0Rows.map Grid.ofRows
private theorem box30654_14_gram30_run0_eq : (box30654_14_gram28_right.bind (run row30654Orientation.signs 21 0xb764b46264b742b7b476b27676a464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738576a4b473)) = box30654_14_gram30_run0 := by decide +kernel

private theorem box30654_14_gram30_run : box30654_14_gram28_right.bind (run row30654Orientation.signs 21 0xb764b46264b742b7b476b27676a464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738576a4b473) = box30654_14_gram30_run0 :=
  box30654_14_gram30_run0_eq

def box30654_14_gram30 : Tree 12 := .close 21 0xb764b46264b742b7b476b27676a464b776a464b7b4a676a464b7b4a6ba85b47364b7a586738576a4b473
private theorem box30654_14_gram30_checked : box30654_14_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_14_gram30_run (by decide +kernel)

def box30654_14_gram28 : Tree 12 := .split 44 0x64b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a464b776a464b776a464b776a464b776a4b47364b77385638576a486b764b764a775b6 6 8 (-83334883042753) box30654_14_gram29 box30654_14_gram30
private theorem box30654_14_gram28_checked : box30654_14_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_14_gram28_run box30654_14_gram28_left_eq box30654_14_gram28_right_eq box30654_14_gram29_checked box30654_14_gram30_checked

def box30654_14_gram0 : Tree 12 := .split 4 0x53b842a7b47376a2 6 7 (115280204358797) box30654_14_gram1 box30654_14_gram28
private theorem box30654_14_gram0_checked : box30654_14_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_14_start = true :=
  Tree.checkToFrom_split_eq box30654_14_gram0_run box30654_14_gram0_left_eq box30654_14_gram0_right_eq box30654_14_gram1_checked box30654_14_gram28_checked

def box30654_14 : CoherenceTree 12 := .box box30654_14_gram0

theorem box30654_14_checked : box30654_14.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30654_14_gram0)
    box30654_14_start_eq box30654_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
