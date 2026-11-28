module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12898_7_start : Option (Grid 12) := box12898_7_startRows.map Grid.ofRows
private theorem box12898_7_start_eq : (some (angleStart row12898Pattern row12898Cuts (206373934487043, 206743370393976))) = box12898_7_start := by decide +kernel

private def box12898_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_start.bind (run row12898Orientation.signs 7 0x213032609062603232606032b295))).map Grid.toRows)
private def box12898_7_gram0_run0 : Option (Grid 12) := box12898_7_gram0_run0Rows.map Grid.ofRows
private theorem box12898_7_gram0_run0_eq : (box12898_7_start.bind (run row12898Orientation.signs 7 0x213032609062603232606032b295)) = box12898_7_gram0_run0 := by decide +kernel

private theorem box12898_7_gram0_run : box12898_7_start.bind (run row12898Orientation.signs 7 0x213032609062603232606032b295) = box12898_7_gram0_run0 :=
  box12898_7_gram0_run0_eq

private def box12898_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram0_run0 0 0 6 7 (113944985933378) false).map Grid.toRows)
private def box12898_7_gram0_left : Option (Grid 12) := box12898_7_gram0_leftRows.map Grid.ofRows
private theorem box12898_7_gram0_left_eq : splitChild? row12898Orientation.signs box12898_7_gram0_run0 0 0 6 7 (113944985933378) false = box12898_7_gram0_left := by decide +kernel

private def box12898_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram0_run0 0 0 6 7 (113944985933378) true).map Grid.toRows)
private def box12898_7_gram0_right : Option (Grid 12) := box12898_7_gram0_rightRows.map Grid.ofRows
private theorem box12898_7_gram0_right_eq : splitChild? row12898Orientation.signs box12898_7_gram0_run0 0 0 6 7 (113944985933378) true = box12898_7_gram0_right := by decide +kernel

private theorem box12898_7_gram1_run : box12898_7_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram0_left

private def box12898_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram0_left 0 0 7 8 (121417652074144) false).map Grid.toRows)
private def box12898_7_gram1_left : Option (Grid 12) := box12898_7_gram1_leftRows.map Grid.ofRows
private theorem box12898_7_gram1_left_eq : splitChild? row12898Orientation.signs box12898_7_gram0_left 0 0 7 8 (121417652074144) false = box12898_7_gram1_left := by decide +kernel

private def box12898_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram0_left 0 0 7 8 (121417652074144) true).map Grid.toRows)
private def box12898_7_gram1_right : Option (Grid 12) := box12898_7_gram1_rightRows.map Grid.ofRows
private theorem box12898_7_gram1_right_eq : splitChild? row12898Orientation.signs box12898_7_gram0_left 0 0 7 8 (121417652074144) true = box12898_7_gram1_right := by decide +kernel

private def box12898_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram1_left.bind (run row12898Orientation.signs 2 0x70838173))).map Grid.toRows)
private def box12898_7_gram2_run0 : Option (Grid 12) := box12898_7_gram2_run0Rows.map Grid.ofRows
private theorem box12898_7_gram2_run0_eq : (box12898_7_gram1_left.bind (run row12898Orientation.signs 2 0x70838173)) = box12898_7_gram2_run0 := by decide +kernel

private theorem box12898_7_gram2_run : box12898_7_gram1_left.bind (run row12898Orientation.signs 2 0x70838173) = box12898_7_gram2_run0 :=
  box12898_7_gram2_run0_eq

private def box12898_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram2_run0 0 0 6 7 (67545793703079) false).map Grid.toRows)
private def box12898_7_gram2_left : Option (Grid 12) := box12898_7_gram2_leftRows.map Grid.ofRows
private theorem box12898_7_gram2_left_eq : splitChild? row12898Orientation.signs box12898_7_gram2_run0 0 0 6 7 (67545793703079) false = box12898_7_gram2_left := by decide +kernel

private def box12898_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram2_run0 0 0 6 7 (67545793703079) true).map Grid.toRows)
private def box12898_7_gram2_right : Option (Grid 12) := box12898_7_gram2_rightRows.map Grid.ofRows
private theorem box12898_7_gram2_right_eq : splitChild? row12898Orientation.signs box12898_7_gram2_run0 0 0 6 7 (67545793703079) true = box12898_7_gram2_right := by decide +kernel

private theorem box12898_7_gram3_run : box12898_7_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram2_left

private def box12898_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram2_left 0 0 7 8 (82228106094258) false).map Grid.toRows)
private def box12898_7_gram3_left : Option (Grid 12) := box12898_7_gram3_leftRows.map Grid.ofRows
private theorem box12898_7_gram3_left_eq : splitChild? row12898Orientation.signs box12898_7_gram2_left 0 0 7 8 (82228106094258) false = box12898_7_gram3_left := by decide +kernel

private def box12898_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram2_left 0 0 7 8 (82228106094258) true).map Grid.toRows)
private def box12898_7_gram3_right : Option (Grid 12) := box12898_7_gram3_rightRows.map Grid.ofRows
private theorem box12898_7_gram3_right_eq : splitChild? row12898Orientation.signs box12898_7_gram2_left 0 0 7 8 (82228106094258) true = box12898_7_gram3_right := by decide +kernel

private def box12898_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_7_gram4_run0 : Option (Grid 12) := box12898_7_gram4_run0Rows.map Grid.ofRows
private theorem box12898_7_gram4_run0_eq : (box12898_7_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_7_gram4_run0 := by decide +kernel

private theorem box12898_7_gram4_run : box12898_7_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_7_gram4_run0 :=
  box12898_7_gram4_run0_eq

def box12898_7_gram4 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_7_gram4_checked : box12898_7_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram4_run (by decide +kernel)

private def box12898_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram3_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_7_gram5_run0 : Option (Grid 12) := box12898_7_gram5_run0Rows.map Grid.ofRows
private theorem box12898_7_gram5_run0_eq : (box12898_7_gram3_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_7_gram5_run0 := by decide +kernel

private theorem box12898_7_gram5_run : box12898_7_gram3_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_7_gram5_run0 :=
  box12898_7_gram5_run0_eq

private def box12898_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram5_run0 0 0 6 7 (44346197587929) false).map Grid.toRows)
private def box12898_7_gram5_left : Option (Grid 12) := box12898_7_gram5_leftRows.map Grid.ofRows
private theorem box12898_7_gram5_left_eq : splitChild? row12898Orientation.signs box12898_7_gram5_run0 0 0 6 7 (44346197587929) false = box12898_7_gram5_left := by decide +kernel

private def box12898_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram5_run0 0 0 6 7 (44346197587929) true).map Grid.toRows)
private def box12898_7_gram5_right : Option (Grid 12) := box12898_7_gram5_rightRows.map Grid.ofRows
private theorem box12898_7_gram5_right_eq : splitChild? row12898Orientation.signs box12898_7_gram5_run0 0 0 6 7 (44346197587929) true = box12898_7_gram5_right := by decide +kernel

private def box12898_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram5_left.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_7_gram6_run0 : Option (Grid 12) := box12898_7_gram6_run0Rows.map Grid.ofRows
private theorem box12898_7_gram6_run0_eq : (box12898_7_gram5_left.bind (run row12898Orientation.signs 1 0xb673)) = box12898_7_gram6_run0 := by decide +kernel

private theorem box12898_7_gram6_run : box12898_7_gram5_left.bind (run row12898Orientation.signs 1 0xb673) = box12898_7_gram6_run0 :=
  box12898_7_gram6_run0_eq

private def box12898_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram6_run0 0 0 7 8 (101822879084201) false).map Grid.toRows)
private def box12898_7_gram6_left : Option (Grid 12) := box12898_7_gram6_leftRows.map Grid.ofRows
private theorem box12898_7_gram6_left_eq : splitChild? row12898Orientation.signs box12898_7_gram6_run0 0 0 7 8 (101822879084201) false = box12898_7_gram6_left := by decide +kernel

private def box12898_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram6_run0 0 0 7 8 (101822879084201) true).map Grid.toRows)
private def box12898_7_gram6_right : Option (Grid 12) := box12898_7_gram6_rightRows.map Grid.ofRows
private theorem box12898_7_gram6_right_eq : splitChild? row12898Orientation.signs box12898_7_gram6_run0 0 0 7 8 (101822879084201) true = box12898_7_gram6_right := by decide +kernel

private def box12898_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram6_left.bind (run row12898Orientation.signs 18 0x9286827692b5b2738273726372b12130321021b971a8b1837183726363b881a7b687b387))).map Grid.toRows)
private def box12898_7_gram7_run0 : Option (Grid 12) := box12898_7_gram7_run0Rows.map Grid.ofRows
private theorem box12898_7_gram7_run0_eq : (box12898_7_gram6_left.bind (run row12898Orientation.signs 18 0x9286827692b5b2738273726372b12130321021b971a8b1837183726363b881a7b687b387)) = box12898_7_gram7_run0 := by decide +kernel

private theorem box12898_7_gram7_run : box12898_7_gram6_left.bind (run row12898Orientation.signs 18 0x9286827692b5b2738273726372b12130321021b971a8b1837183726363b881a7b687b387) = box12898_7_gram7_run0 :=
  box12898_7_gram7_run0_eq

def box12898_7_gram7 : Tree 12 := .close 18 0x9286827692b5b2738273726372b12130321021b971a8b1837183726363b881a7b687b387
private theorem box12898_7_gram7_checked : box12898_7_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram7_run (by decide +kernel)

private def box12898_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram6_right.bind (run row12898Orientation.signs 32 0x632060b832b7b6737263b092903191b09380326063b872b860b882b693769076b183b673b073b163706390b2b062603281703260613063b860879076b673b0736073706363b8b687b38797869783))).map Grid.toRows)
private def box12898_7_gram8_run0 : Option (Grid 12) := box12898_7_gram8_run0Rows.map Grid.ofRows
private theorem box12898_7_gram8_run0_eq : (box12898_7_gram6_right.bind (run row12898Orientation.signs 32 0x632060b832b7b6737263b092903191b09380326063b872b860b882b693769076b183b673b073b163706390b2b062603281703260613063b860879076b673b0736073706363b8b687b38797869783)) = box12898_7_gram8_run0 := by decide +kernel

private def box12898_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram8_run0.bind (run row12898Orientation.signs 7 0x632060b832b7b6737263b0929031))).map Grid.toRows)
private def box12898_7_gram8_run32 : Option (Grid 12) := box12898_7_gram8_run32Rows.map Grid.ofRows
private theorem box12898_7_gram8_run32_eq : (box12898_7_gram8_run0.bind (run row12898Orientation.signs 7 0x632060b832b7b6737263b0929031)) = box12898_7_gram8_run32 := by decide +kernel

private theorem box12898_7_gram8_run : box12898_7_gram6_right.bind (run row12898Orientation.signs 39 0x632060b832b7b6737263b092903191b09380326063b872b860b882b693769076b183b673b073b163706390b2b062603281703260613063b860879076b673b0736073706363b8b687b38797869783) = box12898_7_gram8_run32 :=
  run_from_eq row12898Orientation.signs 32 7 0x632060b832b7b6737263b092903191b09380326063b872b860b882b693769076b183b673b073b163706390b2b062603281703260613063b860879076b673b0736073706363b8b687b38797869783 box12898_7_gram8_run0_eq (box12898_7_gram8_run32_eq)

def box12898_7_gram8 : Tree 12 := .close 39 0x632060b832b7b6737263b092903191b09380326063b872b860b882b693769076b183b673b073b163706390b2b062603281703260613063b860879076b673b0736073706363b8b687b38797869783
private theorem box12898_7_gram8_checked : box12898_7_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram8_run (by decide +kernel)

def box12898_7_gram6 : Tree 12 := .split 1 0xb673 7 8 (101822879084201) box12898_7_gram7 box12898_7_gram8
private theorem box12898_7_gram6_checked : box12898_7_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram6_run box12898_7_gram6_left_eq box12898_7_gram6_right_eq box12898_7_gram7_checked box12898_7_gram8_checked

private theorem box12898_7_gram9_run : box12898_7_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram5_right

private def box12898_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram5_right 0 0 7 8 (101822879084201) false).map Grid.toRows)
private def box12898_7_gram9_left : Option (Grid 12) := box12898_7_gram9_leftRows.map Grid.ofRows
private theorem box12898_7_gram9_left_eq : splitChild? row12898Orientation.signs box12898_7_gram5_right 0 0 7 8 (101822879084201) false = box12898_7_gram9_left := by decide +kernel

private def box12898_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram5_right 0 0 7 8 (101822879084201) true).map Grid.toRows)
private def box12898_7_gram9_right : Option (Grid 12) := box12898_7_gram9_rightRows.map Grid.ofRows
private theorem box12898_7_gram9_right_eq : splitChild? row12898Orientation.signs box12898_7_gram5_right 0 0 7 8 (101822879084201) true = box12898_7_gram9_right := by decide +kernel

private def box12898_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876))).map Grid.toRows)
private def box12898_7_gram10_run0 : Option (Grid 12) := box12898_7_gram10_run0Rows.map Grid.ofRows
private theorem box12898_7_gram10_run0_eq : (box12898_7_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876)) = box12898_7_gram10_run0 := by decide +kernel

private theorem box12898_7_gram10_run : box12898_7_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876) = box12898_7_gram10_run0 :=
  box12898_7_gram10_run0_eq

def box12898_7_gram10 : Tree 12 := .close 4 0x71a881a7a187a876
private theorem box12898_7_gram10_checked : box12898_7_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram10_run (by decide +kernel)

private def box12898_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram9_right.bind (run row12898Orientation.signs 2 0xb183b387))).map Grid.toRows)
private def box12898_7_gram11_run0 : Option (Grid 12) := box12898_7_gram11_run0Rows.map Grid.ofRows
private theorem box12898_7_gram11_run0_eq : (box12898_7_gram9_right.bind (run row12898Orientation.signs 2 0xb183b387)) = box12898_7_gram11_run0 := by decide +kernel

private theorem box12898_7_gram11_run : box12898_7_gram9_right.bind (run row12898Orientation.signs 2 0xb183b387) = box12898_7_gram11_run0 :=
  box12898_7_gram11_run0_eq

private def box12898_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram11_run0 0 0 6 7 (55945995645504) false).map Grid.toRows)
private def box12898_7_gram11_left : Option (Grid 12) := box12898_7_gram11_leftRows.map Grid.ofRows
private theorem box12898_7_gram11_left_eq : splitChild? row12898Orientation.signs box12898_7_gram11_run0 0 0 6 7 (55945995645504) false = box12898_7_gram11_left := by decide +kernel

private def box12898_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram11_run0 0 0 6 7 (55945995645504) true).map Grid.toRows)
private def box12898_7_gram11_right : Option (Grid 12) := box12898_7_gram11_rightRows.map Grid.ofRows
private theorem box12898_7_gram11_right_eq : splitChild? row12898Orientation.signs box12898_7_gram11_run0 0 0 6 7 (55945995645504) true = box12898_7_gram11_right := by decide +kernel

private def box12898_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376))).map Grid.toRows)
private def box12898_7_gram12_run0 : Option (Grid 12) := box12898_7_gram12_run0Rows.map Grid.ofRows
private theorem box12898_7_gram12_run0_eq : (box12898_7_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376)) = box12898_7_gram12_run0 := by decide +kernel

private theorem box12898_7_gram12_run : box12898_7_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376) = box12898_7_gram12_run0 :=
  box12898_7_gram12_run0_eq

def box12898_7_gram12 : Tree 12 := .close 5 0xa83181a7a387a876a376
private theorem box12898_7_gram12_checked : box12898_7_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram12_run (by decide +kernel)

private def box12898_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram11_right.bind (run row12898Orientation.signs 28 0x632121306120321061a7217661a3607372632130321072b921b963b86198b687b18781a370a39783b6737263a031a387638797a6a376a076))).map Grid.toRows)
private def box12898_7_gram13_run0 : Option (Grid 12) := box12898_7_gram13_run0Rows.map Grid.ofRows
private theorem box12898_7_gram13_run0_eq : (box12898_7_gram11_right.bind (run row12898Orientation.signs 28 0x632121306120321061a7217661a3607372632130321072b921b963b86198b687b18781a370a39783b6737263a031a387638797a6a376a076)) = box12898_7_gram13_run0 := by decide +kernel

private theorem box12898_7_gram13_run : box12898_7_gram11_right.bind (run row12898Orientation.signs 28 0x632121306120321061a7217661a3607372632130321072b921b963b86198b687b18781a370a39783b6737263a031a387638797a6a376a076) = box12898_7_gram13_run0 :=
  box12898_7_gram13_run0_eq

def box12898_7_gram13 : Tree 12 := .close 28 0x632121306120321061a7217661a3607372632130321072b921b963b86198b687b18781a370a39783b6737263a031a387638797a6a376a076
private theorem box12898_7_gram13_checked : box12898_7_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram13_run (by decide +kernel)

def box12898_7_gram11 : Tree 12 := .split 2 0xb183b387 6 7 (55945995645504) box12898_7_gram12 box12898_7_gram13
private theorem box12898_7_gram11_checked : box12898_7_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram11_run box12898_7_gram11_left_eq box12898_7_gram11_right_eq box12898_7_gram12_checked box12898_7_gram13_checked

def box12898_7_gram9 : Tree 12 := .split 0 0x0 7 8 (101822879084201) box12898_7_gram10 box12898_7_gram11
private theorem box12898_7_gram9_checked : box12898_7_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram9_run box12898_7_gram9_left_eq box12898_7_gram9_right_eq box12898_7_gram10_checked box12898_7_gram11_checked

def box12898_7_gram5 : Tree 12 := .split 1 0xb387 6 7 (44346197587929) box12898_7_gram6 box12898_7_gram9
private theorem box12898_7_gram5_checked : box12898_7_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram5_run box12898_7_gram5_left_eq box12898_7_gram5_right_eq box12898_7_gram6_checked box12898_7_gram9_checked

def box12898_7_gram3 : Tree 12 := .split 0 0x0 7 8 (82228106094258) box12898_7_gram4 box12898_7_gram5
private theorem box12898_7_gram3_checked : box12898_7_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram3_run box12898_7_gram3_left_eq box12898_7_gram3_right_eq box12898_7_gram4_checked box12898_7_gram5_checked

private def box12898_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram2_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_7_gram14_run0 : Option (Grid 12) := box12898_7_gram14_run0Rows.map Grid.ofRows
private theorem box12898_7_gram14_run0_eq : (box12898_7_gram2_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_7_gram14_run0 := by decide +kernel

private theorem box12898_7_gram14_run : box12898_7_gram2_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_7_gram14_run0 :=
  box12898_7_gram14_run0_eq

private def box12898_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram14_run0 0 0 7 8 (82228106094258) false).map Grid.toRows)
private def box12898_7_gram14_left : Option (Grid 12) := box12898_7_gram14_leftRows.map Grid.ofRows
private theorem box12898_7_gram14_left_eq : splitChild? row12898Orientation.signs box12898_7_gram14_run0 0 0 7 8 (82228106094258) false = box12898_7_gram14_left := by decide +kernel

private def box12898_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram14_run0 0 0 7 8 (82228106094258) true).map Grid.toRows)
private def box12898_7_gram14_right : Option (Grid 12) := box12898_7_gram14_rightRows.map Grid.ofRows
private theorem box12898_7_gram14_right_eq : splitChild? row12898Orientation.signs box12898_7_gram14_run0 0 0 7 8 (82228106094258) true = box12898_7_gram14_right := by decide +kernel

private def box12898_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_7_gram15_run0 : Option (Grid 12) := box12898_7_gram15_run0Rows.map Grid.ofRows
private theorem box12898_7_gram15_run0_eq : (box12898_7_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_7_gram15_run0 := by decide +kernel

private theorem box12898_7_gram15_run : box12898_7_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_7_gram15_run0 :=
  box12898_7_gram15_run0_eq

def box12898_7_gram15 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_7_gram15_checked : box12898_7_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram15_run (by decide +kernel)

private def box12898_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram14_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_7_gram16_run0 : Option (Grid 12) := box12898_7_gram16_run0Rows.map Grid.ofRows
private theorem box12898_7_gram16_run0_eq : (box12898_7_gram14_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_7_gram16_run0 := by decide +kernel

private theorem box12898_7_gram16_run : box12898_7_gram14_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_7_gram16_run0 :=
  box12898_7_gram16_run0_eq

private def box12898_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram16_run0 0 0 6 7 (90745389818228) false).map Grid.toRows)
private def box12898_7_gram16_left : Option (Grid 12) := box12898_7_gram16_leftRows.map Grid.ofRows
private theorem box12898_7_gram16_left_eq : splitChild? row12898Orientation.signs box12898_7_gram16_run0 0 0 6 7 (90745389818228) false = box12898_7_gram16_left := by decide +kernel

private def box12898_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram16_run0 0 0 6 7 (90745389818228) true).map Grid.toRows)
private def box12898_7_gram16_right : Option (Grid 12) := box12898_7_gram16_rightRows.map Grid.ofRows
private theorem box12898_7_gram16_right_eq : splitChild? row12898Orientation.signs box12898_7_gram16_run0 0 0 6 7 (90745389818228) true = box12898_7_gram16_right := by decide +kernel

private def box12898_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram16_left.bind (run row12898Orientation.signs 16 0x632121306120321021767263213032102176603161a7619891b2b18381a3a376))).map Grid.toRows)
private def box12898_7_gram17_run0 : Option (Grid 12) := box12898_7_gram17_run0Rows.map Grid.ofRows
private theorem box12898_7_gram17_run0_eq : (box12898_7_gram16_left.bind (run row12898Orientation.signs 16 0x632121306120321021767263213032102176603161a7619891b2b18381a3a376)) = box12898_7_gram17_run0 := by decide +kernel

private theorem box12898_7_gram17_run : box12898_7_gram16_left.bind (run row12898Orientation.signs 16 0x632121306120321021767263213032102176603161a7619891b2b18381a3a376) = box12898_7_gram17_run0 :=
  box12898_7_gram17_run0_eq

def box12898_7_gram17 : Tree 12 := .close 16 0x632121306120321021767263213032102176603161a7619891b2b18381a3a376
private theorem box12898_7_gram17_checked : box12898_7_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram17_run (by decide +kernel)

private def box12898_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram16_right.bind (run row12898Orientation.signs 12 0x612061a7217672637163603161a7619891b2b18381a3a376))).map Grid.toRows)
private def box12898_7_gram18_run0 : Option (Grid 12) := box12898_7_gram18_run0Rows.map Grid.ofRows
private theorem box12898_7_gram18_run0_eq : (box12898_7_gram16_right.bind (run row12898Orientation.signs 12 0x612061a7217672637163603161a7619891b2b18381a3a376)) = box12898_7_gram18_run0 := by decide +kernel

private theorem box12898_7_gram18_run : box12898_7_gram16_right.bind (run row12898Orientation.signs 12 0x612061a7217672637163603161a7619891b2b18381a3a376) = box12898_7_gram18_run0 :=
  box12898_7_gram18_run0_eq

def box12898_7_gram18 : Tree 12 := .close 12 0x612061a7217672637163603161a7619891b2b18381a3a376
private theorem box12898_7_gram18_checked : box12898_7_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram18_run (by decide +kernel)

def box12898_7_gram16 : Tree 12 := .split 1 0xb387 6 7 (90745389818228) box12898_7_gram17 box12898_7_gram18
private theorem box12898_7_gram16_checked : box12898_7_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram16_run box12898_7_gram16_left_eq box12898_7_gram16_right_eq box12898_7_gram17_checked box12898_7_gram18_checked

def box12898_7_gram14 : Tree 12 := .split 2 0x61737263 7 8 (82228106094258) box12898_7_gram15 box12898_7_gram16
private theorem box12898_7_gram14_checked : box12898_7_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram14_run box12898_7_gram14_left_eq box12898_7_gram14_right_eq box12898_7_gram15_checked box12898_7_gram16_checked

def box12898_7_gram2 : Tree 12 := .split 2 0x70838173 6 7 (67545793703079) box12898_7_gram3 box12898_7_gram14
private theorem box12898_7_gram2_checked : box12898_7_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram2_run box12898_7_gram2_left_eq box12898_7_gram2_right_eq box12898_7_gram3_checked box12898_7_gram14_checked

private theorem box12898_7_gram19_run : box12898_7_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram1_right

private def box12898_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram1_right 0 0 6 7 (67545793703079) false).map Grid.toRows)
private def box12898_7_gram19_left : Option (Grid 12) := box12898_7_gram19_leftRows.map Grid.ofRows
private theorem box12898_7_gram19_left_eq : splitChild? row12898Orientation.signs box12898_7_gram1_right 0 0 6 7 (67545793703079) false = box12898_7_gram19_left := by decide +kernel

private def box12898_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram1_right 0 0 6 7 (67545793703079) true).map Grid.toRows)
private def box12898_7_gram19_right : Option (Grid 12) := box12898_7_gram19_rightRows.map Grid.ofRows
private theorem box12898_7_gram19_right_eq : splitChild? row12898Orientation.signs box12898_7_gram1_right 0 0 6 7 (67545793703079) true = box12898_7_gram19_right := by decide +kernel

private theorem box12898_7_gram20_run : box12898_7_gram19_left.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram19_left :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram19_left

private def box12898_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram19_left 0 0 7 8 (164080511234060) false).map Grid.toRows)
private def box12898_7_gram20_left : Option (Grid 12) := box12898_7_gram20_leftRows.map Grid.ofRows
private theorem box12898_7_gram20_left_eq : splitChild? row12898Orientation.signs box12898_7_gram19_left 0 0 7 8 (164080511234060) false = box12898_7_gram20_left := by decide +kernel

private def box12898_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram19_left 0 0 7 8 (164080511234060) true).map Grid.toRows)
private def box12898_7_gram20_right : Option (Grid 12) := box12898_7_gram20_rightRows.map Grid.ofRows
private theorem box12898_7_gram20_right_eq : splitChild? row12898Orientation.signs box12898_7_gram19_left 0 0 7 8 (164080511234060) true = box12898_7_gram20_right := by decide +kernel

private theorem box12898_7_gram21_run : box12898_7_gram20_left.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram20_left :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram20_left

private def box12898_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram20_left 0 0 6 7 (44346197587929) false).map Grid.toRows)
private def box12898_7_gram21_left : Option (Grid 12) := box12898_7_gram21_leftRows.map Grid.ofRows
private theorem box12898_7_gram21_left_eq : splitChild? row12898Orientation.signs box12898_7_gram20_left 0 0 6 7 (44346197587929) false = box12898_7_gram21_left := by decide +kernel

private def box12898_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram20_left 0 0 6 7 (44346197587929) true).map Grid.toRows)
private def box12898_7_gram21_right : Option (Grid 12) := box12898_7_gram21_rightRows.map Grid.ofRows
private theorem box12898_7_gram21_right_eq : splitChild? row12898Orientation.signs box12898_7_gram20_left 0 0 6 7 (44346197587929) true = box12898_7_gram21_right := by decide +kernel

private def box12898_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram21_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_7_gram22_run0 : Option (Grid 12) := box12898_7_gram22_run0Rows.map Grid.ofRows
private theorem box12898_7_gram22_run0_eq : (box12898_7_gram21_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_7_gram22_run0 := by decide +kernel

private theorem box12898_7_gram22_run : box12898_7_gram21_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_7_gram22_run0 :=
  box12898_7_gram22_run0_eq

private def box12898_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram22_run0 0 0 7 8 (142749081654102) false).map Grid.toRows)
private def box12898_7_gram22_left : Option (Grid 12) := box12898_7_gram22_leftRows.map Grid.ofRows
private theorem box12898_7_gram22_left_eq : splitChild? row12898Orientation.signs box12898_7_gram22_run0 0 0 7 8 (142749081654102) false = box12898_7_gram22_left := by decide +kernel

private def box12898_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram22_run0 0 0 7 8 (142749081654102) true).map Grid.toRows)
private def box12898_7_gram22_right : Option (Grid 12) := box12898_7_gram22_rightRows.map Grid.ofRows
private theorem box12898_7_gram22_right_eq : splitChild? row12898Orientation.signs box12898_7_gram22_run0 0 0 7 8 (142749081654102) true = box12898_7_gram22_right := by decide +kernel

private def box12898_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram22_left.bind (run row12898Orientation.signs 8 0x91b275b997869783b18393b8b3878173))).map Grid.toRows)
private def box12898_7_gram23_run0 : Option (Grid 12) := box12898_7_gram23_run0Rows.map Grid.ofRows
private theorem box12898_7_gram23_run0_eq : (box12898_7_gram22_left.bind (run row12898Orientation.signs 8 0x91b275b997869783b18393b8b3878173)) = box12898_7_gram23_run0 := by decide +kernel

private theorem box12898_7_gram23_run : box12898_7_gram22_left.bind (run row12898Orientation.signs 8 0x91b275b997869783b18393b8b3878173) = box12898_7_gram23_run0 :=
  box12898_7_gram23_run0_eq

private def box12898_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram23_run0 0 0 6 7 (32746399530354) false).map Grid.toRows)
private def box12898_7_gram23_left : Option (Grid 12) := box12898_7_gram23_leftRows.map Grid.ofRows
private theorem box12898_7_gram23_left_eq : splitChild? row12898Orientation.signs box12898_7_gram23_run0 0 0 6 7 (32746399530354) false = box12898_7_gram23_left := by decide +kernel

private def box12898_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram23_run0 0 0 6 7 (32746399530354) true).map Grid.toRows)
private def box12898_7_gram23_right : Option (Grid 12) := box12898_7_gram23_rightRows.map Grid.ofRows
private theorem box12898_7_gram23_right_eq : splitChild? row12898Orientation.signs box12898_7_gram23_run0 0 0 6 7 (32746399530354) true = box12898_7_gram23_right := by decide +kernel

private def box12898_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram23_left.bind (run row12898Orientation.signs 30 0x95626532324192319321432121305320321053b953b765a76597219743a6a3769376327691767295619464a37263613075b963b8b6879786a376b673))).map Grid.toRows)
private def box12898_7_gram24_run0 : Option (Grid 12) := box12898_7_gram24_run0Rows.map Grid.ofRows
private theorem box12898_7_gram24_run0_eq : (box12898_7_gram23_left.bind (run row12898Orientation.signs 30 0x95626532324192319321432121305320321053b953b765a76597219743a6a3769376327691767295619464a37263613075b963b8b6879786a376b673)) = box12898_7_gram24_run0 := by decide +kernel

private theorem box12898_7_gram24_run : box12898_7_gram23_left.bind (run row12898Orientation.signs 30 0x95626532324192319321432121305320321053b953b765a76597219743a6a3769376327691767295619464a37263613075b963b8b6879786a376b673) = box12898_7_gram24_run0 :=
  box12898_7_gram24_run0_eq

def box12898_7_gram24 : Tree 12 := .close 30 0x95626532324192319321432121305320321053b953b765a76597219743a6a3769376327691767295619464a37263613075b963b8b6879786a376b673
private theorem box12898_7_gram24_checked : box12898_7_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram24_run (by decide +kernel)

private def box12898_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram23_right.bind (run row12898Orientation.signs 11 0x3120219732767263321072b9219797a6a97672957263))).map Grid.toRows)
private def box12898_7_gram25_run0 : Option (Grid 12) := box12898_7_gram25_run0Rows.map Grid.ofRows
private theorem box12898_7_gram25_run0_eq : (box12898_7_gram23_right.bind (run row12898Orientation.signs 11 0x3120219732767263321072b9219797a6a97672957263)) = box12898_7_gram25_run0 := by decide +kernel

private theorem box12898_7_gram25_run : box12898_7_gram23_right.bind (run row12898Orientation.signs 11 0x3120219732767263321072b9219797a6a97672957263) = box12898_7_gram25_run0 :=
  box12898_7_gram25_run0_eq

def box12898_7_gram25 : Tree 12 := .close 11 0x3120219732767263321072b9219797a6a97672957263
private theorem box12898_7_gram25_checked : box12898_7_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram25_run (by decide +kernel)

def box12898_7_gram23 : Tree 12 := .split 8 0x91b275b997869783b18393b8b3878173 6 7 (32746399530354) box12898_7_gram24 box12898_7_gram25
private theorem box12898_7_gram23_checked : box12898_7_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram23_run box12898_7_gram23_left_eq box12898_7_gram23_right_eq box12898_7_gram24_checked box12898_7_gram25_checked

private def box12898_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram22_right.bind (run row12898Orientation.signs 5 0x9376978393b8b3879786))).map Grid.toRows)
private def box12898_7_gram26_run0 : Option (Grid 12) := box12898_7_gram26_run0Rows.map Grid.ofRows
private theorem box12898_7_gram26_run0_eq : (box12898_7_gram22_right.bind (run row12898Orientation.signs 5 0x9376978393b8b3879786)) = box12898_7_gram26_run0 := by decide +kernel

private theorem box12898_7_gram26_run : box12898_7_gram22_right.bind (run row12898Orientation.signs 5 0x9376978393b8b3879786) = box12898_7_gram26_run0 :=
  box12898_7_gram26_run0_eq

private def box12898_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram26_run0 0 0 6 7 (32746399530354) false).map Grid.toRows)
private def box12898_7_gram26_left : Option (Grid 12) := box12898_7_gram26_leftRows.map Grid.ofRows
private theorem box12898_7_gram26_left_eq : splitChild? row12898Orientation.signs box12898_7_gram26_run0 0 0 6 7 (32746399530354) false = box12898_7_gram26_left := by decide +kernel

private def box12898_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram26_run0 0 0 6 7 (32746399530354) true).map Grid.toRows)
private def box12898_7_gram26_right : Option (Grid 12) := box12898_7_gram26_rightRows.map Grid.ofRows
private theorem box12898_7_gram26_right_eq : splitChild? row12898Orientation.signs box12898_7_gram26_run0 0 0 6 7 (32746399530354) true = box12898_7_gram26_right := by decide +kernel

private def box12898_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram26_left.bind (run row12898Orientation.signs 13 0x321021979276327672632130321021979786978372b972a69376))).map Grid.toRows)
private def box12898_7_gram27_run0 : Option (Grid 12) := box12898_7_gram27_run0Rows.map Grid.ofRows
private theorem box12898_7_gram27_run0_eq : (box12898_7_gram26_left.bind (run row12898Orientation.signs 13 0x321021979276327672632130321021979786978372b972a69376)) = box12898_7_gram27_run0 := by decide +kernel

private theorem box12898_7_gram27_run : box12898_7_gram26_left.bind (run row12898Orientation.signs 13 0x321021979276327672632130321021979786978372b972a69376) = box12898_7_gram27_run0 :=
  box12898_7_gram27_run0_eq

def box12898_7_gram27 : Tree 12 := .close 13 0x321021979276327672632130321021979786978372b972a69376
private theorem box12898_7_gram27_checked : box12898_7_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram27_run (by decide +kernel)

private def box12898_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram26_right.bind (run row12898Orientation.signs 28 0x219792769783726393b2213032102197327672632130321072b9219797832130321072b921979376978372b99376978372a6978693769783))).map Grid.toRows)
private def box12898_7_gram28_run0 : Option (Grid 12) := box12898_7_gram28_run0Rows.map Grid.ofRows
private theorem box12898_7_gram28_run0_eq : (box12898_7_gram26_right.bind (run row12898Orientation.signs 28 0x219792769783726393b2213032102197327672632130321072b9219797832130321072b921979376978372b99376978372a6978693769783)) = box12898_7_gram28_run0 := by decide +kernel

private theorem box12898_7_gram28_run : box12898_7_gram26_right.bind (run row12898Orientation.signs 28 0x219792769783726393b2213032102197327672632130321072b9219797832130321072b921979376978372b99376978372a6978693769783) = box12898_7_gram28_run0 :=
  box12898_7_gram28_run0_eq

def box12898_7_gram28 : Tree 12 := .close 28 0x219792769783726393b2213032102197327672632130321072b9219797832130321072b921979376978372b99376978372a6978693769783
private theorem box12898_7_gram28_checked : box12898_7_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram28_run (by decide +kernel)

def box12898_7_gram26 : Tree 12 := .split 5 0x9376978393b8b3879786 6 7 (32746399530354) box12898_7_gram27 box12898_7_gram28
private theorem box12898_7_gram26_checked : box12898_7_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram26_run box12898_7_gram26_left_eq box12898_7_gram26_right_eq box12898_7_gram27_checked box12898_7_gram28_checked

def box12898_7_gram22 : Tree 12 := .split 1 0x7263 7 8 (142749081654102) box12898_7_gram23 box12898_7_gram26
private theorem box12898_7_gram22_checked : box12898_7_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram22_run box12898_7_gram22_left_eq box12898_7_gram22_right_eq box12898_7_gram23_checked box12898_7_gram26_checked

private def box12898_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram21_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_7_gram29_run0 : Option (Grid 12) := box12898_7_gram29_run0Rows.map Grid.ofRows
private theorem box12898_7_gram29_run0_eq : (box12898_7_gram21_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_7_gram29_run0 := by decide +kernel

private theorem box12898_7_gram29_run : box12898_7_gram21_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_7_gram29_run0 :=
  box12898_7_gram29_run0_eq

private def box12898_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram29_run0 0 0 7 8 (142749081654102) false).map Grid.toRows)
private def box12898_7_gram29_left : Option (Grid 12) := box12898_7_gram29_leftRows.map Grid.ofRows
private theorem box12898_7_gram29_left_eq : splitChild? row12898Orientation.signs box12898_7_gram29_run0 0 0 7 8 (142749081654102) false = box12898_7_gram29_left := by decide +kernel

private def box12898_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram29_run0 0 0 7 8 (142749081654102) true).map Grid.toRows)
private def box12898_7_gram29_right : Option (Grid 12) := box12898_7_gram29_rightRows.map Grid.ofRows
private theorem box12898_7_gram29_right_eq : splitChild? row12898Orientation.signs box12898_7_gram29_run0 0 0 7 8 (142749081654102) true = box12898_7_gram29_right := by decide +kernel

private def box12898_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram29_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173))).map Grid.toRows)
private def box12898_7_gram30_run0 : Option (Grid 12) := box12898_7_gram30_run0Rows.map Grid.ofRows
private theorem box12898_7_gram30_run0_eq : (box12898_7_gram29_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173)) = box12898_7_gram30_run0 := by decide +kernel

private theorem box12898_7_gram30_run : box12898_7_gram29_left.bind (run row12898Orientation.signs 6 0x91b29783b18393b8b3878173) = box12898_7_gram30_run0 :=
  box12898_7_gram30_run0_eq

private def box12898_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram30_run0 0 0 6 7 (55945995645504) false).map Grid.toRows)
private def box12898_7_gram30_left : Option (Grid 12) := box12898_7_gram30_leftRows.map Grid.ofRows
private theorem box12898_7_gram30_left_eq : splitChild? row12898Orientation.signs box12898_7_gram30_run0 0 0 6 7 (55945995645504) false = box12898_7_gram30_left := by decide +kernel

private def box12898_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram30_run0 0 0 6 7 (55945995645504) true).map Grid.toRows)
private def box12898_7_gram30_right : Option (Grid 12) := box12898_7_gram30_rightRows.map Grid.ofRows
private theorem box12898_7_gram30_right_eq : splitChild? row12898Orientation.signs box12898_7_gram30_run0 0 0 6 7 (55945995645504) true = box12898_7_gram30_right := by decide +kernel

private def box12898_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram30_left.bind (run row12898Orientation.signs 3 0x72b997867263))).map Grid.toRows)
private def box12898_7_gram31_run0 : Option (Grid 12) := box12898_7_gram31_run0Rows.map Grid.ofRows
private theorem box12898_7_gram31_run0_eq : (box12898_7_gram30_left.bind (run row12898Orientation.signs 3 0x72b997867263)) = box12898_7_gram31_run0 := by decide +kernel

private theorem box12898_7_gram31_run : box12898_7_gram30_left.bind (run row12898Orientation.signs 3 0x72b997867263) = box12898_7_gram31_run0 :=
  box12898_7_gram31_run0_eq

private def box12898_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram31_run0 0 0 7 8 (132083366864123) false).map Grid.toRows)
private def box12898_7_gram31_left : Option (Grid 12) := box12898_7_gram31_leftRows.map Grid.ofRows
private theorem box12898_7_gram31_left_eq : splitChild? row12898Orientation.signs box12898_7_gram31_run0 0 0 7 8 (132083366864123) false = box12898_7_gram31_left := by decide +kernel

private def box12898_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram31_run0 0 0 7 8 (132083366864123) true).map Grid.toRows)
private def box12898_7_gram31_right : Option (Grid 12) := box12898_7_gram31_rightRows.map Grid.ofRows
private theorem box12898_7_gram31_right_eq : splitChild? row12898Orientation.signs box12898_7_gram31_run0 0 0 7 8 (132083366864123) true = box12898_7_gram31_right := by decide +kernel

private def box12898_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram31_left.bind (run row12898Orientation.signs 17 0x321032b9219797a6a97693769276729572632130321075b993b72197b38763879786))).map Grid.toRows)
private def box12898_7_gram32_run0 : Option (Grid 12) := box12898_7_gram32_run0Rows.map Grid.ofRows
private theorem box12898_7_gram32_run0_eq : (box12898_7_gram31_left.bind (run row12898Orientation.signs 17 0x321032b9219797a6a97693769276729572632130321075b993b72197b38763879786)) = box12898_7_gram32_run0 := by decide +kernel

private theorem box12898_7_gram32_run : box12898_7_gram31_left.bind (run row12898Orientation.signs 17 0x321032b9219797a6a97693769276729572632130321075b993b72197b38763879786) = box12898_7_gram32_run0 :=
  box12898_7_gram32_run0_eq

def box12898_7_gram32 : Tree 12 := .close 17 0x321032b9219797a6a97693769276729572632130321075b993b72197b38763879786
private theorem box12898_7_gram32_checked : box12898_7_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram32_run (by decide +kernel)

private def box12898_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram31_right.bind (run row12898Orientation.signs 11 0x3120219732767263321072b921979786978393b79786))).map Grid.toRows)
private def box12898_7_gram33_run0 : Option (Grid 12) := box12898_7_gram33_run0Rows.map Grid.ofRows
private theorem box12898_7_gram33_run0_eq : (box12898_7_gram31_right.bind (run row12898Orientation.signs 11 0x3120219732767263321072b921979786978393b79786)) = box12898_7_gram33_run0 := by decide +kernel

private theorem box12898_7_gram33_run : box12898_7_gram31_right.bind (run row12898Orientation.signs 11 0x3120219732767263321072b921979786978393b79786) = box12898_7_gram33_run0 :=
  box12898_7_gram33_run0_eq

def box12898_7_gram33 : Tree 12 := .close 11 0x3120219732767263321072b921979786978393b79786
private theorem box12898_7_gram33_checked : box12898_7_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram33_run (by decide +kernel)

def box12898_7_gram31 : Tree 12 := .split 3 0x72b997867263 7 8 (132083366864123) box12898_7_gram32 box12898_7_gram33
private theorem box12898_7_gram31_checked : box12898_7_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram31_run box12898_7_gram31_left_eq box12898_7_gram31_right_eq box12898_7_gram32_checked box12898_7_gram33_checked

private def box12898_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram30_right.bind (run row12898Orientation.signs 8 0x3260603161a7619881a39786a3766173))).map Grid.toRows)
private def box12898_7_gram34_run0 : Option (Grid 12) := box12898_7_gram34_run0Rows.map Grid.ofRows
private theorem box12898_7_gram34_run0_eq : (box12898_7_gram30_right.bind (run row12898Orientation.signs 8 0x3260603161a7619881a39786a3766173)) = box12898_7_gram34_run0 := by decide +kernel

private theorem box12898_7_gram34_run : box12898_7_gram30_right.bind (run row12898Orientation.signs 8 0x3260603161a7619881a39786a3766173) = box12898_7_gram34_run0 :=
  box12898_7_gram34_run0_eq

private def box12898_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram34_run0 0 0 7 8 (132083366864123) false).map Grid.toRows)
private def box12898_7_gram34_left : Option (Grid 12) := box12898_7_gram34_leftRows.map Grid.ofRows
private theorem box12898_7_gram34_left_eq : splitChild? row12898Orientation.signs box12898_7_gram34_run0 0 0 7 8 (132083366864123) false = box12898_7_gram34_left := by decide +kernel

private def box12898_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram34_run0 0 0 7 8 (132083366864123) true).map Grid.toRows)
private def box12898_7_gram34_right : Option (Grid 12) := box12898_7_gram34_rightRows.map Grid.ofRows
private theorem box12898_7_gram34_right_eq : splitChild? row12898Orientation.signs box12898_7_gram34_run0 0 0 7 8 (132083366864123) true = box12898_7_gram34_right := by decide +kernel

private def box12898_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram34_left.bind (run row12898Orientation.signs 17 0x7263726121306120321072b99786217697837263603172b993b761a7b38763877183))).map Grid.toRows)
private def box12898_7_gram35_run0 : Option (Grid 12) := box12898_7_gram35_run0Rows.map Grid.ofRows
private theorem box12898_7_gram35_run0_eq : (box12898_7_gram34_left.bind (run row12898Orientation.signs 17 0x7263726121306120321072b99786217697837263603172b993b761a7b38763877183)) = box12898_7_gram35_run0 := by decide +kernel

private theorem box12898_7_gram35_run : box12898_7_gram34_left.bind (run row12898Orientation.signs 17 0x7263726121306120321072b99786217697837263603172b993b761a7b38763877183) = box12898_7_gram35_run0 :=
  box12898_7_gram35_run0_eq

def box12898_7_gram35 : Tree 12 := .close 17 0x7263726121306120321072b99786217697837263603172b993b761a7b38763877183
private theorem box12898_7_gram35_checked : box12898_7_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram35_run (by decide +kernel)

private def box12898_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram34_right.bind (run row12898Orientation.signs 16 0x726372612130321072b92176978361737263326072b963b893b7b687b3879786))).map Grid.toRows)
private def box12898_7_gram36_run0 : Option (Grid 12) := box12898_7_gram36_run0Rows.map Grid.ofRows
private theorem box12898_7_gram36_run0_eq : (box12898_7_gram34_right.bind (run row12898Orientation.signs 16 0x726372612130321072b92176978361737263326072b963b893b7b687b3879786)) = box12898_7_gram36_run0 := by decide +kernel

private theorem box12898_7_gram36_run : box12898_7_gram34_right.bind (run row12898Orientation.signs 16 0x726372612130321072b92176978361737263326072b963b893b7b687b3879786) = box12898_7_gram36_run0 :=
  box12898_7_gram36_run0_eq

def box12898_7_gram36 : Tree 12 := .close 16 0x726372612130321072b92176978361737263326072b963b893b7b687b3879786
private theorem box12898_7_gram36_checked : box12898_7_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram36_run (by decide +kernel)

def box12898_7_gram34 : Tree 12 := .split 8 0x3260603161a7619881a39786a3766173 7 8 (132083366864123) box12898_7_gram35 box12898_7_gram36
private theorem box12898_7_gram34_checked : box12898_7_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram34_run box12898_7_gram34_left_eq box12898_7_gram34_right_eq box12898_7_gram35_checked box12898_7_gram36_checked

def box12898_7_gram30 : Tree 12 := .split 6 0x91b29783b18393b8b3878173 6 7 (55945995645504) box12898_7_gram31 box12898_7_gram34
private theorem box12898_7_gram30_checked : box12898_7_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram30_run box12898_7_gram30_left_eq box12898_7_gram30_right_eq box12898_7_gram31_checked box12898_7_gram34_checked

private def box12898_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram29_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_7_gram37_run0 : Option (Grid 12) := box12898_7_gram37_run0Rows.map Grid.ofRows
private theorem box12898_7_gram37_run0_eq : (box12898_7_gram29_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_7_gram37_run0 := by decide +kernel

private theorem box12898_7_gram37_run : box12898_7_gram29_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_7_gram37_run0 :=
  box12898_7_gram37_run0_eq

private def box12898_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram37_run0 0 0 6 7 (55945995645504) false).map Grid.toRows)
private def box12898_7_gram37_left : Option (Grid 12) := box12898_7_gram37_leftRows.map Grid.ofRows
private theorem box12898_7_gram37_left_eq : splitChild? row12898Orientation.signs box12898_7_gram37_run0 0 0 6 7 (55945995645504) false = box12898_7_gram37_left := by decide +kernel

private def box12898_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram37_run0 0 0 6 7 (55945995645504) true).map Grid.toRows)
private def box12898_7_gram37_right : Option (Grid 12) := box12898_7_gram37_rightRows.map Grid.ofRows
private theorem box12898_7_gram37_right_eq : splitChild? row12898Orientation.signs box12898_7_gram37_run0 0 0 6 7 (55945995645504) true = box12898_7_gram37_right := by decide +kernel

private def box12898_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram37_left.bind (run row12898Orientation.signs 28 0x321021979276327672632130321021977263213032102197978372632130321072b921979376978372b99376978393767295978393b79786))).map Grid.toRows)
private def box12898_7_gram38_run0 : Option (Grid 12) := box12898_7_gram38_run0Rows.map Grid.ofRows
private theorem box12898_7_gram38_run0_eq : (box12898_7_gram37_left.bind (run row12898Orientation.signs 28 0x321021979276327672632130321021977263213032102197978372632130321072b921979376978372b99376978393767295978393b79786)) = box12898_7_gram38_run0 := by decide +kernel

private theorem box12898_7_gram38_run : box12898_7_gram37_left.bind (run row12898Orientation.signs 28 0x321021979276327672632130321021977263213032102197978372632130321072b921979376978372b99376978393767295978393b79786) = box12898_7_gram38_run0 :=
  box12898_7_gram38_run0_eq

def box12898_7_gram38 : Tree 12 := .close 28 0x321021979276327672632130321021977263213032102197978372632130321072b921979376978372b99376978393767295978393b79786
private theorem box12898_7_gram38_checked : box12898_7_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram38_run (by decide +kernel)

private def box12898_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram37_right.bind (run row12898Orientation.signs 11 0x3120219792767263321021977295978375b993b79786))).map Grid.toRows)
private def box12898_7_gram39_run0 : Option (Grid 12) := box12898_7_gram39_run0Rows.map Grid.ofRows
private theorem box12898_7_gram39_run0_eq : (box12898_7_gram37_right.bind (run row12898Orientation.signs 11 0x3120219792767263321021977295978375b993b79786)) = box12898_7_gram39_run0 := by decide +kernel

private theorem box12898_7_gram39_run : box12898_7_gram37_right.bind (run row12898Orientation.signs 11 0x3120219792767263321021977295978375b993b79786) = box12898_7_gram39_run0 :=
  box12898_7_gram39_run0_eq

def box12898_7_gram39 : Tree 12 := .close 11 0x3120219792767263321021977295978375b993b79786
private theorem box12898_7_gram39_checked : box12898_7_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram39_run (by decide +kernel)

def box12898_7_gram37 : Tree 12 := .split 3 0x978393b8b387 6 7 (55945995645504) box12898_7_gram38 box12898_7_gram39
private theorem box12898_7_gram37_checked : box12898_7_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram37_run box12898_7_gram37_left_eq box12898_7_gram37_right_eq box12898_7_gram38_checked box12898_7_gram39_checked

def box12898_7_gram29 : Tree 12 := .split 1 0x7263 7 8 (142749081654102) box12898_7_gram30 box12898_7_gram37
private theorem box12898_7_gram29_checked : box12898_7_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram29_run box12898_7_gram29_left_eq box12898_7_gram29_right_eq box12898_7_gram30_checked box12898_7_gram37_checked

def box12898_7_gram21 : Tree 12 := .split 0 0x0 6 7 (44346197587929) box12898_7_gram22 box12898_7_gram29
private theorem box12898_7_gram21_checked : box12898_7_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram21_run box12898_7_gram21_left_eq box12898_7_gram21_right_eq box12898_7_gram22_checked box12898_7_gram29_checked

private theorem box12898_7_gram40_run : box12898_7_gram20_right.bind (run row12898Orientation.signs 0 0x0) = box12898_7_gram20_right :=
  run_from_zero row12898Orientation.signs 0 box12898_7_gram20_right

private def box12898_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram20_right 0 0 6 7 (44346197587929) false).map Grid.toRows)
private def box12898_7_gram40_left : Option (Grid 12) := box12898_7_gram40_leftRows.map Grid.ofRows
private theorem box12898_7_gram40_left_eq : splitChild? row12898Orientation.signs box12898_7_gram20_right 0 0 6 7 (44346197587929) false = box12898_7_gram40_left := by decide +kernel

private def box12898_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram20_right 0 0 6 7 (44346197587929) true).map Grid.toRows)
private def box12898_7_gram40_right : Option (Grid 12) := box12898_7_gram40_rightRows.map Grid.ofRows
private theorem box12898_7_gram40_right_eq : splitChild? row12898Orientation.signs box12898_7_gram20_right 0 0 6 7 (44346197587929) true = box12898_7_gram40_right := by decide +kernel

private def box12898_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram40_left.bind (run row12898Orientation.signs 3 0x61a79786a876))).map Grid.toRows)
private def box12898_7_gram41_run0 : Option (Grid 12) := box12898_7_gram41_run0Rows.map Grid.ofRows
private theorem box12898_7_gram41_run0_eq : (box12898_7_gram40_left.bind (run row12898Orientation.signs 3 0x61a79786a876)) = box12898_7_gram41_run0 := by decide +kernel

private theorem box12898_7_gram41_run : box12898_7_gram40_left.bind (run row12898Orientation.signs 3 0x61a79786a876) = box12898_7_gram41_run0 :=
  box12898_7_gram41_run0_eq

private def box12898_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram41_run0 0 0 7 8 (185411940814018) false).map Grid.toRows)
private def box12898_7_gram41_left : Option (Grid 12) := box12898_7_gram41_leftRows.map Grid.ofRows
private theorem box12898_7_gram41_left_eq : splitChild? row12898Orientation.signs box12898_7_gram41_run0 0 0 7 8 (185411940814018) false = box12898_7_gram41_left := by decide +kernel

private def box12898_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram41_run0 0 0 7 8 (185411940814018) true).map Grid.toRows)
private def box12898_7_gram41_right : Option (Grid 12) := box12898_7_gram41_rightRows.map Grid.ofRows
private theorem box12898_7_gram41_right_eq : splitChild? row12898Orientation.signs box12898_7_gram41_run0 0 0 7 8 (185411940814018) true = box12898_7_gram41_right := by decide +kernel

private def box12898_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram41_left.bind (run row12898Orientation.signs 19 0x72b9619791757263619464a8649851978496917575b964a8978384969376978393b864a8b387))).map Grid.toRows)
private def box12898_7_gram42_run0 : Option (Grid 12) := box12898_7_gram42_run0Rows.map Grid.ofRows
private theorem box12898_7_gram42_run0_eq : (box12898_7_gram41_left.bind (run row12898Orientation.signs 19 0x72b9619791757263619464a8649851978496917575b964a8978384969376978393b864a8b387)) = box12898_7_gram42_run0 := by decide +kernel

private theorem box12898_7_gram42_run : box12898_7_gram41_left.bind (run row12898Orientation.signs 19 0x72b9619791757263619464a8649851978496917575b964a8978384969376978393b864a8b387) = box12898_7_gram42_run0 :=
  box12898_7_gram42_run0_eq

private def box12898_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram42_run0 0 0 6 7 (32746399530354) false).map Grid.toRows)
private def box12898_7_gram42_left : Option (Grid 12) := box12898_7_gram42_leftRows.map Grid.ofRows
private theorem box12898_7_gram42_left_eq : splitChild? row12898Orientation.signs box12898_7_gram42_run0 0 0 6 7 (32746399530354) false = box12898_7_gram42_left := by decide +kernel

private def box12898_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram42_run0 0 0 6 7 (32746399530354) true).map Grid.toRows)
private def box12898_7_gram42_right : Option (Grid 12) := box12898_7_gram42_rightRows.map Grid.ofRows
private theorem box12898_7_gram42_right_eq : splitChild? row12898Orientation.signs box12898_7_gram42_run0 0 0 6 7 (32746399530354) true = box12898_7_gram42_right := by decide +kernel

private def box12898_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram42_left.bind (run row12898Orientation.signs 7 0x32103276217672633210219772a6))).map Grid.toRows)
private def box12898_7_gram43_run0 : Option (Grid 12) := box12898_7_gram43_run0Rows.map Grid.ofRows
private theorem box12898_7_gram43_run0_eq : (box12898_7_gram42_left.bind (run row12898Orientation.signs 7 0x32103276217672633210219772a6)) = box12898_7_gram43_run0 := by decide +kernel

private theorem box12898_7_gram43_run : box12898_7_gram42_left.bind (run row12898Orientation.signs 7 0x32103276217672633210219772a6) = box12898_7_gram43_run0 :=
  box12898_7_gram43_run0_eq

def box12898_7_gram43 : Tree 12 := .close 7 0x32103276217672633210219772a6
private theorem box12898_7_gram43_checked : box12898_7_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram43_run (by decide +kernel)

private def box12898_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram42_right.bind (run row12898Orientation.signs 9 0x32103276217672632130321072b997862176))).map Grid.toRows)
private def box12898_7_gram44_run0 : Option (Grid 12) := box12898_7_gram44_run0Rows.map Grid.ofRows
private theorem box12898_7_gram44_run0_eq : (box12898_7_gram42_right.bind (run row12898Orientation.signs 9 0x32103276217672632130321072b997862176)) = box12898_7_gram44_run0 := by decide +kernel

private theorem box12898_7_gram44_run : box12898_7_gram42_right.bind (run row12898Orientation.signs 9 0x32103276217672632130321072b997862176) = box12898_7_gram44_run0 :=
  box12898_7_gram44_run0_eq

def box12898_7_gram44 : Tree 12 := .close 9 0x32103276217672632130321072b997862176
private theorem box12898_7_gram44_checked : box12898_7_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram44_run (by decide +kernel)

def box12898_7_gram42 : Tree 12 := .split 19 0x72b9619791757263619464a8649851978496917575b964a8978384969376978393b864a8b387 6 7 (32746399530354) box12898_7_gram43 box12898_7_gram44
private theorem box12898_7_gram42_checked : box12898_7_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram42_run box12898_7_gram42_left_eq box12898_7_gram42_right_eq box12898_7_gram43_checked box12898_7_gram44_checked

private def box12898_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram41_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_7_gram45_run0 : Option (Grid 12) := box12898_7_gram45_run0Rows.map Grid.ofRows
private theorem box12898_7_gram45_run0_eq : (box12898_7_gram41_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_7_gram45_run0 := by decide +kernel

private theorem box12898_7_gram45_run : box12898_7_gram41_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_7_gram45_run0 :=
  box12898_7_gram45_run0_eq

def box12898_7_gram45 : Tree 12 := .close 1 0x8076
private theorem box12898_7_gram45_checked : box12898_7_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram45_run (by decide +kernel)

def box12898_7_gram41 : Tree 12 := .split 3 0x61a79786a876 7 8 (185411940814018) box12898_7_gram42 box12898_7_gram45
private theorem box12898_7_gram41_checked : box12898_7_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram41_run box12898_7_gram41_left_eq box12898_7_gram41_right_eq box12898_7_gram42_checked box12898_7_gram45_checked

private def box12898_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram40_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_7_gram46_run0 : Option (Grid 12) := box12898_7_gram46_run0Rows.map Grid.ofRows
private theorem box12898_7_gram46_run0_eq : (box12898_7_gram40_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_7_gram46_run0 := by decide +kernel

private theorem box12898_7_gram46_run : box12898_7_gram40_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_7_gram46_run0 :=
  box12898_7_gram46_run0_eq

def box12898_7_gram46 : Tree 12 := .close 1 0x8076
private theorem box12898_7_gram46_checked : box12898_7_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram46_run (by decide +kernel)

def box12898_7_gram40 : Tree 12 := .split 0 0x0 6 7 (44346197587929) box12898_7_gram41 box12898_7_gram46
private theorem box12898_7_gram40_checked : box12898_7_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram40_run box12898_7_gram40_left_eq box12898_7_gram40_right_eq box12898_7_gram41_checked box12898_7_gram46_checked

def box12898_7_gram20 : Tree 12 := .split 0 0x0 7 8 (164080511234060) box12898_7_gram21 box12898_7_gram40
private theorem box12898_7_gram20_checked : box12898_7_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram20_run box12898_7_gram20_left_eq box12898_7_gram20_right_eq box12898_7_gram21_checked box12898_7_gram40_checked

private def box12898_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram19_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_7_gram47_run0 : Option (Grid 12) := box12898_7_gram47_run0Rows.map Grid.ofRows
private theorem box12898_7_gram47_run0_eq : (box12898_7_gram19_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_7_gram47_run0 := by decide +kernel

private theorem box12898_7_gram47_run : box12898_7_gram19_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_7_gram47_run0 :=
  box12898_7_gram47_run0_eq

private def box12898_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram47_run0 0 0 7 8 (147925819126337) false).map Grid.toRows)
private def box12898_7_gram47_left : Option (Grid 12) := box12898_7_gram47_leftRows.map Grid.ofRows
private theorem box12898_7_gram47_left_eq : splitChild? row12898Orientation.signs box12898_7_gram47_run0 0 0 7 8 (147925819126337) false = box12898_7_gram47_left := by decide +kernel

private def box12898_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram47_run0 0 0 7 8 (147925819126337) true).map Grid.toRows)
private def box12898_7_gram47_right : Option (Grid 12) := box12898_7_gram47_rightRows.map Grid.ofRows
private theorem box12898_7_gram47_right_eq : splitChild? row12898Orientation.signs box12898_7_gram47_run0 0 0 7 8 (147925819126337) true = box12898_7_gram47_right := by decide +kernel

private def box12898_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram47_left.bind (run row12898Orientation.signs 3 0xb183b3878173))).map Grid.toRows)
private def box12898_7_gram48_run0 : Option (Grid 12) := box12898_7_gram48_run0Rows.map Grid.ofRows
private theorem box12898_7_gram48_run0_eq : (box12898_7_gram47_left.bind (run row12898Orientation.signs 3 0xb183b3878173)) = box12898_7_gram48_run0 := by decide +kernel

private theorem box12898_7_gram48_run : box12898_7_gram47_left.bind (run row12898Orientation.signs 3 0xb183b3878173) = box12898_7_gram48_run0 :=
  box12898_7_gram48_run0_eq

private def box12898_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram48_run0 0 0 6 7 (90745389818228) false).map Grid.toRows)
private def box12898_7_gram48_left : Option (Grid 12) := box12898_7_gram48_leftRows.map Grid.ofRows
private theorem box12898_7_gram48_left_eq : splitChild? row12898Orientation.signs box12898_7_gram48_run0 0 0 6 7 (90745389818228) false = box12898_7_gram48_left := by decide +kernel

private def box12898_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram48_run0 0 0 6 7 (90745389818228) true).map Grid.toRows)
private def box12898_7_gram48_right : Option (Grid 12) := box12898_7_gram48_rightRows.map Grid.ofRows
private theorem box12898_7_gram48_right_eq : splitChild? row12898Orientation.signs box12898_7_gram48_run0 0 0 6 7 (90745389818228) true = box12898_7_gram48_right := by decide +kernel

private def box12898_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram48_left.bind (run row12898Orientation.signs 6 0x619891b2b18781a39786a376))).map Grid.toRows)
private def box12898_7_gram49_run0 : Option (Grid 12) := box12898_7_gram49_run0Rows.map Grid.ofRows
private theorem box12898_7_gram49_run0_eq : (box12898_7_gram48_left.bind (run row12898Orientation.signs 6 0x619891b2b18781a39786a376)) = box12898_7_gram49_run0 := by decide +kernel

private theorem box12898_7_gram49_run : box12898_7_gram48_left.bind (run row12898Orientation.signs 6 0x619891b2b18781a39786a376) = box12898_7_gram49_run0 :=
  box12898_7_gram49_run0_eq

private def box12898_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram49_run0 0 0 7 8 (134671735600240) false).map Grid.toRows)
private def box12898_7_gram49_left : Option (Grid 12) := box12898_7_gram49_leftRows.map Grid.ofRows
private theorem box12898_7_gram49_left_eq : splitChild? row12898Orientation.signs box12898_7_gram49_run0 0 0 7 8 (134671735600240) false = box12898_7_gram49_left := by decide +kernel

private def box12898_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_7_gram49_run0 0 0 7 8 (134671735600240) true).map Grid.toRows)
private def box12898_7_gram49_right : Option (Grid 12) := box12898_7_gram49_rightRows.map Grid.ofRows
private theorem box12898_7_gram49_right_eq : splitChild? row12898Orientation.signs box12898_7_gram49_run0 0 0 7 8 (134671735600240) true = box12898_7_gram49_right := by decide +kernel

private def box12898_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram49_left.bind (run row12898Orientation.signs 14 0x7263726121303210217672b961a79783619893b6617391b2b687b187))).map Grid.toRows)
private def box12898_7_gram50_run0 : Option (Grid 12) := box12898_7_gram50_run0Rows.map Grid.ofRows
private theorem box12898_7_gram50_run0_eq : (box12898_7_gram49_left.bind (run row12898Orientation.signs 14 0x7263726121303210217672b961a79783619893b6617391b2b687b187)) = box12898_7_gram50_run0 := by decide +kernel

private theorem box12898_7_gram50_run : box12898_7_gram49_left.bind (run row12898Orientation.signs 14 0x7263726121303210217672b961a79783619893b6617391b2b687b187) = box12898_7_gram50_run0 :=
  box12898_7_gram50_run0_eq

def box12898_7_gram50 : Tree 12 := .close 14 0x7263726121303210217672b961a79783619893b6617391b2b687b187
private theorem box12898_7_gram50_checked : box12898_7_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box12898_7_gram50_run (by decide +kernel)

private def box12898_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram49_right.bind (run row12898Orientation.signs 15 0x7062726160312130321061a76197219772959175978375b993b761879786))).map Grid.toRows)
private def box12898_7_gram51_run0 : Option (Grid 12) := box12898_7_gram51_run0Rows.map Grid.ofRows
private theorem box12898_7_gram51_run0_eq : (box12898_7_gram49_right.bind (run row12898Orientation.signs 15 0x7062726160312130321061a76197219772959175978375b993b761879786)) = box12898_7_gram51_run0 := by decide +kernel

private theorem box12898_7_gram51_run : box12898_7_gram49_right.bind (run row12898Orientation.signs 15 0x7062726160312130321061a76197219772959175978375b993b761879786) = box12898_7_gram51_run0 :=
  box12898_7_gram51_run0_eq

def box12898_7_gram51 : Tree 12 := .close 15 0x7062726160312130321061a76197219772959175978375b993b761879786
private theorem box12898_7_gram51_checked : box12898_7_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram51_run (by decide +kernel)

def box12898_7_gram49 : Tree 12 := .split 6 0x619891b2b18781a39786a376 7 8 (134671735600240) box12898_7_gram50 box12898_7_gram51
private theorem box12898_7_gram49_checked : box12898_7_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram49_run box12898_7_gram49_left_eq box12898_7_gram49_right_eq box12898_7_gram50_checked box12898_7_gram51_checked

private def box12898_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram48_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_7_gram52_run0 : Option (Grid 12) := box12898_7_gram52_run0Rows.map Grid.ofRows
private theorem box12898_7_gram52_run0_eq : (box12898_7_gram48_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_7_gram52_run0 := by decide +kernel

private theorem box12898_7_gram52_run : box12898_7_gram48_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_7_gram52_run0 :=
  box12898_7_gram52_run0_eq

def box12898_7_gram52 : Tree 12 := .close 1 0x8076
private theorem box12898_7_gram52_checked : box12898_7_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram52_run (by decide +kernel)

def box12898_7_gram48 : Tree 12 := .split 3 0xb183b3878173 6 7 (90745389818228) box12898_7_gram49 box12898_7_gram52
private theorem box12898_7_gram48_checked : box12898_7_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram48_run box12898_7_gram48_left_eq box12898_7_gram48_right_eq box12898_7_gram49_checked box12898_7_gram52_checked

private def box12898_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram47_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_7_gram53_run0 : Option (Grid 12) := box12898_7_gram53_run0Rows.map Grid.ofRows
private theorem box12898_7_gram53_run0_eq : (box12898_7_gram47_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_7_gram53_run0 := by decide +kernel

private theorem box12898_7_gram53_run : box12898_7_gram47_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_7_gram53_run0 :=
  box12898_7_gram53_run0_eq

def box12898_7_gram53 : Tree 12 := .close 1 0x8076
private theorem box12898_7_gram53_checked : box12898_7_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram53_run (by decide +kernel)

def box12898_7_gram47 : Tree 12 := .split 1 0x7263 7 8 (147925819126337) box12898_7_gram48 box12898_7_gram53
private theorem box12898_7_gram47_checked : box12898_7_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram47_run box12898_7_gram47_left_eq box12898_7_gram47_right_eq box12898_7_gram48_checked box12898_7_gram53_checked

def box12898_7_gram19 : Tree 12 := .split 0 0x0 6 7 (67545793703079) box12898_7_gram20 box12898_7_gram47
private theorem box12898_7_gram19_checked : box12898_7_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_7_gram19_run box12898_7_gram19_left_eq box12898_7_gram19_right_eq box12898_7_gram20_checked box12898_7_gram47_checked

def box12898_7_gram1 : Tree 12 := .split 0 0x0 7 8 (121417652074144) box12898_7_gram2 box12898_7_gram19
private theorem box12898_7_gram1_checked : box12898_7_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_7_gram1_run box12898_7_gram1_left_eq box12898_7_gram1_right_eq box12898_7_gram2_checked box12898_7_gram19_checked

private def box12898_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_7_gram0_right.bind (run row12898Orientation.signs 11 0x8196918661949183816364a163a761a793b6b6736173))).map Grid.toRows)
private def box12898_7_gram54_run0 : Option (Grid 12) := box12898_7_gram54_run0Rows.map Grid.ofRows
private theorem box12898_7_gram54_run0_eq : (box12898_7_gram0_right.bind (run row12898Orientation.signs 11 0x8196918661949183816364a163a761a793b6b6736173)) = box12898_7_gram54_run0 := by decide +kernel

private theorem box12898_7_gram54_run : box12898_7_gram0_right.bind (run row12898Orientation.signs 11 0x8196918661949183816364a163a761a793b6b6736173) = box12898_7_gram54_run0 :=
  box12898_7_gram54_run0_eq

def box12898_7_gram54 : Tree 12 := .close 11 0x8196918661949183816364a163a761a793b6b6736173
private theorem box12898_7_gram54_checked : box12898_7_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_7_gram54_run (by decide +kernel)

def box12898_7_gram0 : Tree 12 := .split 7 0x213032609062603232606032b295 6 7 (113944985933378) box12898_7_gram1 box12898_7_gram54
private theorem box12898_7_gram0_checked : box12898_7_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_7_start = true :=
  Tree.checkToFrom_split_eq box12898_7_gram0_run box12898_7_gram0_left_eq box12898_7_gram0_right_eq box12898_7_gram1_checked box12898_7_gram54_checked

def box12898_7 : CoherenceTree 12 := .box box12898_7_gram0

theorem box12898_7_checked : box12898_7.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12898_7_gram0)
    box12898_7_start_eq box12898_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
