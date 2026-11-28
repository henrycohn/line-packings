module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27033_7_start : Option (Grid 12) := box27033_7_startRows.map Grid.ofRows
private theorem box27033_7_start_eq : (some (angleStart row27033Pattern row27033Cuts (206373934487043, 206743370393976))) = box27033_7_start := by decide +kernel

private def box27033_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_start.bind (run row27033Orientation.signs 12 0x934190412130321091545491213092b774957195915476b2))).map Grid.toRows)
private def box27033_7_gram0_run0 : Option (Grid 12) := box27033_7_gram0_run0Rows.map Grid.ofRows
private theorem box27033_7_gram0_run0_eq : (box27033_7_start.bind (run row27033Orientation.signs 12 0x934190412130321091545491213092b774957195915476b2)) = box27033_7_gram0_run0 := by decide +kernel

private theorem box27033_7_gram0_run : box27033_7_start.bind (run row27033Orientation.signs 12 0x934190412130321091545491213092b774957195915476b2) = box27033_7_gram0_run0 :=
  box27033_7_gram0_run0_eq

private def box27033_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram0_run0 0 0 0 7 (113944985933378) false).map Grid.toRows)
private def box27033_7_gram0_left : Option (Grid 12) := box27033_7_gram0_leftRows.map Grid.ofRows
private theorem box27033_7_gram0_left_eq : splitChild? row27033Orientation.signs box27033_7_gram0_run0 0 0 0 7 (113944985933378) false = box27033_7_gram0_left := by decide +kernel

private def box27033_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram0_run0 0 0 0 7 (113944985933378) true).map Grid.toRows)
private def box27033_7_gram0_right : Option (Grid 12) := box27033_7_gram0_rightRows.map Grid.ofRows
private theorem box27033_7_gram0_right_eq : splitChild? row27033Orientation.signs box27033_7_gram0_run0 0 0 0 7 (113944985933378) true = box27033_7_gram0_right := by decide +kernel

private theorem box27033_7_gram1_run : box27033_7_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_7_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_7_gram0_left

private def box27033_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram0_left 0 0 4 7 (-119337200496868) false).map Grid.toRows)
private def box27033_7_gram1_left : Option (Grid 12) := box27033_7_gram1_leftRows.map Grid.ofRows
private theorem box27033_7_gram1_left_eq : splitChild? row27033Orientation.signs box27033_7_gram0_left 0 0 4 7 (-119337200496868) false = box27033_7_gram1_left := by decide +kernel

private def box27033_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram0_left 0 0 4 7 (-119337200496868) true).map Grid.toRows)
private def box27033_7_gram1_right : Option (Grid 12) := box27033_7_gram1_rightRows.map Grid.ofRows
private theorem box27033_7_gram1_right_eq : splitChild? row27033Orientation.signs box27033_7_gram0_left 0 0 4 7 (-119337200496868) true = box27033_7_gram1_right := by decide +kernel

private theorem box27033_7_gram2_run : box27033_7_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_7_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_7_gram1_left

private def box27033_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram1_left 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27033_7_gram2_left : Option (Grid 12) := box27033_7_gram2_leftRows.map Grid.ofRows
private theorem box27033_7_gram2_left_eq : splitChild? row27033Orientation.signs box27033_7_gram1_left 0 0 0 7 (67545793703079) false = box27033_7_gram2_left := by decide +kernel

private def box27033_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram1_left 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27033_7_gram2_right : Option (Grid 12) := box27033_7_gram2_rightRows.map Grid.ofRows
private theorem box27033_7_gram2_right_eq : splitChild? row27033Orientation.signs box27033_7_gram1_left 0 0 0 7 (67545793703079) true = box27033_7_gram2_right := by decide +kernel

private theorem box27033_7_gram3_run : box27033_7_gram2_left.bind (run row27033Orientation.signs 0 0x0) = box27033_7_gram2_left :=
  run_from_zero row27033Orientation.signs 0 box27033_7_gram2_left

private def box27033_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram2_left 0 0 4 7 (-163040285445422) false).map Grid.toRows)
private def box27033_7_gram3_left : Option (Grid 12) := box27033_7_gram3_leftRows.map Grid.ofRows
private theorem box27033_7_gram3_left_eq : splitChild? row27033Orientation.signs box27033_7_gram2_left 0 0 4 7 (-163040285445422) false = box27033_7_gram3_left := by decide +kernel

private def box27033_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram2_left 0 0 4 7 (-163040285445422) true).map Grid.toRows)
private def box27033_7_gram3_right : Option (Grid 12) := box27033_7_gram3_rightRows.map Grid.ofRows
private theorem box27033_7_gram3_right_eq : splitChild? row27033Orientation.signs box27033_7_gram2_left 0 0 4 7 (-163040285445422) true = box27033_7_gram3_right := by decide +kernel

private def box27033_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram3_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_7_gram4_run0 : Option (Grid 12) := box27033_7_gram4_run0Rows.map Grid.ofRows
private theorem box27033_7_gram4_run0_eq : (box27033_7_gram3_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_7_gram4_run0 := by decide +kernel

private theorem box27033_7_gram4_run : box27033_7_gram3_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_7_gram4_run0 :=
  box27033_7_gram4_run0_eq

private def box27033_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram4_run0 0 0 0 7 (44346197587929) false).map Grid.toRows)
private def box27033_7_gram4_left : Option (Grid 12) := box27033_7_gram4_leftRows.map Grid.ofRows
private theorem box27033_7_gram4_left_eq : splitChild? row27033Orientation.signs box27033_7_gram4_run0 0 0 0 7 (44346197587929) false = box27033_7_gram4_left := by decide +kernel

private def box27033_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram4_run0 0 0 0 7 (44346197587929) true).map Grid.toRows)
private def box27033_7_gram4_right : Option (Grid 12) := box27033_7_gram4_rightRows.map Grid.ofRows
private theorem box27033_7_gram4_right_eq : splitChild? row27033Orientation.signs box27033_7_gram4_run0 0 0 0 7 (44346197587929) true = box27033_7_gram4_right := by decide +kernel

private def box27033_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram4_left.bind (run row27033Orientation.signs 10 0x6072764060727640607276406072764090724270))).map Grid.toRows)
private def box27033_7_gram5_run0 : Option (Grid 12) := box27033_7_gram5_run0Rows.map Grid.ofRows
private theorem box27033_7_gram5_run0_eq : (box27033_7_gram4_left.bind (run row27033Orientation.signs 10 0x6072764060727640607276406072764090724270)) = box27033_7_gram5_run0 := by decide +kernel

private theorem box27033_7_gram5_run : box27033_7_gram4_left.bind (run row27033Orientation.signs 10 0x6072764060727640607276406072764090724270) = box27033_7_gram5_run0 :=
  box27033_7_gram5_run0_eq

private def box27033_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram5_run0 0 0 4 7 (-184891827919699) false).map Grid.toRows)
private def box27033_7_gram5_left : Option (Grid 12) := box27033_7_gram5_leftRows.map Grid.ofRows
private theorem box27033_7_gram5_left_eq : splitChild? row27033Orientation.signs box27033_7_gram5_run0 0 0 4 7 (-184891827919699) false = box27033_7_gram5_left := by decide +kernel

private def box27033_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram5_run0 0 0 4 7 (-184891827919699) true).map Grid.toRows)
private def box27033_7_gram5_right : Option (Grid 12) := box27033_7_gram5_rightRows.map Grid.ofRows
private theorem box27033_7_gram5_right_eq : splitChild? row27033Orientation.signs box27033_7_gram5_run0 0 0 4 7 (-184891827919699) true = box27033_7_gram5_right := by decide +kernel

private def box27033_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram5_left.bind (run row27033Orientation.signs 5 0x70949074904191747194))).map Grid.toRows)
private def box27033_7_gram6_run0 : Option (Grid 12) := box27033_7_gram6_run0Rows.map Grid.ofRows
private theorem box27033_7_gram6_run0_eq : (box27033_7_gram5_left.bind (run row27033Orientation.signs 5 0x70949074904191747194)) = box27033_7_gram6_run0 := by decide +kernel

private theorem box27033_7_gram6_run : box27033_7_gram5_left.bind (run row27033Orientation.signs 5 0x70949074904191747194) = box27033_7_gram6_run0 :=
  box27033_7_gram6_run0_eq

def box27033_7_gram6 : Tree 12 := .close 5 0x70949074904191747194
private theorem box27033_7_gram6_checked : box27033_7_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_7_gram6_run (by decide +kernel)

private def box27033_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640))).map Grid.toRows)
private def box27033_7_gram7_run0 : Option (Grid 12) := box27033_7_gram7_run0Rows.map Grid.ofRows
private theorem box27033_7_gram7_run0_eq : (box27033_7_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640)) = box27033_7_gram7_run0 := by decide +kernel

private theorem box27033_7_gram7_run : box27033_7_gram5_right.bind (run row27033Orientation.signs 5 0x64204297927660747640) = box27033_7_gram7_run0 :=
  box27033_7_gram7_run0_eq

def box27033_7_gram7 : Tree 12 := .close 5 0x64204297927660747640
private theorem box27033_7_gram7_checked : box27033_7_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram7_run (by decide +kernel)

def box27033_7_gram5 : Tree 12 := .split 10 0x6072764060727640607276406072764090724270 4 7 (-184891827919699) box27033_7_gram6 box27033_7_gram7
private theorem box27033_7_gram5_checked : box27033_7_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram5_run box27033_7_gram5_left_eq box27033_7_gram5_right_eq box27033_7_gram6_checked box27033_7_gram7_checked

private def box27033_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram4_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_7_gram8_run0 : Option (Grid 12) := box27033_7_gram8_run0Rows.map Grid.ofRows
private theorem box27033_7_gram8_run0_eq : (box27033_7_gram4_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_7_gram8_run0 := by decide +kernel

private theorem box27033_7_gram8_run : box27033_7_gram4_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_7_gram8_run0 :=
  box27033_7_gram8_run0_eq

private def box27033_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram8_run0 0 0 4 7 (-184891827919699) false).map Grid.toRows)
private def box27033_7_gram8_left : Option (Grid 12) := box27033_7_gram8_leftRows.map Grid.ofRows
private theorem box27033_7_gram8_left_eq : splitChild? row27033Orientation.signs box27033_7_gram8_run0 0 0 4 7 (-184891827919699) false = box27033_7_gram8_left := by decide +kernel

private def box27033_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram8_run0 0 0 4 7 (-184891827919699) true).map Grid.toRows)
private def box27033_7_gram8_right : Option (Grid 12) := box27033_7_gram8_rightRows.map Grid.ofRows
private theorem box27033_7_gram8_right_eq : splitChild? row27033Orientation.signs box27033_7_gram8_run0 0 0 4 7 (-184891827919699) true = box27033_7_gram8_right := by decide +kernel

private def box27033_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram8_left.bind (run row27033Orientation.signs 3 0x913093109074))).map Grid.toRows)
private def box27033_7_gram9_run0 : Option (Grid 12) := box27033_7_gram9_run0Rows.map Grid.ofRows
private theorem box27033_7_gram9_run0_eq : (box27033_7_gram8_left.bind (run row27033Orientation.signs 3 0x913093109074)) = box27033_7_gram9_run0 := by decide +kernel

private theorem box27033_7_gram9_run : box27033_7_gram8_left.bind (run row27033Orientation.signs 3 0x913093109074) = box27033_7_gram9_run0 :=
  box27033_7_gram9_run0_eq

def box27033_7_gram9 : Tree 12 := .close 3 0x913093109074
private theorem box27033_7_gram9_checked : box27033_7_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27033_7_gram9_run (by decide +kernel)

private def box27033_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_7_gram10_run0 : Option (Grid 12) := box27033_7_gram10_run0Rows.map Grid.ofRows
private theorem box27033_7_gram10_run0_eq : (box27033_7_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_7_gram10_run0 := by decide +kernel

private theorem box27033_7_gram10_run : box27033_7_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_7_gram10_run0 :=
  box27033_7_gram10_run0_eq

def box27033_7_gram10 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_7_gram10_checked : box27033_7_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram10_run (by decide +kernel)

def box27033_7_gram8 : Tree 12 := .split 1 0x9072 4 7 (-184891827919699) box27033_7_gram9 box27033_7_gram10
private theorem box27033_7_gram8_checked : box27033_7_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27033_7_gram8_run box27033_7_gram8_left_eq box27033_7_gram8_right_eq box27033_7_gram9_checked box27033_7_gram10_checked

def box27033_7_gram4 : Tree 12 := .split 1 0x7194 0 7 (44346197587929) box27033_7_gram5 box27033_7_gram8
private theorem box27033_7_gram4_checked : box27033_7_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram4_run box27033_7_gram4_left_eq box27033_7_gram4_right_eq box27033_7_gram5_checked box27033_7_gram8_checked

private def box27033_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_7_gram11_run0 : Option (Grid 12) := box27033_7_gram11_run0Rows.map Grid.ofRows
private theorem box27033_7_gram11_run0_eq : (box27033_7_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_7_gram11_run0 := by decide +kernel

private theorem box27033_7_gram11_run : box27033_7_gram3_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_7_gram11_run0 :=
  box27033_7_gram11_run0_eq

def box27033_7_gram11 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_7_gram11_checked : box27033_7_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram11_run (by decide +kernel)

def box27033_7_gram3 : Tree 12 := .split 0 0x0 4 7 (-163040285445422) box27033_7_gram4 box27033_7_gram11
private theorem box27033_7_gram3_checked : box27033_7_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram3_run box27033_7_gram3_left_eq box27033_7_gram3_right_eq box27033_7_gram4_checked box27033_7_gram11_checked

private def box27033_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram2_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_7_gram12_run0 : Option (Grid 12) := box27033_7_gram12_run0Rows.map Grid.ofRows
private theorem box27033_7_gram12_run0_eq : (box27033_7_gram2_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_7_gram12_run0 := by decide +kernel

private theorem box27033_7_gram12_run : box27033_7_gram2_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_7_gram12_run0 :=
  box27033_7_gram12_run0_eq

private def box27033_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram12_run0 0 0 4 7 (-163040285445422) false).map Grid.toRows)
private def box27033_7_gram12_left : Option (Grid 12) := box27033_7_gram12_leftRows.map Grid.ofRows
private theorem box27033_7_gram12_left_eq : splitChild? row27033Orientation.signs box27033_7_gram12_run0 0 0 4 7 (-163040285445422) false = box27033_7_gram12_left := by decide +kernel

private def box27033_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram12_run0 0 0 4 7 (-163040285445422) true).map Grid.toRows)
private def box27033_7_gram12_right : Option (Grid 12) := box27033_7_gram12_rightRows.map Grid.ofRows
private theorem box27033_7_gram12_right_eq : splitChild? row27033Orientation.signs box27033_7_gram12_run0 0 0 4 7 (-163040285445422) true = box27033_7_gram12_right := by decide +kernel

private def box27033_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram12_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_7_gram13_run0 : Option (Grid 12) := box27033_7_gram13_run0Rows.map Grid.ofRows
private theorem box27033_7_gram13_run0_eq : (box27033_7_gram12_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_7_gram13_run0 := by decide +kernel

private theorem box27033_7_gram13_run : box27033_7_gram12_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_7_gram13_run0 :=
  box27033_7_gram13_run0_eq

private def box27033_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram13_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27033_7_gram13_left : Option (Grid 12) := box27033_7_gram13_leftRows.map Grid.ofRows
private theorem box27033_7_gram13_left_eq : splitChild? row27033Orientation.signs box27033_7_gram13_run0 0 0 0 7 (90745389818228) false = box27033_7_gram13_left := by decide +kernel

private def box27033_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram13_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27033_7_gram13_right : Option (Grid 12) := box27033_7_gram13_rightRows.map Grid.ofRows
private theorem box27033_7_gram13_right_eq : splitChild? row27033Orientation.signs box27033_7_gram13_run0 0 0 0 7 (90745389818228) true = box27033_7_gram13_right := by decide +kernel

private def box27033_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram13_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_7_gram14_run0 : Option (Grid 12) := box27033_7_gram14_run0Rows.map Grid.ofRows
private theorem box27033_7_gram14_run0_eq : (box27033_7_gram13_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_7_gram14_run0 := by decide +kernel

private theorem box27033_7_gram14_run : box27033_7_gram13_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_7_gram14_run0 :=
  box27033_7_gram14_run0_eq

private def box27033_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram14_run0 0 0 4 7 (-184891827919699) false).map Grid.toRows)
private def box27033_7_gram14_left : Option (Grid 12) := box27033_7_gram14_leftRows.map Grid.ofRows
private theorem box27033_7_gram14_left_eq : splitChild? row27033Orientation.signs box27033_7_gram14_run0 0 0 4 7 (-184891827919699) false = box27033_7_gram14_left := by decide +kernel

private def box27033_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram14_run0 0 0 4 7 (-184891827919699) true).map Grid.toRows)
private def box27033_7_gram14_right : Option (Grid 12) := box27033_7_gram14_rightRows.map Grid.ofRows
private theorem box27033_7_gram14_right_eq : splitChild? row27033Orientation.signs box27033_7_gram14_run0 0 0 4 7 (-184891827919699) true = box27033_7_gram14_right := by decide +kernel

private def box27033_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram14_left.bind (run row27033Orientation.signs 4 0x9140913093109074))).map Grid.toRows)
private def box27033_7_gram15_run0 : Option (Grid 12) := box27033_7_gram15_run0Rows.map Grid.ofRows
private theorem box27033_7_gram15_run0_eq : (box27033_7_gram14_left.bind (run row27033Orientation.signs 4 0x9140913093109074)) = box27033_7_gram15_run0 := by decide +kernel

private theorem box27033_7_gram15_run : box27033_7_gram14_left.bind (run row27033Orientation.signs 4 0x9140913093109074) = box27033_7_gram15_run0 :=
  box27033_7_gram15_run0_eq

def box27033_7_gram15 : Tree 12 := .close 4 0x9140913093109074
private theorem box27033_7_gram15_checked : box27033_7_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27033_7_gram15_run (by decide +kernel)

private def box27033_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_7_gram16_run0 : Option (Grid 12) := box27033_7_gram16_run0Rows.map Grid.ofRows
private theorem box27033_7_gram16_run0_eq : (box27033_7_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_7_gram16_run0 := by decide +kernel

private theorem box27033_7_gram16_run : box27033_7_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_7_gram16_run0 :=
  box27033_7_gram16_run0_eq

def box27033_7_gram16 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_7_gram16_checked : box27033_7_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram16_run (by decide +kernel)

def box27033_7_gram14 : Tree 12 := .split 1 0x9072 4 7 (-184891827919699) box27033_7_gram15 box27033_7_gram16
private theorem box27033_7_gram14_checked : box27033_7_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram14_run box27033_7_gram14_left_eq box27033_7_gram14_right_eq box27033_7_gram15_checked box27033_7_gram16_checked

private def box27033_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram13_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_7_gram17_run0 : Option (Grid 12) := box27033_7_gram17_run0Rows.map Grid.ofRows
private theorem box27033_7_gram17_run0_eq : (box27033_7_gram13_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_7_gram17_run0 := by decide +kernel

private theorem box27033_7_gram17_run : box27033_7_gram13_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_7_gram17_run0 :=
  box27033_7_gram17_run0_eq

private def box27033_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram17_run0 0 0 4 7 (-184891827919699) false).map Grid.toRows)
private def box27033_7_gram17_left : Option (Grid 12) := box27033_7_gram17_leftRows.map Grid.ofRows
private theorem box27033_7_gram17_left_eq : splitChild? row27033Orientation.signs box27033_7_gram17_run0 0 0 4 7 (-184891827919699) false = box27033_7_gram17_left := by decide +kernel

private def box27033_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram17_run0 0 0 4 7 (-184891827919699) true).map Grid.toRows)
private def box27033_7_gram17_right : Option (Grid 12) := box27033_7_gram17_rightRows.map Grid.ofRows
private theorem box27033_7_gram17_right_eq : splitChild? row27033Orientation.signs box27033_7_gram17_run0 0 0 4 7 (-184891827919699) true = box27033_7_gram17_right := by decide +kernel

private def box27033_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram17_left.bind (run row27033Orientation.signs 9 0x709490749031917490719341719491747140))).map Grid.toRows)
private def box27033_7_gram18_run0 : Option (Grid 12) := box27033_7_gram18_run0Rows.map Grid.ofRows
private theorem box27033_7_gram18_run0_eq : (box27033_7_gram17_left.bind (run row27033Orientation.signs 9 0x709490749031917490719341719491747140)) = box27033_7_gram18_run0 := by decide +kernel

private theorem box27033_7_gram18_run : box27033_7_gram17_left.bind (run row27033Orientation.signs 9 0x709490749031917490719341719491747140) = box27033_7_gram18_run0 :=
  box27033_7_gram18_run0_eq

def box27033_7_gram18 : Tree 12 := .close 9 0x709490749031917490719341719491747140
private theorem box27033_7_gram18_checked : box27033_7_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27033_7_gram18_run (by decide +kernel)

private def box27033_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram17_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_7_gram19_run0 : Option (Grid 12) := box27033_7_gram19_run0Rows.map Grid.ofRows
private theorem box27033_7_gram19_run0_eq : (box27033_7_gram17_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_7_gram19_run0 := by decide +kernel

private theorem box27033_7_gram19_run : box27033_7_gram17_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_7_gram19_run0 :=
  box27033_7_gram19_run0_eq

def box27033_7_gram19 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_7_gram19_checked : box27033_7_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram19_run (by decide +kernel)

def box27033_7_gram17 : Tree 12 := .split 1 0x9072 4 7 (-184891827919699) box27033_7_gram18 box27033_7_gram19
private theorem box27033_7_gram17_checked : box27033_7_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27033_7_gram17_run box27033_7_gram17_left_eq box27033_7_gram17_right_eq box27033_7_gram18_checked box27033_7_gram19_checked

def box27033_7_gram13 : Tree 12 := .split 1 0x7194 0 7 (90745389818228) box27033_7_gram14 box27033_7_gram17
private theorem box27033_7_gram13_checked : box27033_7_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram13_run box27033_7_gram13_left_eq box27033_7_gram13_right_eq box27033_7_gram14_checked box27033_7_gram17_checked

private def box27033_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram12_right.bind (run row27033Orientation.signs 8 0x31949364647063406320607460727640))).map Grid.toRows)
private def box27033_7_gram20_run0 : Option (Grid 12) := box27033_7_gram20_run0Rows.map Grid.ofRows
private theorem box27033_7_gram20_run0_eq : (box27033_7_gram12_right.bind (run row27033Orientation.signs 8 0x31949364647063406320607460727640)) = box27033_7_gram20_run0 := by decide +kernel

private theorem box27033_7_gram20_run : box27033_7_gram12_right.bind (run row27033Orientation.signs 8 0x31949364647063406320607460727640) = box27033_7_gram20_run0 :=
  box27033_7_gram20_run0_eq

def box27033_7_gram20 : Tree 12 := .close 8 0x31949364647063406320607460727640
private theorem box27033_7_gram20_checked : box27033_7_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram20_run (by decide +kernel)

def box27033_7_gram12 : Tree 12 := .split 1 0x6072 4 7 (-163040285445422) box27033_7_gram13 box27033_7_gram20
private theorem box27033_7_gram12_checked : box27033_7_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_7_gram12_run box27033_7_gram12_left_eq box27033_7_gram12_right_eq box27033_7_gram13_checked box27033_7_gram20_checked

def box27033_7_gram2 : Tree 12 := .split 0 0x0 0 7 (67545793703079) box27033_7_gram3 box27033_7_gram12
private theorem box27033_7_gram2_checked : box27033_7_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram2_run box27033_7_gram2_left_eq box27033_7_gram2_right_eq box27033_7_gram3_checked box27033_7_gram12_checked

private def box27033_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram1_right.bind (run row27033Orientation.signs 10 0x7540541050747064607275627640607460727640))).map Grid.toRows)
private def box27033_7_gram21_run0 : Option (Grid 12) := box27033_7_gram21_run0Rows.map Grid.ofRows
private theorem box27033_7_gram21_run0_eq : (box27033_7_gram1_right.bind (run row27033Orientation.signs 10 0x7540541050747064607275627640607460727640)) = box27033_7_gram21_run0 := by decide +kernel

private theorem box27033_7_gram21_run : box27033_7_gram1_right.bind (run row27033Orientation.signs 10 0x7540541050747064607275627640607460727640) = box27033_7_gram21_run0 :=
  box27033_7_gram21_run0_eq

def box27033_7_gram21 : Tree 12 := .close 10 0x7540541050747064607275627640607460727640
private theorem box27033_7_gram21_checked : box27033_7_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram21_run (by decide +kernel)

def box27033_7_gram1 : Tree 12 := .split 0 0x0 4 7 (-119337200496868) box27033_7_gram2 box27033_7_gram21
private theorem box27033_7_gram1_checked : box27033_7_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram1_run box27033_7_gram1_left_eq box27033_7_gram1_right_eq box27033_7_gram2_checked box27033_7_gram21_checked

private def box27033_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_7_gram22_run0 : Option (Grid 12) := box27033_7_gram22_run0Rows.map Grid.ofRows
private theorem box27033_7_gram22_run0_eq : (box27033_7_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320)) = box27033_7_gram22_run0 := by decide +kernel

private theorem box27033_7_gram22_run : box27033_7_gram0_right.bind (run row27033Orientation.signs 9 0x93646340b1406310b072b062614060727320) = box27033_7_gram22_run0 :=
  box27033_7_gram22_run0_eq

private def box27033_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram22_run0 0 0 4 7 (-119337200496868) false).map Grid.toRows)
private def box27033_7_gram22_left : Option (Grid 12) := box27033_7_gram22_leftRows.map Grid.ofRows
private theorem box27033_7_gram22_left_eq : splitChild? row27033Orientation.signs box27033_7_gram22_run0 0 0 4 7 (-119337200496868) false = box27033_7_gram22_left := by decide +kernel

private def box27033_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram22_run0 0 0 4 7 (-119337200496868) true).map Grid.toRows)
private def box27033_7_gram22_right : Option (Grid 12) := box27033_7_gram22_rightRows.map Grid.ofRows
private theorem box27033_7_gram22_right_eq : splitChild? row27033Orientation.signs box27033_7_gram22_run0 0 0 4 7 (-119337200496868) true = box27033_7_gram22_right := by decide +kernel

private def box27033_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram22_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_7_gram23_run0 : Option (Grid 12) := box27033_7_gram23_run0Rows.map Grid.ofRows
private theorem box27033_7_gram23_run0_eq : (box27033_7_gram22_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_7_gram23_run0 := by decide +kernel

private theorem box27033_7_gram23_run : box27033_7_gram22_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_7_gram23_run0 :=
  box27033_7_gram23_run0_eq

private def box27033_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram23_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27033_7_gram23_left : Option (Grid 12) := box27033_7_gram23_leftRows.map Grid.ofRows
private theorem box27033_7_gram23_left_eq : splitChild? row27033Orientation.signs box27033_7_gram23_run0 0 0 0 7 (160344178163677) false = box27033_7_gram23_left := by decide +kernel

private def box27033_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram23_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27033_7_gram23_right : Option (Grid 12) := box27033_7_gram23_rightRows.map Grid.ofRows
private theorem box27033_7_gram23_right_eq : splitChild? row27033Orientation.signs box27033_7_gram23_run0 0 0 0 7 (160344178163677) true = box27033_7_gram23_right := by decide +kernel

private def box27033_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram23_left.bind (run row27033Orientation.signs 8 0x91439341914393419143936463406072))).map Grid.toRows)
private def box27033_7_gram24_run0 : Option (Grid 12) := box27033_7_gram24_run0Rows.map Grid.ofRows
private theorem box27033_7_gram24_run0_eq : (box27033_7_gram23_left.bind (run row27033Orientation.signs 8 0x91439341914393419143936463406072)) = box27033_7_gram24_run0 := by decide +kernel

private theorem box27033_7_gram24_run : box27033_7_gram23_left.bind (run row27033Orientation.signs 8 0x91439341914393419143936463406072) = box27033_7_gram24_run0 :=
  box27033_7_gram24_run0_eq

private def box27033_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram24_run0 0 0 4 7 (-163040285445422) false).map Grid.toRows)
private def box27033_7_gram24_left : Option (Grid 12) := box27033_7_gram24_leftRows.map Grid.ofRows
private theorem box27033_7_gram24_left_eq : splitChild? row27033Orientation.signs box27033_7_gram24_run0 0 0 4 7 (-163040285445422) false = box27033_7_gram24_left := by decide +kernel

private def box27033_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram24_run0 0 0 4 7 (-163040285445422) true).map Grid.toRows)
private def box27033_7_gram24_right : Option (Grid 12) := box27033_7_gram24_rightRows.map Grid.ofRows
private theorem box27033_7_gram24_right_eq : splitChild? row27033Orientation.signs box27033_7_gram24_run0 0 0 4 7 (-163040285445422) true = box27033_7_gram24_right := by decide +kernel

private theorem box27033_7_gram25_run : box27033_7_gram24_left.bind (run row27033Orientation.signs 0 0x0) = box27033_7_gram24_left :=
  run_from_zero row27033Orientation.signs 0 box27033_7_gram24_left

private def box27033_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram24_left 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27033_7_gram25_left : Option (Grid 12) := box27033_7_gram25_leftRows.map Grid.ofRows
private theorem box27033_7_gram25_left_eq : splitChild? row27033Orientation.signs box27033_7_gram24_left 0 0 0 7 (137144582048527) false = box27033_7_gram25_left := by decide +kernel

private def box27033_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram24_left 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27033_7_gram25_right : Option (Grid 12) := box27033_7_gram25_rightRows.map Grid.ofRows
private theorem box27033_7_gram25_right_eq : splitChild? row27033Orientation.signs box27033_7_gram24_left 0 0 0 7 (137144582048527) true = box27033_7_gram25_right := by decide +kernel

private def box27033_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram25_left.bind (run row27033Orientation.signs 5 0xb7323270732032b77340))).map Grid.toRows)
private def box27033_7_gram26_run0 : Option (Grid 12) := box27033_7_gram26_run0Rows.map Grid.ofRows
private theorem box27033_7_gram26_run0_eq : (box27033_7_gram25_left.bind (run row27033Orientation.signs 5 0xb7323270732032b77340)) = box27033_7_gram26_run0 := by decide +kernel

private theorem box27033_7_gram26_run : box27033_7_gram25_left.bind (run row27033Orientation.signs 5 0xb7323270732032b77340) = box27033_7_gram26_run0 :=
  box27033_7_gram26_run0_eq

def box27033_7_gram26 : Tree 12 := .close 5 0xb7323270732032b77340
private theorem box27033_7_gram26_checked : box27033_7_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27033_7_gram26_run (by decide +kernel)

private def box27033_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram25_right.bind (run row27033Orientation.signs 7 0xb083b07373b2b372327073407320))).map Grid.toRows)
private def box27033_7_gram27_run0 : Option (Grid 12) := box27033_7_gram27_run0Rows.map Grid.ofRows
private theorem box27033_7_gram27_run0_eq : (box27033_7_gram25_right.bind (run row27033Orientation.signs 7 0xb083b07373b2b372327073407320)) = box27033_7_gram27_run0 := by decide +kernel

private theorem box27033_7_gram27_run : box27033_7_gram25_right.bind (run row27033Orientation.signs 7 0xb083b07373b2b372327073407320) = box27033_7_gram27_run0 :=
  box27033_7_gram27_run0_eq

def box27033_7_gram27 : Tree 12 := .close 7 0xb083b07373b2b372327073407320
private theorem box27033_7_gram27_checked : box27033_7_gram27.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram27_run (by decide +kernel)

def box27033_7_gram25 : Tree 12 := .split 0 0x0 0 7 (137144582048527) box27033_7_gram26 box27033_7_gram27
private theorem box27033_7_gram25_checked : box27033_7_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram25_run box27033_7_gram25_left_eq box27033_7_gram25_right_eq box27033_7_gram26_checked box27033_7_gram27_checked

private def box27033_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram24_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640))).map Grid.toRows)
private def box27033_7_gram28_run0 : Option (Grid 12) := box27033_7_gram28_run0Rows.map Grid.ofRows
private theorem box27033_7_gram28_run0_eq : (box27033_7_gram24_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640)) = box27033_7_gram28_run0 := by decide +kernel

private theorem box27033_7_gram28_run : box27033_7_gram24_right.bind (run row27033Orientation.signs 10 0x93b6b39693649341b36063409143607293417640) = box27033_7_gram28_run0 :=
  box27033_7_gram28_run0_eq

def box27033_7_gram28 : Tree 12 := .close 10 0x93b6b39693649341b36063409143607293417640
private theorem box27033_7_gram28_checked : box27033_7_gram28.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram28_run (by decide +kernel)

def box27033_7_gram24 : Tree 12 := .split 8 0x91439341914393419143936463406072 4 7 (-163040285445422) box27033_7_gram25 box27033_7_gram28
private theorem box27033_7_gram24_checked : box27033_7_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram24_run box27033_7_gram24_left_eq box27033_7_gram24_right_eq box27033_7_gram25_checked box27033_7_gram28_checked

private def box27033_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram23_right.bind (run row27033Orientation.signs 24 0xb732b271b7217160b1406140b1302130321021b7b083b47373b271b2b37260722130321021b7b1947364765371307320))).map Grid.toRows)
private def box27033_7_gram29_run0 : Option (Grid 12) := box27033_7_gram29_run0Rows.map Grid.ofRows
private theorem box27033_7_gram29_run0_eq : (box27033_7_gram23_right.bind (run row27033Orientation.signs 24 0xb732b271b7217160b1406140b1302130321021b7b083b47373b271b2b37260722130321021b7b1947364765371307320)) = box27033_7_gram29_run0 := by decide +kernel

private theorem box27033_7_gram29_run : box27033_7_gram23_right.bind (run row27033Orientation.signs 24 0xb732b271b7217160b1406140b1302130321021b7b083b47373b271b2b37260722130321021b7b1947364765371307320) = box27033_7_gram29_run0 :=
  box27033_7_gram29_run0_eq

def box27033_7_gram29 : Tree 12 := .close 24 0xb732b271b7217160b1406140b1302130321021b7b083b47373b271b2b37260722130321021b7b1947364765371307320
private theorem box27033_7_gram29_checked : box27033_7_gram29.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram29_run (by decide +kernel)

def box27033_7_gram23 : Tree 12 := .split 1 0x7194 0 7 (160344178163677) box27033_7_gram24 box27033_7_gram29
private theorem box27033_7_gram23_checked : box27033_7_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27033_7_gram23_run box27033_7_gram23_left_eq box27033_7_gram23_right_eq box27033_7_gram24_checked box27033_7_gram29_checked

private def box27033_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram22_right.bind (run row27033Orientation.signs 4 0x9143934142979143))).map Grid.toRows)
private def box27033_7_gram30_run0 : Option (Grid 12) := box27033_7_gram30_run0Rows.map Grid.ofRows
private theorem box27033_7_gram30_run0_eq : (box27033_7_gram22_right.bind (run row27033Orientation.signs 4 0x9143934142979143)) = box27033_7_gram30_run0 := by decide +kernel

private theorem box27033_7_gram30_run : box27033_7_gram22_right.bind (run row27033Orientation.signs 4 0x9143934142979143) = box27033_7_gram30_run0 :=
  box27033_7_gram30_run0_eq

private def box27033_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram30_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27033_7_gram30_left : Option (Grid 12) := box27033_7_gram30_leftRows.map Grid.ofRows
private theorem box27033_7_gram30_left_eq : splitChild? row27033Orientation.signs box27033_7_gram30_run0 0 0 0 7 (160344178163677) false = box27033_7_gram30_left := by decide +kernel

private def box27033_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_7_gram30_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27033_7_gram30_right : Option (Grid 12) := box27033_7_gram30_rightRows.map Grid.ofRows
private theorem box27033_7_gram30_right_eq : splitChild? row27033Orientation.signs box27033_7_gram30_run0 0 0 0 7 (160344178163677) true = box27033_7_gram30_right := by decide +kernel

private def box27033_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram30_left.bind (run row27033Orientation.signs 6 0x706550747064756360727640))).map Grid.toRows)
private def box27033_7_gram31_run0 : Option (Grid 12) := box27033_7_gram31_run0Rows.map Grid.ofRows
private theorem box27033_7_gram31_run0_eq : (box27033_7_gram30_left.bind (run row27033Orientation.signs 6 0x706550747064756360727640)) = box27033_7_gram31_run0 := by decide +kernel

private theorem box27033_7_gram31_run : box27033_7_gram30_left.bind (run row27033Orientation.signs 6 0x706550747064756360727640) = box27033_7_gram31_run0 :=
  box27033_7_gram31_run0_eq

def box27033_7_gram31 : Tree 12 := .close 6 0x706550747064756360727640
private theorem box27033_7_gram31_checked : box27033_7_gram31.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27033_7_gram31_run (by decide +kernel)

private def box27033_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_7_gram30_right.bind (run row27033Orientation.signs 16 0x42b742977496b4727642423142302130321021b7b19476539143934171407320))).map Grid.toRows)
private def box27033_7_gram32_run0 : Option (Grid 12) := box27033_7_gram32_run0Rows.map Grid.ofRows
private theorem box27033_7_gram32_run0_eq : (box27033_7_gram30_right.bind (run row27033Orientation.signs 16 0x42b742977496b4727642423142302130321021b7b19476539143934171407320)) = box27033_7_gram32_run0 := by decide +kernel

private theorem box27033_7_gram32_run : box27033_7_gram30_right.bind (run row27033Orientation.signs 16 0x42b742977496b4727642423142302130321021b7b19476539143934171407320) = box27033_7_gram32_run0 :=
  box27033_7_gram32_run0_eq

def box27033_7_gram32 : Tree 12 := .close 16 0x42b742977496b4727642423142302130321021b7b19476539143934171407320
private theorem box27033_7_gram32_checked : box27033_7_gram32.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27033_7_gram32_run (by decide +kernel)

def box27033_7_gram30 : Tree 12 := .split 4 0x9143934142979143 0 7 (160344178163677) box27033_7_gram31 box27033_7_gram32
private theorem box27033_7_gram30_checked : box27033_7_gram30.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box27033_7_gram30_run box27033_7_gram30_left_eq box27033_7_gram30_right_eq box27033_7_gram31_checked box27033_7_gram32_checked

def box27033_7_gram22 : Tree 12 := .split 9 0x93646340b1406310b072b062614060727320 4 7 (-119337200496868) box27033_7_gram23 box27033_7_gram30
private theorem box27033_7_gram22_checked : box27033_7_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_7_gram22_run box27033_7_gram22_left_eq box27033_7_gram22_right_eq box27033_7_gram23_checked box27033_7_gram30_checked

def box27033_7_gram0 : Tree 12 := .split 12 0x934190412130321091545491213092b774957195915476b2 0 7 (113944985933378) box27033_7_gram1 box27033_7_gram22
private theorem box27033_7_gram0_checked : box27033_7_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_7_start = true :=
  Tree.checkToFrom_split_eq box27033_7_gram0_run box27033_7_gram0_left_eq box27033_7_gram0_right_eq box27033_7_gram1_checked box27033_7_gram22_checked

def box27033_7 : CoherenceTree 12 := .box box27033_7_gram0

theorem box27033_7_checked : box27033_7.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27033_7_gram0)
    box27033_7_start_eq box27033_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
