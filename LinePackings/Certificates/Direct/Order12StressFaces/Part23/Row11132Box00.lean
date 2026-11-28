module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11132_0_start : Option (Grid 12) := box11132_0_startRows.map Grid.ofRows
private theorem box11132_0_start_eq : (some (angleStart row11132Pattern row11132Cuts (203787883138514, 204157319045446))) = box11132_0_start := by decide +kernel

private def box11132_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_start.bind (run row11132Orientation.signs 4 0x4381321074a982a4))).map Grid.toRows)
private def box11132_0_gram0_run0 : Option (Grid 12) := box11132_0_gram0_run0Rows.map Grid.ofRows
private theorem box11132_0_gram0_run0_eq : (box11132_0_start.bind (run row11132Orientation.signs 4 0x4381321074a982a4)) = box11132_0_gram0_run0 := by decide +kernel

private theorem box11132_0_gram0_run : box11132_0_start.bind (run row11132Orientation.signs 4 0x4381321074a982a4) = box11132_0_gram0_run0 :=
  box11132_0_gram0_run0_eq

private def box11132_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram0_run0 0 0 4 7 (-122461523356815) false).map Grid.toRows)
private def box11132_0_gram0_left : Option (Grid 12) := box11132_0_gram0_leftRows.map Grid.ofRows
private theorem box11132_0_gram0_left_eq : splitChild? row11132Orientation.signs box11132_0_gram0_run0 0 0 4 7 (-122461523356815) false = box11132_0_gram0_left := by decide +kernel

private def box11132_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram0_run0 0 0 4 7 (-122461523356815) true).map Grid.toRows)
private def box11132_0_gram0_right : Option (Grid 12) := box11132_0_gram0_rightRows.map Grid.ofRows
private theorem box11132_0_gram0_right_eq : splitChild? row11132Orientation.signs box11132_0_gram0_run0 0 0 4 7 (-122461523356815) true = box11132_0_gram0_right := by decide +kernel

private theorem box11132_0_gram1_run : box11132_0_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_0_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_0_gram0_left

private def box11132_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram0_left 0 0 3 4 (71452552559055) false).map Grid.toRows)
private def box11132_0_gram1_left : Option (Grid 12) := box11132_0_gram1_leftRows.map Grid.ofRows
private theorem box11132_0_gram1_left_eq : splitChild? row11132Orientation.signs box11132_0_gram0_left 0 0 3 4 (71452552559055) false = box11132_0_gram1_left := by decide +kernel

private def box11132_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram0_left 0 0 3 4 (71452552559055) true).map Grid.toRows)
private def box11132_0_gram1_right : Option (Grid 12) := box11132_0_gram1_rightRows.map Grid.ofRows
private theorem box11132_0_gram1_right_eq : splitChild? row11132Orientation.signs box11132_0_gram0_left 0 0 3 4 (71452552559055) true = box11132_0_gram1_right := by decide +kernel

private theorem box11132_0_gram2_run : box11132_0_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_0_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_0_gram1_left

private def box11132_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram1_left 0 0 4 7 (-163309421201131) false).map Grid.toRows)
private def box11132_0_gram2_left : Option (Grid 12) := box11132_0_gram2_leftRows.map Grid.ofRows
private theorem box11132_0_gram2_left_eq : splitChild? row11132Orientation.signs box11132_0_gram1_left 0 0 4 7 (-163309421201131) false = box11132_0_gram2_left := by decide +kernel

private def box11132_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram1_left 0 0 4 7 (-163309421201131) true).map Grid.toRows)
private def box11132_0_gram2_right : Option (Grid 12) := box11132_0_gram2_rightRows.map Grid.ofRows
private theorem box11132_0_gram2_right_eq : splitChild? row11132Orientation.signs box11132_0_gram1_left 0 0 4 7 (-163309421201131) true = box11132_0_gram2_right := by decide +kernel

private theorem box11132_0_gram3_run : box11132_0_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_0_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_0_gram2_left

private def box11132_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram2_left 0 0 3 4 (42531215316482) false).map Grid.toRows)
private def box11132_0_gram3_left : Option (Grid 12) := box11132_0_gram3_leftRows.map Grid.ofRows
private theorem box11132_0_gram3_left_eq : splitChild? row11132Orientation.signs box11132_0_gram2_left 0 0 3 4 (42531215316482) false = box11132_0_gram3_left := by decide +kernel

private def box11132_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram2_left 0 0 3 4 (42531215316482) true).map Grid.toRows)
private def box11132_0_gram3_right : Option (Grid 12) := box11132_0_gram3_rightRows.map Grid.ofRows
private theorem box11132_0_gram3_right_eq : splitChild? row11132Orientation.signs box11132_0_gram2_left 0 0 3 4 (42531215316482) true = box11132_0_gram3_right := by decide +kernel

private theorem box11132_0_gram4_run : box11132_0_gram3_left.bind (run row11132Orientation.signs 0 0x0) = box11132_0_gram3_left :=
  run_from_zero row11132Orientation.signs 0 box11132_0_gram3_left

private def box11132_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram3_left 0 0 4 7 (-183733370123289) false).map Grid.toRows)
private def box11132_0_gram4_left : Option (Grid 12) := box11132_0_gram4_leftRows.map Grid.ofRows
private theorem box11132_0_gram4_left_eq : splitChild? row11132Orientation.signs box11132_0_gram3_left 0 0 4 7 (-183733370123289) false = box11132_0_gram4_left := by decide +kernel

private def box11132_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram3_left 0 0 4 7 (-183733370123289) true).map Grid.toRows)
private def box11132_0_gram4_right : Option (Grid 12) := box11132_0_gram4_rightRows.map Grid.ofRows
private theorem box11132_0_gram4_right_eq : splitChild? row11132Orientation.signs box11132_0_gram3_left 0 0 4 7 (-183733370123289) true = box11132_0_gram4_right := by decide +kernel

private def box11132_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram4_left.bind (run row11132Orientation.signs 1 0x7641))).map Grid.toRows)
private def box11132_0_gram5_run0 : Option (Grid 12) := box11132_0_gram5_run0Rows.map Grid.ofRows
private theorem box11132_0_gram5_run0_eq : (box11132_0_gram4_left.bind (run row11132Orientation.signs 1 0x7641)) = box11132_0_gram5_run0 := by decide +kernel

private theorem box11132_0_gram5_run : box11132_0_gram4_left.bind (run row11132Orientation.signs 1 0x7641) = box11132_0_gram5_run0 :=
  box11132_0_gram5_run0_eq

def box11132_0_gram5 : Tree 12 := .close 1 0x7641
private theorem box11132_0_gram5_checked : box11132_0_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_0_gram5_run (by decide +kernel)

private def box11132_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram4_right.bind (run row11132Orientation.signs 5 0xa964a697a67491749764))).map Grid.toRows)
private def box11132_0_gram6_run0 : Option (Grid 12) := box11132_0_gram6_run0Rows.map Grid.ofRows
private theorem box11132_0_gram6_run0_eq : (box11132_0_gram4_right.bind (run row11132Orientation.signs 5 0xa964a697a67491749764)) = box11132_0_gram6_run0 := by decide +kernel

private theorem box11132_0_gram6_run : box11132_0_gram4_right.bind (run row11132Orientation.signs 5 0xa964a697a67491749764) = box11132_0_gram6_run0 :=
  box11132_0_gram6_run0_eq

private def box11132_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram6_run0 0 0 3 4 (28070546695196) false).map Grid.toRows)
private def box11132_0_gram6_left : Option (Grid 12) := box11132_0_gram6_leftRows.map Grid.ofRows
private theorem box11132_0_gram6_left_eq : splitChild? row11132Orientation.signs box11132_0_gram6_run0 0 0 3 4 (28070546695196) false = box11132_0_gram6_left := by decide +kernel

private def box11132_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram6_run0 0 0 3 4 (28070546695196) true).map Grid.toRows)
private def box11132_0_gram6_right : Option (Grid 12) := box11132_0_gram6_rightRows.map Grid.ofRows
private theorem box11132_0_gram6_right_eq : splitChild? row11132Orientation.signs box11132_0_gram6_run0 0 0 3 4 (28070546695196) true = box11132_0_gram6_right := by decide +kernel

private def box11132_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram6_left.bind (run row11132Orientation.signs 2 0x87439341))).map Grid.toRows)
private def box11132_0_gram7_run0 : Option (Grid 12) := box11132_0_gram7_run0Rows.map Grid.ofRows
private theorem box11132_0_gram7_run0_eq : (box11132_0_gram6_left.bind (run row11132Orientation.signs 2 0x87439341)) = box11132_0_gram7_run0 := by decide +kernel

private theorem box11132_0_gram7_run : box11132_0_gram6_left.bind (run row11132Orientation.signs 2 0x87439341) = box11132_0_gram7_run0 :=
  box11132_0_gram7_run0_eq

private def box11132_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram7_run0 0 0 4 7 (-173521395662210) false).map Grid.toRows)
private def box11132_0_gram7_left : Option (Grid 12) := box11132_0_gram7_leftRows.map Grid.ofRows
private theorem box11132_0_gram7_left_eq : splitChild? row11132Orientation.signs box11132_0_gram7_run0 0 0 4 7 (-173521395662210) false = box11132_0_gram7_left := by decide +kernel

private def box11132_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram7_run0 0 0 4 7 (-173521395662210) true).map Grid.toRows)
private def box11132_0_gram7_right : Option (Grid 12) := box11132_0_gram7_rightRows.map Grid.ofRows
private theorem box11132_0_gram7_right_eq : splitChild? row11132Orientation.signs box11132_0_gram7_run0 0 0 4 7 (-173521395662210) true = box11132_0_gram7_right := by decide +kernel

private def box11132_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram7_left.bind (run row11132Orientation.signs 10 0x84b998a787a4a96484b998a7a974a67497648743))).map Grid.toRows)
private def box11132_0_gram8_run0 : Option (Grid 12) := box11132_0_gram8_run0Rows.map Grid.ofRows
private theorem box11132_0_gram8_run0_eq : (box11132_0_gram7_left.bind (run row11132Orientation.signs 10 0x84b998a787a4a96484b998a7a974a67497648743)) = box11132_0_gram8_run0 := by decide +kernel

private theorem box11132_0_gram8_run : box11132_0_gram7_left.bind (run row11132Orientation.signs 10 0x84b998a787a4a96484b998a7a974a67497648743) = box11132_0_gram8_run0 :=
  box11132_0_gram8_run0_eq

def box11132_0_gram8 : Tree 12 := .close 10 0x84b998a787a4a96484b998a7a974a67497648743
private theorem box11132_0_gram8_checked : box11132_0_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_0_gram8_run (by decide +kernel)

private def box11132_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram7_right.bind (run row11132Orientation.signs 10 0x43b9b39898a793a787a4a38484b998a7a9749764))).map Grid.toRows)
private def box11132_0_gram9_run0 : Option (Grid 12) := box11132_0_gram9_run0Rows.map Grid.ofRows
private theorem box11132_0_gram9_run0_eq : (box11132_0_gram7_right.bind (run row11132Orientation.signs 10 0x43b9b39898a793a787a4a38484b998a7a9749764)) = box11132_0_gram9_run0 := by decide +kernel

private theorem box11132_0_gram9_run : box11132_0_gram7_right.bind (run row11132Orientation.signs 10 0x43b9b39898a793a787a4a38484b998a7a9749764) = box11132_0_gram9_run0 :=
  box11132_0_gram9_run0_eq

def box11132_0_gram9 : Tree 12 := .close 10 0x43b9b39898a793a787a4a38484b998a7a9749764
private theorem box11132_0_gram9_checked : box11132_0_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram9_run (by decide +kernel)

def box11132_0_gram7 : Tree 12 := .split 2 0x87439341 4 7 (-173521395662210) box11132_0_gram8 box11132_0_gram9
private theorem box11132_0_gram7_checked : box11132_0_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram7_run box11132_0_gram7_left_eq box11132_0_gram7_right_eq box11132_0_gram8_checked box11132_0_gram9_checked

private def box11132_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram6_right.bind (run row11132Orientation.signs 20 0x84b9b48282b5b254857353626542543253a8a384824353626342324084b985a998a7a36487434031))).map Grid.toRows)
private def box11132_0_gram10_run0 : Option (Grid 12) := box11132_0_gram10_run0Rows.map Grid.ofRows
private theorem box11132_0_gram10_run0_eq : (box11132_0_gram6_right.bind (run row11132Orientation.signs 20 0x84b9b48282b5b254857353626542543253a8a384824353626342324084b985a998a7a36487434031)) = box11132_0_gram10_run0 := by decide +kernel

private theorem box11132_0_gram10_run : box11132_0_gram6_right.bind (run row11132Orientation.signs 20 0x84b9b48282b5b254857353626542543253a8a384824353626342324084b985a998a7a36487434031) = box11132_0_gram10_run0 :=
  box11132_0_gram10_run0_eq

def box11132_0_gram10 : Tree 12 := .close 20 0x84b9b48282b5b254857353626542543253a8a384824353626342324084b985a998a7a36487434031
private theorem box11132_0_gram10_checked : box11132_0_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram10_run (by decide +kernel)

def box11132_0_gram6 : Tree 12 := .split 5 0xa964a697a67491749764 3 4 (28070546695196) box11132_0_gram7 box11132_0_gram10
private theorem box11132_0_gram6_checked : box11132_0_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_0_gram6_run box11132_0_gram6_left_eq box11132_0_gram6_right_eq box11132_0_gram7_checked box11132_0_gram10_checked

def box11132_0_gram4 : Tree 12 := .split 0 0x0 4 7 (-183733370123289) box11132_0_gram5 box11132_0_gram6
private theorem box11132_0_gram4_checked : box11132_0_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram4_run box11132_0_gram4_left_eq box11132_0_gram4_right_eq box11132_0_gram5_checked box11132_0_gram6_checked

private def box11132_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_0_gram11_run0 : Option (Grid 12) := box11132_0_gram11_run0Rows.map Grid.ofRows
private theorem box11132_0_gram11_run0_eq : (box11132_0_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_0_gram11_run0 := by decide +kernel

private theorem box11132_0_gram11_run : box11132_0_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_0_gram11_run0 :=
  box11132_0_gram11_run0_eq

def box11132_0_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_0_gram11_checked : box11132_0_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram11_run (by decide +kernel)

def box11132_0_gram3 : Tree 12 := .split 0 0x0 3 4 (42531215316482) box11132_0_gram4 box11132_0_gram11
private theorem box11132_0_gram3_checked : box11132_0_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram3_run box11132_0_gram3_left_eq box11132_0_gram3_right_eq box11132_0_gram4_checked box11132_0_gram11_checked

private theorem box11132_0_gram12_run : box11132_0_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_0_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_0_gram2_right

private def box11132_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram2_right 0 0 3 4 (42531215316482) false).map Grid.toRows)
private def box11132_0_gram12_left : Option (Grid 12) := box11132_0_gram12_leftRows.map Grid.ofRows
private theorem box11132_0_gram12_left_eq : splitChild? row11132Orientation.signs box11132_0_gram2_right 0 0 3 4 (42531215316482) false = box11132_0_gram12_left := by decide +kernel

private def box11132_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram2_right 0 0 3 4 (42531215316482) true).map Grid.toRows)
private def box11132_0_gram12_right : Option (Grid 12) := box11132_0_gram12_rightRows.map Grid.ofRows
private theorem box11132_0_gram12_right_eq : splitChild? row11132Orientation.signs box11132_0_gram2_right 0 0 3 4 (42531215316482) true = box11132_0_gram12_right := by decide +kernel

private def box11132_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram12_left.bind (run row11132Orientation.signs 4 0x2130824332404031))).map Grid.toRows)
private def box11132_0_gram13_run0 : Option (Grid 12) := box11132_0_gram13_run0Rows.map Grid.ofRows
private theorem box11132_0_gram13_run0_eq : (box11132_0_gram12_left.bind (run row11132Orientation.signs 4 0x2130824332404031)) = box11132_0_gram13_run0 := by decide +kernel

private theorem box11132_0_gram13_run : box11132_0_gram12_left.bind (run row11132Orientation.signs 4 0x2130824332404031) = box11132_0_gram13_run0 :=
  box11132_0_gram13_run0_eq

private def box11132_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram13_run0 0 0 4 7 (-142885472278973) false).map Grid.toRows)
private def box11132_0_gram13_left : Option (Grid 12) := box11132_0_gram13_leftRows.map Grid.ofRows
private theorem box11132_0_gram13_left_eq : splitChild? row11132Orientation.signs box11132_0_gram13_run0 0 0 4 7 (-142885472278973) false = box11132_0_gram13_left := by decide +kernel

private def box11132_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram13_run0 0 0 4 7 (-142885472278973) true).map Grid.toRows)
private def box11132_0_gram13_right : Option (Grid 12) := box11132_0_gram13_rightRows.map Grid.ofRows
private theorem box11132_0_gram13_right_eq : splitChild? row11132Orientation.signs box11132_0_gram13_run0 0 0 4 7 (-142885472278973) true = box11132_0_gram13_right := by decide +kernel

private def box11132_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram13_left.bind (run row11132Orientation.signs 9 0x82a585a998a7a296a964a674937497648743))).map Grid.toRows)
private def box11132_0_gram14_run0 : Option (Grid 12) := box11132_0_gram14_run0Rows.map Grid.ofRows
private theorem box11132_0_gram14_run0_eq : (box11132_0_gram13_left.bind (run row11132Orientation.signs 9 0x82a585a998a7a296a964a674937497648743)) = box11132_0_gram14_run0 := by decide +kernel

private theorem box11132_0_gram14_run : box11132_0_gram13_left.bind (run row11132Orientation.signs 9 0x82a585a998a7a296a964a674937497648743) = box11132_0_gram14_run0 :=
  box11132_0_gram14_run0_eq

private def box11132_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram14_run0 0 0 3 4 (28070546695196) false).map Grid.toRows)
private def box11132_0_gram14_left : Option (Grid 12) := box11132_0_gram14_leftRows.map Grid.ofRows
private theorem box11132_0_gram14_left_eq : splitChild? row11132Orientation.signs box11132_0_gram14_run0 0 0 3 4 (28070546695196) false = box11132_0_gram14_left := by decide +kernel

private def box11132_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram14_run0 0 0 3 4 (28070546695196) true).map Grid.toRows)
private def box11132_0_gram14_right : Option (Grid 12) := box11132_0_gram14_rightRows.map Grid.ofRows
private theorem box11132_0_gram14_right_eq : splitChild? row11132Orientation.signs box11132_0_gram14_run0 0 0 3 4 (28070546695196) true = box11132_0_gram14_right := by decide +kernel

private def box11132_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram14_left.bind (run row11132Orientation.signs 2 0x86436341))).map Grid.toRows)
private def box11132_0_gram15_run0 : Option (Grid 12) := box11132_0_gram15_run0Rows.map Grid.ofRows
private theorem box11132_0_gram15_run0_eq : (box11132_0_gram14_left.bind (run row11132Orientation.signs 2 0x86436341)) = box11132_0_gram15_run0 := by decide +kernel

private theorem box11132_0_gram15_run : box11132_0_gram14_left.bind (run row11132Orientation.signs 2 0x86436341) = box11132_0_gram15_run0 :=
  box11132_0_gram15_run0_eq

private def box11132_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram15_run0 0 0 4 7 (-153097446740052) false).map Grid.toRows)
private def box11132_0_gram15_left : Option (Grid 12) := box11132_0_gram15_leftRows.map Grid.ofRows
private theorem box11132_0_gram15_left_eq : splitChild? row11132Orientation.signs box11132_0_gram15_run0 0 0 4 7 (-153097446740052) false = box11132_0_gram15_left := by decide +kernel

private def box11132_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram15_run0 0 0 4 7 (-153097446740052) true).map Grid.toRows)
private def box11132_0_gram15_right : Option (Grid 12) := box11132_0_gram15_rightRows.map Grid.ofRows
private theorem box11132_0_gram15_right_eq : splitChild? row11132Orientation.signs box11132_0_gram15_run0 0 0 4 7 (-153097446740052) true = box11132_0_gram15_right := by decide +kernel

private def box11132_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram15_left.bind (run row11132Orientation.signs 14 0x43b9b39898a793a7a384a964876484b998a786a7a974a67497648743))).map Grid.toRows)
private def box11132_0_gram16_run0 : Option (Grid 12) := box11132_0_gram16_run0Rows.map Grid.ofRows
private theorem box11132_0_gram16_run0_eq : (box11132_0_gram15_left.bind (run row11132Orientation.signs 14 0x43b9b39898a793a7a384a964876484b998a786a7a974a67497648743)) = box11132_0_gram16_run0 := by decide +kernel

private theorem box11132_0_gram16_run : box11132_0_gram15_left.bind (run row11132Orientation.signs 14 0x43b9b39898a793a7a384a964876484b998a786a7a974a67497648743) = box11132_0_gram16_run0 :=
  box11132_0_gram16_run0_eq

def box11132_0_gram16 : Tree 12 := .close 14 0x43b9b39898a793a7a384a964876484b998a786a7a974a67497648743
private theorem box11132_0_gram16_checked : box11132_0_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_0_gram16_run (by decide +kernel)

private def box11132_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram15_right.bind (run row11132Orientation.signs 5 0x63848674637486738743))).map Grid.toRows)
private def box11132_0_gram17_run0 : Option (Grid 12) := box11132_0_gram17_run0Rows.map Grid.ofRows
private theorem box11132_0_gram17_run0_eq : (box11132_0_gram15_right.bind (run row11132Orientation.signs 5 0x63848674637486738743)) = box11132_0_gram17_run0 := by decide +kernel

private theorem box11132_0_gram17_run : box11132_0_gram15_right.bind (run row11132Orientation.signs 5 0x63848674637486738743) = box11132_0_gram17_run0 :=
  box11132_0_gram17_run0_eq

def box11132_0_gram17 : Tree 12 := .close 5 0x63848674637486738743
private theorem box11132_0_gram17_checked : box11132_0_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram17_run (by decide +kernel)

def box11132_0_gram15 : Tree 12 := .split 2 0x86436341 4 7 (-153097446740052) box11132_0_gram16 box11132_0_gram17
private theorem box11132_0_gram15_checked : box11132_0_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram15_run box11132_0_gram15_left_eq box11132_0_gram15_right_eq box11132_0_gram16_checked box11132_0_gram17_checked

private def box11132_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram14_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_0_gram18_run0 : Option (Grid 12) := box11132_0_gram18_run0Rows.map Grid.ofRows
private theorem box11132_0_gram18_run0_eq : (box11132_0_gram14_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_0_gram18_run0 := by decide +kernel

private theorem box11132_0_gram18_run : box11132_0_gram14_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_0_gram18_run0 :=
  box11132_0_gram18_run0_eq

def box11132_0_gram18 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_0_gram18_checked : box11132_0_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram18_run (by decide +kernel)

def box11132_0_gram14 : Tree 12 := .split 9 0x82a585a998a7a296a964a674937497648743 3 4 (28070546695196) box11132_0_gram15 box11132_0_gram18
private theorem box11132_0_gram14_checked : box11132_0_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram14_run box11132_0_gram14_left_eq box11132_0_gram14_right_eq box11132_0_gram15_checked box11132_0_gram18_checked

private def box11132_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram13_right.bind (run row11132Orientation.signs 32 0x82b585748743b2438243b4525432321084b953a898a7a387427621767243536287427261213032104276217682a5a2747243728482a5a2968574a964a3645476a67497648743))).map Grid.toRows)
private def box11132_0_gram19_run0 : Option (Grid 12) := box11132_0_gram19_run0Rows.map Grid.ofRows
private theorem box11132_0_gram19_run0_eq : (box11132_0_gram13_right.bind (run row11132Orientation.signs 32 0x82b585748743b2438243b4525432321084b953a898a7a387427621767243536287427261213032104276217682a5a2747243728482a5a2968574a964a3645476a67497648743)) = box11132_0_gram19_run0 := by decide +kernel

private def box11132_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram19_run0.bind (run row11132Orientation.signs 3 0x82b585748743))).map Grid.toRows)
private def box11132_0_gram19_run32 : Option (Grid 12) := box11132_0_gram19_run32Rows.map Grid.ofRows
private theorem box11132_0_gram19_run32_eq : (box11132_0_gram19_run0.bind (run row11132Orientation.signs 3 0x82b585748743)) = box11132_0_gram19_run32 := by decide +kernel

private theorem box11132_0_gram19_run : box11132_0_gram13_right.bind (run row11132Orientation.signs 35 0x82b585748743b2438243b4525432321084b953a898a7a387427621767243536287427261213032104276217682a5a2747243728482a5a2968574a964a3645476a67497648743) = box11132_0_gram19_run32 :=
  run_from_eq row11132Orientation.signs 32 3 0x82b585748743b2438243b4525432321084b953a898a7a387427621767243536287427261213032104276217682a5a2747243728482a5a2968574a964a3645476a67497648743 box11132_0_gram19_run0_eq (box11132_0_gram19_run32_eq)

def box11132_0_gram19 : Tree 12 := .close 35 0x82b585748743b2438243b4525432321084b953a898a7a387427621767243536287427261213032104276217682a5a2747243728482a5a2968574a964a3645476a67497648743
private theorem box11132_0_gram19_checked : box11132_0_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram19_run (by decide +kernel)

def box11132_0_gram13 : Tree 12 := .split 4 0x2130824332404031 4 7 (-142885472278973) box11132_0_gram14 box11132_0_gram19
private theorem box11132_0_gram13_checked : box11132_0_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram13_run box11132_0_gram13_left_eq box11132_0_gram13_right_eq box11132_0_gram14_checked box11132_0_gram19_checked

private def box11132_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram12_right.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_0_gram20_run0 : Option (Grid 12) := box11132_0_gram20_run0Rows.map Grid.ofRows
private theorem box11132_0_gram20_run0_eq : (box11132_0_gram12_right.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_0_gram20_run0 := by decide +kernel

private theorem box11132_0_gram20_run : box11132_0_gram12_right.bind (run row11132Orientation.signs 2 0x87434031) = box11132_0_gram20_run0 :=
  box11132_0_gram20_run0_eq

private def box11132_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram20_run0 0 0 4 7 (-142885472278973) false).map Grid.toRows)
private def box11132_0_gram20_left : Option (Grid 12) := box11132_0_gram20_leftRows.map Grid.ofRows
private theorem box11132_0_gram20_left_eq : splitChild? row11132Orientation.signs box11132_0_gram20_run0 0 0 4 7 (-142885472278973) false = box11132_0_gram20_left := by decide +kernel

private def box11132_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram20_run0 0 0 4 7 (-142885472278973) true).map Grid.toRows)
private def box11132_0_gram20_right : Option (Grid 12) := box11132_0_gram20_rightRows.map Grid.ofRows
private theorem box11132_0_gram20_right_eq : splitChild? row11132Orientation.signs box11132_0_gram20_run0 0 0 4 7 (-142885472278973) true = box11132_0_gram20_right := by decide +kernel

private def box11132_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram20_left.bind (run row11132Orientation.signs 12 0x84b9b482824082a5804384b998a7a296a964a67497648743))).map Grid.toRows)
private def box11132_0_gram21_run0 : Option (Grid 12) := box11132_0_gram21_run0Rows.map Grid.ofRows
private theorem box11132_0_gram21_run0_eq : (box11132_0_gram20_left.bind (run row11132Orientation.signs 12 0x84b9b482824082a5804384b998a7a296a964a67497648743)) = box11132_0_gram21_run0 := by decide +kernel

private theorem box11132_0_gram21_run : box11132_0_gram20_left.bind (run row11132Orientation.signs 12 0x84b9b482824082a5804384b998a7a296a964a67497648743) = box11132_0_gram21_run0 :=
  box11132_0_gram21_run0_eq

def box11132_0_gram21 : Tree 12 := .close 12 0x84b9b482824082a5804384b998a7a296a964a67497648743
private theorem box11132_0_gram21_checked : box11132_0_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box11132_0_gram21_run (by decide +kernel)

private def box11132_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram20_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764))).map Grid.toRows)
private def box11132_0_gram22_run0 : Option (Grid 12) := box11132_0_gram22_run0Rows.map Grid.ofRows
private theorem box11132_0_gram22_run0_eq : (box11132_0_gram20_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764)) = box11132_0_gram22_run0 := by decide +kernel

private theorem box11132_0_gram22_run : box11132_0_gram20_right.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a964a296a6749764) = box11132_0_gram22_run0 :=
  box11132_0_gram22_run0_eq

def box11132_0_gram22 : Tree 12 := .close 10 0x84b9b482824084b998a782a5a964a296a6749764
private theorem box11132_0_gram22_checked : box11132_0_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram22_run (by decide +kernel)

def box11132_0_gram20 : Tree 12 := .split 2 0x87434031 4 7 (-142885472278973) box11132_0_gram21 box11132_0_gram22
private theorem box11132_0_gram20_checked : box11132_0_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_0_gram20_run box11132_0_gram20_left_eq box11132_0_gram20_right_eq box11132_0_gram21_checked box11132_0_gram22_checked

def box11132_0_gram12 : Tree 12 := .split 0 0x0 3 4 (42531215316482) box11132_0_gram13 box11132_0_gram20
private theorem box11132_0_gram12_checked : box11132_0_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_0_gram12_run box11132_0_gram12_left_eq box11132_0_gram12_right_eq box11132_0_gram13_checked box11132_0_gram20_checked

def box11132_0_gram2 : Tree 12 := .split 0 0x0 4 7 (-163309421201131) box11132_0_gram3 box11132_0_gram12
private theorem box11132_0_gram2_checked : box11132_0_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram2_run box11132_0_gram2_left_eq box11132_0_gram2_right_eq box11132_0_gram3_checked box11132_0_gram12_checked

private def box11132_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram1_right.bind (run row11132Orientation.signs 6 0x324040314321213032404031))).map Grid.toRows)
private def box11132_0_gram23_run0 : Option (Grid 12) := box11132_0_gram23_run0Rows.map Grid.ofRows
private theorem box11132_0_gram23_run0_eq : (box11132_0_gram1_right.bind (run row11132Orientation.signs 6 0x324040314321213032404031)) = box11132_0_gram23_run0 := by decide +kernel

private theorem box11132_0_gram23_run : box11132_0_gram1_right.bind (run row11132Orientation.signs 6 0x324040314321213032404031) = box11132_0_gram23_run0 :=
  box11132_0_gram23_run0_eq

private def box11132_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram23_run0 0 0 4 7 (-142232051376633) false).map Grid.toRows)
private def box11132_0_gram23_left : Option (Grid 12) := box11132_0_gram23_leftRows.map Grid.ofRows
private theorem box11132_0_gram23_left_eq : splitChild? row11132Orientation.signs box11132_0_gram23_run0 0 0 4 7 (-142232051376633) false = box11132_0_gram23_left := by decide +kernel

private def box11132_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram23_run0 0 0 4 7 (-142232051376633) true).map Grid.toRows)
private def box11132_0_gram23_right : Option (Grid 12) := box11132_0_gram23_rightRows.map Grid.ofRows
private theorem box11132_0_gram23_right_eq : splitChild? row11132Orientation.signs box11132_0_gram23_run0 0 0 4 7 (-142232051376633) true = box11132_0_gram23_right := by decide +kernel

private def box11132_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram23_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_0_gram24_run0 : Option (Grid 12) := box11132_0_gram24_run0Rows.map Grid.ofRows
private theorem box11132_0_gram24_run0_eq : (box11132_0_gram23_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_0_gram24_run0 := by decide +kernel

private theorem box11132_0_gram24_run : box11132_0_gram23_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_0_gram24_run0 :=
  box11132_0_gram24_run0_eq

def box11132_0_gram24 : Tree 12 := .close 1 0x7043
private theorem box11132_0_gram24_checked : box11132_0_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box11132_0_gram24_run (by decide +kernel)

private def box11132_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram23_right.bind (run row11132Orientation.signs 14 0x84b9b482824084b998a782a5a974a27497647264b254874342312130))).map Grid.toRows)
private def box11132_0_gram25_run0 : Option (Grid 12) := box11132_0_gram25_run0Rows.map Grid.ofRows
private theorem box11132_0_gram25_run0_eq : (box11132_0_gram23_right.bind (run row11132Orientation.signs 14 0x84b9b482824084b998a782a5a974a27497647264b254874342312130)) = box11132_0_gram25_run0 := by decide +kernel

private theorem box11132_0_gram25_run : box11132_0_gram23_right.bind (run row11132Orientation.signs 14 0x84b9b482824084b998a782a5a974a27497647264b254874342312130) = box11132_0_gram25_run0 :=
  box11132_0_gram25_run0_eq

def box11132_0_gram25 : Tree 12 := .close 14 0x84b9b482824084b998a782a5a974a27497647264b254874342312130
private theorem box11132_0_gram25_checked : box11132_0_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram25_run (by decide +kernel)

def box11132_0_gram23 : Tree 12 := .split 6 0x324040314321213032404031 4 7 (-142232051376633) box11132_0_gram24 box11132_0_gram25
private theorem box11132_0_gram23_checked : box11132_0_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_0_gram23_run box11132_0_gram23_left_eq box11132_0_gram23_right_eq box11132_0_gram24_checked box11132_0_gram25_checked

def box11132_0_gram1 : Tree 12 := .split 0 0x0 3 4 (71452552559055) box11132_0_gram2 box11132_0_gram23
private theorem box11132_0_gram1_checked : box11132_0_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram1_run box11132_0_gram1_left_eq box11132_0_gram1_right_eq box11132_0_gram2_checked box11132_0_gram23_checked

private def box11132_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram0_right.bind (run row11132Orientation.signs 2 0x5476a674))).map Grid.toRows)
private def box11132_0_gram26_run0 : Option (Grid 12) := box11132_0_gram26_run0Rows.map Grid.ofRows
private theorem box11132_0_gram26_run0_eq : (box11132_0_gram0_right.bind (run row11132Orientation.signs 2 0x5476a674)) = box11132_0_gram26_run0 := by decide +kernel

private theorem box11132_0_gram26_run : box11132_0_gram0_right.bind (run row11132Orientation.signs 2 0x5476a674) = box11132_0_gram26_run0 :=
  box11132_0_gram26_run0_eq

private def box11132_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram26_run0 0 0 3 4 (75900152713972) false).map Grid.toRows)
private def box11132_0_gram26_left : Option (Grid 12) := box11132_0_gram26_leftRows.map Grid.ofRows
private theorem box11132_0_gram26_left_eq : splitChild? row11132Orientation.signs box11132_0_gram26_run0 0 0 3 4 (75900152713972) false = box11132_0_gram26_left := by decide +kernel

private def box11132_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram26_run0 0 0 3 4 (75900152713972) true).map Grid.toRows)
private def box11132_0_gram26_right : Option (Grid 12) := box11132_0_gram26_rightRows.map Grid.ofRows
private theorem box11132_0_gram26_right_eq : splitChild? row11132Orientation.signs box11132_0_gram26_run0 0 0 3 4 (75900152713972) true = box11132_0_gram26_right := by decide +kernel

private theorem box11132_0_gram27_run : box11132_0_gram26_left.bind (run row11132Orientation.signs 0 0x0) = box11132_0_gram26_left :=
  run_from_zero row11132Orientation.signs 0 box11132_0_gram26_left

private def box11132_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram26_left 0 0 4 7 (-81613625512500) false).map Grid.toRows)
private def box11132_0_gram27_left : Option (Grid 12) := box11132_0_gram27_leftRows.map Grid.ofRows
private theorem box11132_0_gram27_left_eq : splitChild? row11132Orientation.signs box11132_0_gram26_left 0 0 4 7 (-81613625512500) false = box11132_0_gram27_left := by decide +kernel

private def box11132_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram26_left 0 0 4 7 (-81613625512500) true).map Grid.toRows)
private def box11132_0_gram27_right : Option (Grid 12) := box11132_0_gram27_rightRows.map Grid.ofRows
private theorem box11132_0_gram27_right_eq : splitChild? row11132Orientation.signs box11132_0_gram26_left 0 0 4 7 (-81613625512500) true = box11132_0_gram27_right := by decide +kernel

private def box11132_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram27_left.bind (run row11132Orientation.signs 10 0x61a4a964b254934154a7a197a674917497647264))).map Grid.toRows)
private def box11132_0_gram28_run0 : Option (Grid 12) := box11132_0_gram28_run0Rows.map Grid.ofRows
private theorem box11132_0_gram28_run0_eq : (box11132_0_gram27_left.bind (run row11132Orientation.signs 10 0x61a4a964b254934154a7a197a674917497647264)) = box11132_0_gram28_run0 := by decide +kernel

private theorem box11132_0_gram28_run : box11132_0_gram27_left.bind (run row11132Orientation.signs 10 0x61a4a964b254934154a7a197a674917497647264) = box11132_0_gram28_run0 :=
  box11132_0_gram28_run0_eq

private def box11132_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram28_run0 0 0 3 4 (44755015393941) false).map Grid.toRows)
private def box11132_0_gram28_left : Option (Grid 12) := box11132_0_gram28_leftRows.map Grid.ofRows
private theorem box11132_0_gram28_left_eq : splitChild? row11132Orientation.signs box11132_0_gram28_run0 0 0 3 4 (44755015393941) false = box11132_0_gram28_left := by decide +kernel

private def box11132_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_0_gram28_run0 0 0 3 4 (44755015393941) true).map Grid.toRows)
private def box11132_0_gram28_right : Option (Grid 12) := box11132_0_gram28_rightRows.map Grid.ofRows
private theorem box11132_0_gram28_right_eq : splitChild? row11132Orientation.signs box11132_0_gram28_run0 0 0 3 4 (44755015393941) true = box11132_0_gram28_right := by decide +kernel

private def box11132_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram28_left.bind (run row11132Orientation.signs 5 0xa397a387938487439341))).map Grid.toRows)
private def box11132_0_gram29_run0 : Option (Grid 12) := box11132_0_gram29_run0Rows.map Grid.ofRows
private theorem box11132_0_gram29_run0_eq : (box11132_0_gram28_left.bind (run row11132Orientation.signs 5 0xa397a387938487439341)) = box11132_0_gram29_run0 := by decide +kernel

private theorem box11132_0_gram29_run : box11132_0_gram28_left.bind (run row11132Orientation.signs 5 0xa397a387938487439341) = box11132_0_gram29_run0 :=
  box11132_0_gram29_run0_eq

def box11132_0_gram29 : Tree 12 := .close 5 0xa397a387938487439341
private theorem box11132_0_gram29_checked : box11132_0_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box11132_0_gram29_run (by decide +kernel)

private def box11132_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram28_right.bind (run row11132Orientation.signs 31 0x84b998a79764b482873284a072407430a097429682a5704390627042608192617261213086a7a27691849243724398718740824032409384814390414031))).map Grid.toRows)
private def box11132_0_gram30_run0 : Option (Grid 12) := box11132_0_gram30_run0Rows.map Grid.ofRows
private theorem box11132_0_gram30_run0_eq : (box11132_0_gram28_right.bind (run row11132Orientation.signs 31 0x84b998a79764b482873284a072407430a097429682a5704390627042608192617261213086a7a27691849243724398718740824032409384814390414031)) = box11132_0_gram30_run0 := by decide +kernel

private theorem box11132_0_gram30_run : box11132_0_gram28_right.bind (run row11132Orientation.signs 31 0x84b998a79764b482873284a072407430a097429682a5704390627042608192617261213086a7a27691849243724398718740824032409384814390414031) = box11132_0_gram30_run0 :=
  box11132_0_gram30_run0_eq

def box11132_0_gram30 : Tree 12 := .close 31 0x84b998a79764b482873284a072407430a097429682a5704390627042608192617261213086a7a27691849243724398718740824032409384814390414031
private theorem box11132_0_gram30_checked : box11132_0_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram30_run (by decide +kernel)

def box11132_0_gram28 : Tree 12 := .split 10 0x61a4a964b254934154a7a197a674917497647264 3 4 (44755015393941) box11132_0_gram29 box11132_0_gram30
private theorem box11132_0_gram28_checked : box11132_0_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram28_run box11132_0_gram28_left_eq box11132_0_gram28_right_eq box11132_0_gram29_checked box11132_0_gram30_checked

private def box11132_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram27_right.bind (run row11132Orientation.signs 10 0x819797a487a48194719491849874917481748743))).map Grid.toRows)
private def box11132_0_gram31_run0 : Option (Grid 12) := box11132_0_gram31_run0Rows.map Grid.ofRows
private theorem box11132_0_gram31_run0_eq : (box11132_0_gram27_right.bind (run row11132Orientation.signs 10 0x819797a487a48194719491849874917481748743)) = box11132_0_gram31_run0 := by decide +kernel

private theorem box11132_0_gram31_run : box11132_0_gram27_right.bind (run row11132Orientation.signs 10 0x819797a487a48194719491849874917481748743) = box11132_0_gram31_run0 :=
  box11132_0_gram31_run0_eq

def box11132_0_gram31 : Tree 12 := .close 10 0x819797a487a48194719491849874917481748743
private theorem box11132_0_gram31_checked : box11132_0_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram31_run (by decide +kernel)

def box11132_0_gram27 : Tree 12 := .split 0 0x0 4 7 (-81613625512500) box11132_0_gram28 box11132_0_gram31
private theorem box11132_0_gram27_checked : box11132_0_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box11132_0_gram27_run box11132_0_gram27_left_eq box11132_0_gram27_right_eq box11132_0_gram28_checked box11132_0_gram31_checked

private def box11132_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram26_right.bind (run row11132Orientation.signs 32 0x84b99864b482864286324231824032402130431082b5b25454727432423140318540724032402130431054a7708472645062634260427481608186717261423140313240213043108143403187403240431086a7874386434031))).map Grid.toRows)
private def box11132_0_gram32_run0 : Option (Grid 12) := box11132_0_gram32_run0Rows.map Grid.ofRows
private theorem box11132_0_gram32_run0_eq : (box11132_0_gram26_right.bind (run row11132Orientation.signs 32 0x84b99864b482864286324231824032402130431082b5b25454727432423140318540724032402130431054a7708472645062634260427481608186717261423140313240213043108143403187403240431086a7874386434031)) = box11132_0_gram32_run0 := by decide +kernel

private def box11132_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_0_gram32_run0.bind (run row11132Orientation.signs 13 0x84b99864b482864286324231824032402130431082b5b2545472))).map Grid.toRows)
private def box11132_0_gram32_run32 : Option (Grid 12) := box11132_0_gram32_run32Rows.map Grid.ofRows
private theorem box11132_0_gram32_run32_eq : (box11132_0_gram32_run0.bind (run row11132Orientation.signs 13 0x84b99864b482864286324231824032402130431082b5b2545472)) = box11132_0_gram32_run32 := by decide +kernel

private theorem box11132_0_gram32_run : box11132_0_gram26_right.bind (run row11132Orientation.signs 45 0x84b99864b482864286324231824032402130431082b5b25454727432423140318540724032402130431054a7708472645062634260427481608186717261423140313240213043108143403187403240431086a7874386434031) = box11132_0_gram32_run32 :=
  run_from_eq row11132Orientation.signs 32 13 0x84b99864b482864286324231824032402130431082b5b25454727432423140318540724032402130431054a7708472645062634260427481608186717261423140313240213043108143403187403240431086a7874386434031 box11132_0_gram32_run0_eq (box11132_0_gram32_run32_eq)

def box11132_0_gram32 : Tree 12 := .close 45 0x84b99864b482864286324231824032402130431082b5b25454727432423140318540724032402130431054a7708472645062634260427481608186717261423140313240213043108143403187403240431086a7874386434031
private theorem box11132_0_gram32_checked : box11132_0_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box11132_0_gram32_run (by decide +kernel)

def box11132_0_gram26 : Tree 12 := .split 2 0x5476a674 3 4 (75900152713972) box11132_0_gram27 box11132_0_gram32
private theorem box11132_0_gram26_checked : box11132_0_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_0_gram26_run box11132_0_gram26_left_eq box11132_0_gram26_right_eq box11132_0_gram27_checked box11132_0_gram32_checked

def box11132_0_gram0 : Tree 12 := .split 4 0x4381321074a982a4 4 7 (-122461523356815) box11132_0_gram1 box11132_0_gram26
private theorem box11132_0_gram0_checked : box11132_0_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_0_start = true :=
  Tree.checkToFrom_split_eq box11132_0_gram0_run box11132_0_gram0_left_eq box11132_0_gram0_right_eq box11132_0_gram1_checked box11132_0_gram26_checked

def box11132_0 : CoherenceTree 12 := .box box11132_0_gram0

theorem box11132_0_checked : box11132_0.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11132_0_gram0)
    box11132_0_start_eq box11132_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
