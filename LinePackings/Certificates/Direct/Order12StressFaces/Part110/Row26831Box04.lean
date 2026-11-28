module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26831_4_start : Option (Grid 12) := box26831_4_startRows.map Grid.ofRows
private theorem box26831_4_start_eq : (some (angleStart row26831Pattern row26831Cuts (205265626766245, 205635062673177))) = box26831_4_start := by decide +kernel

private def box26831_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_start.bind (run row26831Orientation.signs 13 0x82303210213032102130851032105041b493b183804354a18041))).map Grid.toRows)
private def box26831_4_gram0_run0 : Option (Grid 12) := box26831_4_gram0_run0Rows.map Grid.ofRows
private theorem box26831_4_gram0_run0_eq : (box26831_4_start.bind (run row26831Orientation.signs 13 0x82303210213032102130851032105041b493b183804354a18041)) = box26831_4_gram0_run0 := by decide +kernel

private theorem box26831_4_gram0_run : box26831_4_start.bind (run row26831Orientation.signs 13 0x82303210213032102130851032105041b493b183804354a18041) = box26831_4_gram0_run0 :=
  box26831_4_gram0_run0_eq

private def box26831_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram0_run0 0 0 1 6 (111770001300543) false).map Grid.toRows)
private def box26831_4_gram0_left : Option (Grid 12) := box26831_4_gram0_leftRows.map Grid.ofRows
private theorem box26831_4_gram0_left_eq : splitChild? row26831Orientation.signs box26831_4_gram0_run0 0 0 1 6 (111770001300543) false = box26831_4_gram0_left := by decide +kernel

private def box26831_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram0_run0 0 0 1 6 (111770001300543) true).map Grid.toRows)
private def box26831_4_gram0_right : Option (Grid 12) := box26831_4_gram0_rightRows.map Grid.ofRows
private theorem box26831_4_gram0_right_eq : splitChild? row26831Orientation.signs box26831_4_gram0_run0 0 0 1 6 (111770001300543) true = box26831_4_gram0_right := by decide +kernel

private theorem box26831_4_gram1_run : box26831_4_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_4_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_4_gram0_left

private def box26831_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram0_left 0 0 6 8 (-111770001300544) false).map Grid.toRows)
private def box26831_4_gram1_left : Option (Grid 12) := box26831_4_gram1_leftRows.map Grid.ofRows
private theorem box26831_4_gram1_left_eq : splitChild? row26831Orientation.signs box26831_4_gram0_left 0 0 6 8 (-111770001300544) false = box26831_4_gram1_left := by decide +kernel

private def box26831_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram0_left 0 0 6 8 (-111770001300544) true).map Grid.toRows)
private def box26831_4_gram1_right : Option (Grid 12) := box26831_4_gram1_rightRows.map Grid.ofRows
private theorem box26831_4_gram1_right_eq : splitChild? row26831Orientation.signs box26831_4_gram0_left 0 0 6 8 (-111770001300544) true = box26831_4_gram1_right := by decide +kernel

private theorem box26831_4_gram2_run : box26831_4_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_4_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_4_gram1_left

private def box26831_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram1_left 0 0 1 6 (64837470614226) false).map Grid.toRows)
private def box26831_4_gram2_left : Option (Grid 12) := box26831_4_gram2_leftRows.map Grid.ofRows
private theorem box26831_4_gram2_left_eq : splitChild? row26831Orientation.signs box26831_4_gram1_left 0 0 1 6 (64837470614226) false = box26831_4_gram2_left := by decide +kernel

private def box26831_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram1_left 0 0 1 6 (64837470614226) true).map Grid.toRows)
private def box26831_4_gram2_right : Option (Grid 12) := box26831_4_gram2_rightRows.map Grid.ofRows
private theorem box26831_4_gram2_right_eq : splitChild? row26831Orientation.signs box26831_4_gram1_left 0 0 1 6 (64837470614226) true = box26831_4_gram2_right := by decide +kernel

private def box26831_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram2_left.bind (run row26831Orientation.signs 11 0xb162b132b261218082b6b29696b36380b16560816351))).map Grid.toRows)
private def box26831_4_gram3_run0 : Option (Grid 12) := box26831_4_gram3_run0Rows.map Grid.ofRows
private theorem box26831_4_gram3_run0_eq : (box26831_4_gram2_left.bind (run row26831Orientation.signs 11 0xb162b132b261218082b6b29696b36380b16560816351)) = box26831_4_gram3_run0 := by decide +kernel

private theorem box26831_4_gram3_run : box26831_4_gram2_left.bind (run row26831Orientation.signs 11 0xb162b132b261218082b6b29696b36380b16560816351) = box26831_4_gram3_run0 :=
  box26831_4_gram3_run0_eq

def box26831_4_gram3 : Tree 12 := .close 11 0xb162b132b261218082b6b29696b36380b16560816351
private theorem box26831_4_gram3_checked : box26831_4_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_4_gram3_run (by decide +kernel)

private def box26831_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram2_right.bind (run row26831Orientation.signs 1 0x5261))).map Grid.toRows)
private def box26831_4_gram4_run0 : Option (Grid 12) := box26831_4_gram4_run0Rows.map Grid.ofRows
private theorem box26831_4_gram4_run0_eq : (box26831_4_gram2_right.bind (run row26831Orientation.signs 1 0x5261)) = box26831_4_gram4_run0 := by decide +kernel

private theorem box26831_4_gram4_run : box26831_4_gram2_right.bind (run row26831Orientation.signs 1 0x5261) = box26831_4_gram4_run0 :=
  box26831_4_gram4_run0_eq

private def box26831_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram4_run0 0 0 6 8 (-158702531986861) false).map Grid.toRows)
private def box26831_4_gram4_left : Option (Grid 12) := box26831_4_gram4_leftRows.map Grid.ofRows
private theorem box26831_4_gram4_left_eq : splitChild? row26831Orientation.signs box26831_4_gram4_run0 0 0 6 8 (-158702531986861) false = box26831_4_gram4_left := by decide +kernel

private def box26831_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram4_run0 0 0 6 8 (-158702531986861) true).map Grid.toRows)
private def box26831_4_gram4_right : Option (Grid 12) := box26831_4_gram4_rightRows.map Grid.ofRows
private theorem box26831_4_gram4_right_eq : splitChild? row26831Orientation.signs box26831_4_gram4_run0 0 0 6 8 (-158702531986861) true = box26831_4_gram4_right := by decide +kernel

private def box26831_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram4_left.bind (run row26831Orientation.signs 9 0xb281b2618261218061b882b6b165b253b586))).map Grid.toRows)
private def box26831_4_gram5_run0 : Option (Grid 12) := box26831_4_gram5_run0Rows.map Grid.ofRows
private theorem box26831_4_gram5_run0_eq : (box26831_4_gram4_left.bind (run row26831Orientation.signs 9 0xb281b2618261218061b882b6b165b253b586)) = box26831_4_gram5_run0 := by decide +kernel

private theorem box26831_4_gram5_run : box26831_4_gram4_left.bind (run row26831Orientation.signs 9 0xb281b2618261218061b882b6b165b253b586) = box26831_4_gram5_run0 :=
  box26831_4_gram5_run0_eq

def box26831_4_gram5 : Tree 12 := .close 9 0xb281b2618261218061b882b6b165b253b586
private theorem box26831_4_gram5_checked : box26831_4_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_4_gram5_run (by decide +kernel)

private def box26831_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram4_right.bind (run row26831Orientation.signs 7 0x6431648063806180861064b86081))).map Grid.toRows)
private def box26831_4_gram6_run0 : Option (Grid 12) := box26831_4_gram6_run0Rows.map Grid.ofRows
private theorem box26831_4_gram6_run0_eq : (box26831_4_gram4_right.bind (run row26831Orientation.signs 7 0x6431648063806180861064b86081)) = box26831_4_gram6_run0 := by decide +kernel

private theorem box26831_4_gram6_run : box26831_4_gram4_right.bind (run row26831Orientation.signs 7 0x6431648063806180861064b86081) = box26831_4_gram6_run0 :=
  box26831_4_gram6_run0_eq

def box26831_4_gram6 : Tree 12 := .close 7 0x6431648063806180861064b86081
private theorem box26831_4_gram6_checked : box26831_4_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_4_gram6_run (by decide +kernel)

def box26831_4_gram4 : Tree 12 := .split 1 0x5261 6 8 (-158702531986861) box26831_4_gram5 box26831_4_gram6
private theorem box26831_4_gram4_checked : box26831_4_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_4_gram4_run box26831_4_gram4_left_eq box26831_4_gram4_right_eq box26831_4_gram5_checked box26831_4_gram6_checked

def box26831_4_gram2 : Tree 12 := .split 0 0x0 1 6 (64837470614226) box26831_4_gram3 box26831_4_gram4
private theorem box26831_4_gram2_checked : box26831_4_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_4_gram2_run box26831_4_gram2_left_eq box26831_4_gram2_right_eq box26831_4_gram3_checked box26831_4_gram4_checked

private def box26831_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram1_right.bind (run row26831Orientation.signs 6 0x836163516380618061206081))).map Grid.toRows)
private def box26831_4_gram7_run0 : Option (Grid 12) := box26831_4_gram7_run0Rows.map Grid.ofRows
private theorem box26831_4_gram7_run0_eq : (box26831_4_gram1_right.bind (run row26831Orientation.signs 6 0x836163516380618061206081)) = box26831_4_gram7_run0 := by decide +kernel

private theorem box26831_4_gram7_run : box26831_4_gram1_right.bind (run row26831Orientation.signs 6 0x836163516380618061206081) = box26831_4_gram7_run0 :=
  box26831_4_gram7_run0_eq

def box26831_4_gram7 : Tree 12 := .close 6 0x836163516380618061206081
private theorem box26831_4_gram7_checked : box26831_4_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_4_gram7_run (by decide +kernel)

def box26831_4_gram1 : Tree 12 := .split 0 0x0 6 8 (-111770001300544) box26831_4_gram2 box26831_4_gram7
private theorem box26831_4_gram1_checked : box26831_4_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_4_gram1_run box26831_4_gram1_left_eq box26831_4_gram1_right_eq box26831_4_gram2_checked box26831_4_gram7_checked

private def box26831_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram0_right.bind (run row26831Orientation.signs 4 0x6051504154a1a165))).map Grid.toRows)
private def box26831_4_gram8_run0 : Option (Grid 12) := box26831_4_gram8_run0Rows.map Grid.ofRows
private theorem box26831_4_gram8_run0_eq : (box26831_4_gram0_right.bind (run row26831Orientation.signs 4 0x6051504154a1a165)) = box26831_4_gram8_run0 := by decide +kernel

private theorem box26831_4_gram8_run : box26831_4_gram0_right.bind (run row26831Orientation.signs 4 0x6051504154a1a165) = box26831_4_gram8_run0 :=
  box26831_4_gram8_run0_eq

private def box26831_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram8_run0 0 0 6 8 (-111770001300544) false).map Grid.toRows)
private def box26831_4_gram8_left : Option (Grid 12) := box26831_4_gram8_leftRows.map Grid.ofRows
private theorem box26831_4_gram8_left_eq : splitChild? row26831Orientation.signs box26831_4_gram8_run0 0 0 6 8 (-111770001300544) false = box26831_4_gram8_left := by decide +kernel

private def box26831_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram8_run0 0 0 6 8 (-111770001300544) true).map Grid.toRows)
private def box26831_4_gram8_right : Option (Grid 12) := box26831_4_gram8_rightRows.map Grid.ofRows
private theorem box26831_4_gram8_right_eq : splitChild? row26831Orientation.signs box26831_4_gram8_run0 0 0 6 8 (-111770001300544) true = box26831_4_gram8_right := by decide +kernel

private theorem box26831_4_gram9_run : box26831_4_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_4_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_4_gram8_left

private def box26831_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram8_left 0 0 1 6 (158702531986860) false).map Grid.toRows)
private def box26831_4_gram9_left : Option (Grid 12) := box26831_4_gram9_leftRows.map Grid.ofRows
private theorem box26831_4_gram9_left_eq : splitChild? row26831Orientation.signs box26831_4_gram8_left 0 0 1 6 (158702531986860) false = box26831_4_gram9_left := by decide +kernel

private def box26831_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram8_left 0 0 1 6 (158702531986860) true).map Grid.toRows)
private def box26831_4_gram9_right : Option (Grid 12) := box26831_4_gram9_rightRows.map Grid.ofRows
private theorem box26831_4_gram9_right_eq : splitChild? row26831Orientation.signs box26831_4_gram8_left 0 0 1 6 (158702531986860) true = box26831_4_gram9_right := by decide +kernel

private def box26831_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616451))).map Grid.toRows)
private def box26831_4_gram10_run0 : Option (Grid 12) := box26831_4_gram10_run0Rows.map Grid.ofRows
private theorem box26831_4_gram10_run0_eq : (box26831_4_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616451)) = box26831_4_gram10_run0 := by decide +kernel

private theorem box26831_4_gram10_run : box26831_4_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616451) = box26831_4_gram10_run0 :=
  box26831_4_gram10_run0_eq

private def box26831_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram10_run0 0 0 6 8 (-158702531986861) false).map Grid.toRows)
private def box26831_4_gram10_left : Option (Grid 12) := box26831_4_gram10_leftRows.map Grid.ofRows
private theorem box26831_4_gram10_left_eq : splitChild? row26831Orientation.signs box26831_4_gram10_run0 0 0 6 8 (-158702531986861) false = box26831_4_gram10_left := by decide +kernel

private def box26831_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram10_run0 0 0 6 8 (-158702531986861) true).map Grid.toRows)
private def box26831_4_gram10_right : Option (Grid 12) := box26831_4_gram10_rightRows.map Grid.ofRows
private theorem box26831_4_gram10_right_eq : splitChild? row26831Orientation.signs box26831_4_gram10_run0 0 0 6 8 (-158702531986861) true = box26831_4_gram10_right := by decide +kernel

private def box26831_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram10_left.bind (run row26831Orientation.signs 14 0x40b8b453b06254a1b28182616021218082b6b165a165b253a6b8b586))).map Grid.toRows)
private def box26831_4_gram11_run0 : Option (Grid 12) := box26831_4_gram11_run0Rows.map Grid.ofRows
private theorem box26831_4_gram11_run0_eq : (box26831_4_gram10_left.bind (run row26831Orientation.signs 14 0x40b8b453b06254a1b28182616021218082b6b165a165b253a6b8b586)) = box26831_4_gram11_run0 := by decide +kernel

private theorem box26831_4_gram11_run : box26831_4_gram10_left.bind (run row26831Orientation.signs 14 0x40b8b453b06254a1b28182616021218082b6b165a165b253a6b8b586) = box26831_4_gram11_run0 :=
  box26831_4_gram11_run0_eq

def box26831_4_gram11 : Tree 12 := .close 14 0x40b8b453b06254a1b28182616021218082b6b165a165b253a6b8b586
private theorem box26831_4_gram11_checked : box26831_4_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_4_gram11_run (by decide +kernel)

private def box26831_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram10_right.bind (run row26831Orientation.signs 14 0x81648643614364816381634164806380618086106410631064b86081))).map Grid.toRows)
private def box26831_4_gram12_run0 : Option (Grid 12) := box26831_4_gram12_run0Rows.map Grid.ofRows
private theorem box26831_4_gram12_run0_eq : (box26831_4_gram10_right.bind (run row26831Orientation.signs 14 0x81648643614364816381634164806380618086106410631064b86081)) = box26831_4_gram12_run0 := by decide +kernel

private theorem box26831_4_gram12_run : box26831_4_gram10_right.bind (run row26831Orientation.signs 14 0x81648643614364816381634164806380618086106410631064b86081) = box26831_4_gram12_run0 :=
  box26831_4_gram12_run0_eq

def box26831_4_gram12 : Tree 12 := .close 14 0x81648643614364816381634164806380618086106410631064b86081
private theorem box26831_4_gram12_checked : box26831_4_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_4_gram12_run (by decide +kernel)

def box26831_4_gram10 : Tree 12 := .split 4 0x8510526150616451 6 8 (-158702531986861) box26831_4_gram11 box26831_4_gram12
private theorem box26831_4_gram10_checked : box26831_4_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_4_gram10_run box26831_4_gram10_left_eq box26831_4_gram10_right_eq box26831_4_gram11_checked box26831_4_gram12_checked

private def box26831_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram9_right.bind (run row26831Orientation.signs 8 0xb586851063106051504154a1a1655061))).map Grid.toRows)
private def box26831_4_gram13_run0 : Option (Grid 12) := box26831_4_gram13_run0Rows.map Grid.ofRows
private theorem box26831_4_gram13_run0_eq : (box26831_4_gram9_right.bind (run row26831Orientation.signs 8 0xb586851063106051504154a1a1655061)) = box26831_4_gram13_run0 := by decide +kernel

private theorem box26831_4_gram13_run : box26831_4_gram9_right.bind (run row26831Orientation.signs 8 0xb586851063106051504154a1a1655061) = box26831_4_gram13_run0 :=
  box26831_4_gram13_run0_eq

private def box26831_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram13_run0 0 0 6 8 (-158702531986861) false).map Grid.toRows)
private def box26831_4_gram13_left : Option (Grid 12) := box26831_4_gram13_leftRows.map Grid.ofRows
private theorem box26831_4_gram13_left_eq : splitChild? row26831Orientation.signs box26831_4_gram13_run0 0 0 6 8 (-158702531986861) false = box26831_4_gram13_left := by decide +kernel

private def box26831_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_4_gram13_run0 0 0 6 8 (-158702531986861) true).map Grid.toRows)
private def box26831_4_gram13_right : Option (Grid 12) := box26831_4_gram13_rightRows.map Grid.ofRows
private theorem box26831_4_gram13_right_eq : splitChild? row26831Orientation.signs box26831_4_gram13_run0 0 0 6 8 (-158702531986861) true = box26831_4_gram13_right := by decide +kernel

private def box26831_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram13_left.bind (run row26831Orientation.signs 15 0x8261218082b6b25352a18261218082b6b296a16596b3b563a68182616380))).map Grid.toRows)
private def box26831_4_gram14_run0 : Option (Grid 12) := box26831_4_gram14_run0Rows.map Grid.ofRows
private theorem box26831_4_gram14_run0_eq : (box26831_4_gram13_left.bind (run row26831Orientation.signs 15 0x8261218082b6b25352a18261218082b6b296a16596b3b563a68182616380)) = box26831_4_gram14_run0 := by decide +kernel

private theorem box26831_4_gram14_run : box26831_4_gram13_left.bind (run row26831Orientation.signs 15 0x8261218082b6b25352a18261218082b6b296a16596b3b563a68182616380) = box26831_4_gram14_run0 :=
  box26831_4_gram14_run0_eq

def box26831_4_gram14 : Tree 12 := .close 15 0x8261218082b6b25352a18261218082b6b296a16596b3b563a68182616380
private theorem box26831_4_gram14_checked : box26831_4_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box26831_4_gram14_run (by decide +kernel)

private def box26831_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram13_right.bind (run row26831Orientation.signs 12 0x602121808250521082b6b25382615261218082b6b253b586))).map Grid.toRows)
private def box26831_4_gram15_run0 : Option (Grid 12) := box26831_4_gram15_run0Rows.map Grid.ofRows
private theorem box26831_4_gram15_run0_eq : (box26831_4_gram13_right.bind (run row26831Orientation.signs 12 0x602121808250521082b6b25382615261218082b6b253b586)) = box26831_4_gram15_run0 := by decide +kernel

private theorem box26831_4_gram15_run : box26831_4_gram13_right.bind (run row26831Orientation.signs 12 0x602121808250521082b6b25382615261218082b6b253b586) = box26831_4_gram15_run0 :=
  box26831_4_gram15_run0_eq

def box26831_4_gram15 : Tree 12 := .close 12 0x602121808250521082b6b25382615261218082b6b253b586
private theorem box26831_4_gram15_checked : box26831_4_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_4_gram15_run (by decide +kernel)

def box26831_4_gram13 : Tree 12 := .split 8 0xb586851063106051504154a1a1655061 6 8 (-158702531986861) box26831_4_gram14 box26831_4_gram15
private theorem box26831_4_gram13_checked : box26831_4_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box26831_4_gram13_run box26831_4_gram13_left_eq box26831_4_gram13_right_eq box26831_4_gram14_checked box26831_4_gram15_checked

def box26831_4_gram9 : Tree 12 := .split 0 0x0 1 6 (158702531986860) box26831_4_gram10 box26831_4_gram13
private theorem box26831_4_gram9_checked : box26831_4_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_4_gram9_run box26831_4_gram9_left_eq box26831_4_gram9_right_eq box26831_4_gram10_checked box26831_4_gram13_checked

private def box26831_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_4_gram8_right.bind (run row26831Orientation.signs 14 0x60416480618086106481608160516180605161806051618060516180))).map Grid.toRows)
private def box26831_4_gram16_run0 : Option (Grid 12) := box26831_4_gram16_run0Rows.map Grid.ofRows
private theorem box26831_4_gram16_run0_eq : (box26831_4_gram8_right.bind (run row26831Orientation.signs 14 0x60416480618086106481608160516180605161806051618060516180)) = box26831_4_gram16_run0 := by decide +kernel

private theorem box26831_4_gram16_run : box26831_4_gram8_right.bind (run row26831Orientation.signs 14 0x60416480618086106481608160516180605161806051618060516180) = box26831_4_gram16_run0 :=
  box26831_4_gram16_run0_eq

def box26831_4_gram16 : Tree 12 := .close 14 0x60416480618086106481608160516180605161806051618060516180
private theorem box26831_4_gram16_checked : box26831_4_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box26831_4_gram16_run (by decide +kernel)

def box26831_4_gram8 : Tree 12 := .split 4 0x6051504154a1a165 6 8 (-111770001300544) box26831_4_gram9 box26831_4_gram16
private theorem box26831_4_gram8_checked : box26831_4_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_4_gram8_run box26831_4_gram8_left_eq box26831_4_gram8_right_eq box26831_4_gram9_checked box26831_4_gram16_checked

def box26831_4_gram0 : Tree 12 := .split 13 0x82303210213032102130851032105041b493b183804354a18041 1 6 (111770001300543) box26831_4_gram1 box26831_4_gram8
private theorem box26831_4_gram0_checked : box26831_4_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_4_start = true :=
  Tree.checkToFrom_split_eq box26831_4_gram0_run box26831_4_gram0_left_eq box26831_4_gram0_right_eq box26831_4_gram1_checked box26831_4_gram8_checked

def box26831_4 : CoherenceTree 12 := .box box26831_4_gram0

theorem box26831_4_checked : box26831_4.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26831_4_gram0)
    box26831_4_start_eq box26831_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
