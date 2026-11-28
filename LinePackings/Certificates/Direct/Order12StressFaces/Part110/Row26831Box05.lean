module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26831_5_start : Option (Grid 12) := box26831_5_startRows.map Grid.ofRows
private theorem box26831_5_start_eq : (some (angleStart row26831Pattern row26831Cuts (205635062673177, 206004498580110))) = box26831_5_start := by decide +kernel

private def box26831_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_start.bind (run row26831Orientation.signs 17 0x8230321021308510321050412130321054a121303210a184b493b183804380412130))).map Grid.toRows)
private def box26831_5_gram0_run0 : Option (Grid 12) := box26831_5_gram0_run0Rows.map Grid.ofRows
private theorem box26831_5_gram0_run0_eq : (box26831_5_start.bind (run row26831Orientation.signs 17 0x8230321021308510321050412130321054a121303210a184b493b183804380412130)) = box26831_5_gram0_run0 := by decide +kernel

private theorem box26831_5_gram0_run : box26831_5_start.bind (run row26831Orientation.signs 17 0x8230321021308510321050412130321054a121303210a184b493b183804380412130) = box26831_5_gram0_run0 :=
  box26831_5_gram0_run0_eq

private def box26831_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram0_run0 0 0 1 6 (112494026408898) false).map Grid.toRows)
private def box26831_5_gram0_left : Option (Grid 12) := box26831_5_gram0_leftRows.map Grid.ofRows
private theorem box26831_5_gram0_left_eq : splitChild? row26831Orientation.signs box26831_5_gram0_run0 0 0 1 6 (112494026408898) false = box26831_5_gram0_left := by decide +kernel

private def box26831_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram0_run0 0 0 1 6 (112494026408898) true).map Grid.toRows)
private def box26831_5_gram0_right : Option (Grid 12) := box26831_5_gram0_rightRows.map Grid.ofRows
private theorem box26831_5_gram0_right_eq : splitChild? row26831Orientation.signs box26831_5_gram0_run0 0 0 1 6 (112494026408898) true = box26831_5_gram0_right := by decide +kernel

private theorem box26831_5_gram1_run : box26831_5_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_5_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_5_gram0_left

private def box26831_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram0_left 0 0 6 8 (-112494026408898) false).map Grid.toRows)
private def box26831_5_gram1_left : Option (Grid 12) := box26831_5_gram1_leftRows.map Grid.ofRows
private theorem box26831_5_gram1_left_eq : splitChild? row26831Orientation.signs box26831_5_gram0_left 0 0 6 8 (-112494026408898) false = box26831_5_gram1_left := by decide +kernel

private def box26831_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram0_left 0 0 6 8 (-112494026408898) true).map Grid.toRows)
private def box26831_5_gram1_right : Option (Grid 12) := box26831_5_gram1_rightRows.map Grid.ofRows
private theorem box26831_5_gram1_right_eq : splitChild? row26831Orientation.signs box26831_5_gram0_left 0 0 6 8 (-112494026408898) true = box26831_5_gram1_right := by decide +kernel

private def box26831_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram1_left.bind (run row26831Orientation.signs 1 0x64b8))).map Grid.toRows)
private def box26831_5_gram2_run0 : Option (Grid 12) := box26831_5_gram2_run0Rows.map Grid.ofRows
private theorem box26831_5_gram2_run0_eq : (box26831_5_gram1_left.bind (run row26831Orientation.signs 1 0x64b8)) = box26831_5_gram2_run0 := by decide +kernel

private theorem box26831_5_gram2_run : box26831_5_gram1_left.bind (run row26831Orientation.signs 1 0x64b8) = box26831_5_gram2_run0 :=
  box26831_5_gram2_run0_eq

private def box26831_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram2_run0 0 0 1 6 (65738790323292) false).map Grid.toRows)
private def box26831_5_gram2_left : Option (Grid 12) := box26831_5_gram2_leftRows.map Grid.ofRows
private theorem box26831_5_gram2_left_eq : splitChild? row26831Orientation.signs box26831_5_gram2_run0 0 0 1 6 (65738790323292) false = box26831_5_gram2_left := by decide +kernel

private def box26831_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram2_run0 0 0 1 6 (65738790323292) true).map Grid.toRows)
private def box26831_5_gram2_right : Option (Grid 12) := box26831_5_gram2_rightRows.map Grid.ofRows
private theorem box26831_5_gram2_right_eq : splitChild? row26831Orientation.signs box26831_5_gram2_run0 0 0 1 6 (65738790323292) true = box26831_5_gram2_right := by decide +kernel

private def box26831_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram2_left.bind (run row26831Orientation.signs 15 0x21b6b29696b3b1629261218082b6b296638496b364316380608164516351))).map Grid.toRows)
private def box26831_5_gram3_run0 : Option (Grid 12) := box26831_5_gram3_run0Rows.map Grid.ofRows
private theorem box26831_5_gram3_run0_eq : (box26831_5_gram2_left.bind (run row26831Orientation.signs 15 0x21b6b29696b3b1629261218082b6b296638496b364316380608164516351)) = box26831_5_gram3_run0 := by decide +kernel

private theorem box26831_5_gram3_run : box26831_5_gram2_left.bind (run row26831Orientation.signs 15 0x21b6b29696b3b1629261218082b6b296638496b364316380608164516351) = box26831_5_gram3_run0 :=
  box26831_5_gram3_run0_eq

def box26831_5_gram3 : Tree 12 := .close 15 0x21b6b29696b3b1629261218082b6b296638496b364316380608164516351
private theorem box26831_5_gram3_checked : box26831_5_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_5_gram3_run (by decide +kernel)

private def box26831_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram2_right.bind (run row26831Orientation.signs 1 0x5261))).map Grid.toRows)
private def box26831_5_gram4_run0 : Option (Grid 12) := box26831_5_gram4_run0Rows.map Grid.ofRows
private theorem box26831_5_gram4_run0_eq : (box26831_5_gram2_right.bind (run row26831Orientation.signs 1 0x5261)) = box26831_5_gram4_run0 := by decide +kernel

private theorem box26831_5_gram4_run : box26831_5_gram2_right.bind (run row26831Orientation.signs 1 0x5261) = box26831_5_gram4_run0 :=
  box26831_5_gram4_run0_eq

private def box26831_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram4_run0 0 0 6 8 (-159249262494504) false).map Grid.toRows)
private def box26831_5_gram4_left : Option (Grid 12) := box26831_5_gram4_leftRows.map Grid.ofRows
private theorem box26831_5_gram4_left_eq : splitChild? row26831Orientation.signs box26831_5_gram4_run0 0 0 6 8 (-159249262494504) false = box26831_5_gram4_left := by decide +kernel

private def box26831_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram4_run0 0 0 6 8 (-159249262494504) true).map Grid.toRows)
private def box26831_5_gram4_right : Option (Grid 12) := box26831_5_gram4_rightRows.map Grid.ofRows
private theorem box26831_5_gram4_right_eq : splitChild? row26831Orientation.signs box26831_5_gram4_run0 0 0 6 8 (-159249262494504) true = box26831_5_gram4_right := by decide +kernel

private def box26831_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram4_left.bind (run row26831Orientation.signs 9 0x82b1b2618261218061b882b6b165b253b586))).map Grid.toRows)
private def box26831_5_gram5_run0 : Option (Grid 12) := box26831_5_gram5_run0Rows.map Grid.ofRows
private theorem box26831_5_gram5_run0_eq : (box26831_5_gram4_left.bind (run row26831Orientation.signs 9 0x82b1b2618261218061b882b6b165b253b586)) = box26831_5_gram5_run0 := by decide +kernel

private theorem box26831_5_gram5_run : box26831_5_gram4_left.bind (run row26831Orientation.signs 9 0x82b1b2618261218061b882b6b165b253b586) = box26831_5_gram5_run0 :=
  box26831_5_gram5_run0_eq

def box26831_5_gram5 : Tree 12 := .close 9 0x82b1b2618261218061b882b6b165b253b586
private theorem box26831_5_gram5_checked : box26831_5_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_5_gram5_run (by decide +kernel)

private def box26831_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram4_right.bind (run row26831Orientation.signs 7 0x6341643163806180631064b86081))).map Grid.toRows)
private def box26831_5_gram6_run0 : Option (Grid 12) := box26831_5_gram6_run0Rows.map Grid.ofRows
private theorem box26831_5_gram6_run0_eq : (box26831_5_gram4_right.bind (run row26831Orientation.signs 7 0x6341643163806180631064b86081)) = box26831_5_gram6_run0 := by decide +kernel

private theorem box26831_5_gram6_run : box26831_5_gram4_right.bind (run row26831Orientation.signs 7 0x6341643163806180631064b86081) = box26831_5_gram6_run0 :=
  box26831_5_gram6_run0_eq

def box26831_5_gram6 : Tree 12 := .close 7 0x6341643163806180631064b86081
private theorem box26831_5_gram6_checked : box26831_5_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_5_gram6_run (by decide +kernel)

def box26831_5_gram4 : Tree 12 := .split 1 0x5261 6 8 (-159249262494504) box26831_5_gram5 box26831_5_gram6
private theorem box26831_5_gram4_checked : box26831_5_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_5_gram4_run box26831_5_gram4_left_eq box26831_5_gram4_right_eq box26831_5_gram5_checked box26831_5_gram6_checked

def box26831_5_gram2 : Tree 12 := .split 1 0x64b8 1 6 (65738790323292) box26831_5_gram3 box26831_5_gram4
private theorem box26831_5_gram2_checked : box26831_5_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_5_gram2_run box26831_5_gram2_left_eq box26831_5_gram2_right_eq box26831_5_gram3_checked box26831_5_gram4_checked

private def box26831_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_5_gram7_run0 : Option (Grid 12) := box26831_5_gram7_run0Rows.map Grid.ofRows
private theorem box26831_5_gram7_run0_eq : (box26831_5_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_5_gram7_run0 := by decide +kernel

private theorem box26831_5_gram7_run : box26831_5_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_5_gram7_run0 :=
  box26831_5_gram7_run0_eq

def box26831_5_gram7 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_5_gram7_checked : box26831_5_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_5_gram7_run (by decide +kernel)

def box26831_5_gram1 : Tree 12 := .split 0 0x0 6 8 (-112494026408898) box26831_5_gram2 box26831_5_gram7
private theorem box26831_5_gram1_checked : box26831_5_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_5_gram1_run box26831_5_gram1_left_eq box26831_5_gram1_right_eq box26831_5_gram2_checked box26831_5_gram7_checked

private def box26831_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram0_right.bind (run row26831Orientation.signs 1 0x6051))).map Grid.toRows)
private def box26831_5_gram8_run0 : Option (Grid 12) := box26831_5_gram8_run0Rows.map Grid.ofRows
private theorem box26831_5_gram8_run0_eq : (box26831_5_gram0_right.bind (run row26831Orientation.signs 1 0x6051)) = box26831_5_gram8_run0 := by decide +kernel

private theorem box26831_5_gram8_run : box26831_5_gram0_right.bind (run row26831Orientation.signs 1 0x6051) = box26831_5_gram8_run0 :=
  box26831_5_gram8_run0_eq

private def box26831_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram8_run0 0 0 6 8 (-112494026408898) false).map Grid.toRows)
private def box26831_5_gram8_left : Option (Grid 12) := box26831_5_gram8_leftRows.map Grid.ofRows
private theorem box26831_5_gram8_left_eq : splitChild? row26831Orientation.signs box26831_5_gram8_run0 0 0 6 8 (-112494026408898) false = box26831_5_gram8_left := by decide +kernel

private def box26831_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram8_run0 0 0 6 8 (-112494026408898) true).map Grid.toRows)
private def box26831_5_gram8_right : Option (Grid 12) := box26831_5_gram8_rightRows.map Grid.ofRows
private theorem box26831_5_gram8_right_eq : splitChild? row26831Orientation.signs box26831_5_gram8_run0 0 0 6 8 (-112494026408898) true = box26831_5_gram8_right := by decide +kernel

private theorem box26831_5_gram9_run : box26831_5_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_5_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_5_gram8_left

private def box26831_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram8_left 0 0 1 6 (159249262494504) false).map Grid.toRows)
private def box26831_5_gram9_left : Option (Grid 12) := box26831_5_gram9_leftRows.map Grid.ofRows
private theorem box26831_5_gram9_left_eq : splitChild? row26831Orientation.signs box26831_5_gram8_left 0 0 1 6 (159249262494504) false = box26831_5_gram9_left := by decide +kernel

private def box26831_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram8_left 0 0 1 6 (159249262494504) true).map Grid.toRows)
private def box26831_5_gram9_right : Option (Grid 12) := box26831_5_gram9_rightRows.map Grid.ofRows
private theorem box26831_5_gram9_right_eq : splitChild? row26831Orientation.signs box26831_5_gram8_left 0 0 1 6 (159249262494504) true = box26831_5_gram9_right := by decide +kernel

private def box26831_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616451))).map Grid.toRows)
private def box26831_5_gram10_run0 : Option (Grid 12) := box26831_5_gram10_run0Rows.map Grid.ofRows
private theorem box26831_5_gram10_run0_eq : (box26831_5_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616451)) = box26831_5_gram10_run0 := by decide +kernel

private theorem box26831_5_gram10_run : box26831_5_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616451) = box26831_5_gram10_run0 :=
  box26831_5_gram10_run0_eq

private def box26831_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram10_run0 0 0 6 8 (-159249262494504) false).map Grid.toRows)
private def box26831_5_gram10_left : Option (Grid 12) := box26831_5_gram10_leftRows.map Grid.ofRows
private theorem box26831_5_gram10_left_eq : splitChild? row26831Orientation.signs box26831_5_gram10_run0 0 0 6 8 (-159249262494504) false = box26831_5_gram10_left := by decide +kernel

private def box26831_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram10_run0 0 0 6 8 (-159249262494504) true).map Grid.toRows)
private def box26831_5_gram10_right : Option (Grid 12) := box26831_5_gram10_rightRows.map Grid.ofRows
private theorem box26831_5_gram10_right_eq : splitChild? row26831Orientation.signs box26831_5_gram10_run0 0 0 6 8 (-159249262494504) true = box26831_5_gram10_right := by decide +kernel

private def box26831_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram10_left.bind (run row26831Orientation.signs 16 0xb130b084b453b162b06254a1b28182616021218082b6b165a165b253a6b8b586))).map Grid.toRows)
private def box26831_5_gram11_run0 : Option (Grid 12) := box26831_5_gram11_run0Rows.map Grid.ofRows
private theorem box26831_5_gram11_run0_eq : (box26831_5_gram10_left.bind (run row26831Orientation.signs 16 0xb130b084b453b162b06254a1b28182616021218082b6b165a165b253a6b8b586)) = box26831_5_gram11_run0 := by decide +kernel

private theorem box26831_5_gram11_run : box26831_5_gram10_left.bind (run row26831Orientation.signs 16 0xb130b084b453b162b06254a1b28182616021218082b6b165a165b253a6b8b586) = box26831_5_gram11_run0 :=
  box26831_5_gram11_run0_eq

def box26831_5_gram11 : Tree 12 := .close 16 0xb130b084b453b162b06254a1b28182616021218082b6b165a165b253a6b8b586
private theorem box26831_5_gram11_checked : box26831_5_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_5_gram11_run (by decide +kernel)

private def box26831_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram10_right.bind (run row26831Orientation.signs 9 0x108660846481648061808610641064b86081))).map Grid.toRows)
private def box26831_5_gram12_run0 : Option (Grid 12) := box26831_5_gram12_run0Rows.map Grid.ofRows
private theorem box26831_5_gram12_run0_eq : (box26831_5_gram10_right.bind (run row26831Orientation.signs 9 0x108660846481648061808610641064b86081)) = box26831_5_gram12_run0 := by decide +kernel

private theorem box26831_5_gram12_run : box26831_5_gram10_right.bind (run row26831Orientation.signs 9 0x108660846481648061808610641064b86081) = box26831_5_gram12_run0 :=
  box26831_5_gram12_run0_eq

def box26831_5_gram12 : Tree 12 := .close 9 0x108660846481648061808610641064b86081
private theorem box26831_5_gram12_checked : box26831_5_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_5_gram12_run (by decide +kernel)

def box26831_5_gram10 : Tree 12 := .split 4 0x8510526150616451 6 8 (-159249262494504) box26831_5_gram11 box26831_5_gram12
private theorem box26831_5_gram10_checked : box26831_5_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_5_gram10_run box26831_5_gram10_left_eq box26831_5_gram10_right_eq box26831_5_gram11_checked box26831_5_gram12_checked

private def box26831_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram9_right.bind (run row26831Orientation.signs 8 0xb586851063106051504154a1a1655061))).map Grid.toRows)
private def box26831_5_gram13_run0 : Option (Grid 12) := box26831_5_gram13_run0Rows.map Grid.ofRows
private theorem box26831_5_gram13_run0_eq : (box26831_5_gram9_right.bind (run row26831Orientation.signs 8 0xb586851063106051504154a1a1655061)) = box26831_5_gram13_run0 := by decide +kernel

private theorem box26831_5_gram13_run : box26831_5_gram9_right.bind (run row26831Orientation.signs 8 0xb586851063106051504154a1a1655061) = box26831_5_gram13_run0 :=
  box26831_5_gram13_run0_eq

private def box26831_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram13_run0 0 0 6 8 (-159249262494504) false).map Grid.toRows)
private def box26831_5_gram13_left : Option (Grid 12) := box26831_5_gram13_leftRows.map Grid.ofRows
private theorem box26831_5_gram13_left_eq : splitChild? row26831Orientation.signs box26831_5_gram13_run0 0 0 6 8 (-159249262494504) false = box26831_5_gram13_left := by decide +kernel

private def box26831_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_5_gram13_run0 0 0 6 8 (-159249262494504) true).map Grid.toRows)
private def box26831_5_gram13_right : Option (Grid 12) := box26831_5_gram13_rightRows.map Grid.ofRows
private theorem box26831_5_gram13_right_eq : splitChild? row26831Orientation.signs box26831_5_gram13_run0 0 0 6 8 (-159249262494504) true = box26831_5_gram13_right := by decide +kernel

private def box26831_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram13_left.bind (run row26831Orientation.signs 20 0xb53252a1a28132818261218082b6a165b25352a18261a651218082b6b296a16596b3b563a6816380))).map Grid.toRows)
private def box26831_5_gram14_run0 : Option (Grid 12) := box26831_5_gram14_run0Rows.map Grid.ofRows
private theorem box26831_5_gram14_run0_eq : (box26831_5_gram13_left.bind (run row26831Orientation.signs 20 0xb53252a1a28132818261218082b6a165b25352a18261a651218082b6b296a16596b3b563a6816380)) = box26831_5_gram14_run0 := by decide +kernel

private theorem box26831_5_gram14_run : box26831_5_gram13_left.bind (run row26831Orientation.signs 20 0xb53252a1a28132818261218082b6a165b25352a18261a651218082b6b296a16596b3b563a6816380) = box26831_5_gram14_run0 :=
  box26831_5_gram14_run0_eq

def box26831_5_gram14 : Tree 12 := .close 20 0xb53252a1a28132818261218082b6a165b25352a18261a651218082b6b296a16596b3b563a6816380
private theorem box26831_5_gram14_checked : box26831_5_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box26831_5_gram14_run (by decide +kernel)

private def box26831_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram13_right.bind (run row26831Orientation.signs 16 0x602121808250823085105210321082b6b253526150213280218082b6b253b586))).map Grid.toRows)
private def box26831_5_gram15_run0 : Option (Grid 12) := box26831_5_gram15_run0Rows.map Grid.ofRows
private theorem box26831_5_gram15_run0_eq : (box26831_5_gram13_right.bind (run row26831Orientation.signs 16 0x602121808250823085105210321082b6b253526150213280218082b6b253b586)) = box26831_5_gram15_run0 := by decide +kernel

private theorem box26831_5_gram15_run : box26831_5_gram13_right.bind (run row26831Orientation.signs 16 0x602121808250823085105210321082b6b253526150213280218082b6b253b586) = box26831_5_gram15_run0 :=
  box26831_5_gram15_run0_eq

def box26831_5_gram15 : Tree 12 := .close 16 0x602121808250823085105210321082b6b253526150213280218082b6b253b586
private theorem box26831_5_gram15_checked : box26831_5_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_5_gram15_run (by decide +kernel)

def box26831_5_gram13 : Tree 12 := .split 8 0xb586851063106051504154a1a1655061 6 8 (-159249262494504) box26831_5_gram14 box26831_5_gram15
private theorem box26831_5_gram13_checked : box26831_5_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box26831_5_gram13_run box26831_5_gram13_left_eq box26831_5_gram13_right_eq box26831_5_gram14_checked box26831_5_gram15_checked

def box26831_5_gram9 : Tree 12 := .split 0 0x0 1 6 (159249262494504) box26831_5_gram10 box26831_5_gram13
private theorem box26831_5_gram9_checked : box26831_5_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_5_gram9_run box26831_5_gram9_left_eq box26831_5_gram9_right_eq box26831_5_gram10_checked box26831_5_gram13_checked

private def box26831_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_5_gram8_right.bind (run row26831Orientation.signs 19 0x80616180608160515041618054a160516180a16560515041618054a160516180a16560516180))).map Grid.toRows)
private def box26831_5_gram16_run0 : Option (Grid 12) := box26831_5_gram16_run0Rows.map Grid.ofRows
private theorem box26831_5_gram16_run0_eq : (box26831_5_gram8_right.bind (run row26831Orientation.signs 19 0x80616180608160515041618054a160516180a16560515041618054a160516180a16560516180)) = box26831_5_gram16_run0 := by decide +kernel

private theorem box26831_5_gram16_run : box26831_5_gram8_right.bind (run row26831Orientation.signs 19 0x80616180608160515041618054a160516180a16560515041618054a160516180a16560516180) = box26831_5_gram16_run0 :=
  box26831_5_gram16_run0_eq

def box26831_5_gram16 : Tree 12 := .close 19 0x80616180608160515041618054a160516180a16560515041618054a160516180a16560516180
private theorem box26831_5_gram16_checked : box26831_5_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box26831_5_gram16_run (by decide +kernel)

def box26831_5_gram8 : Tree 12 := .split 1 0x6051 6 8 (-112494026408898) box26831_5_gram9 box26831_5_gram16
private theorem box26831_5_gram8_checked : box26831_5_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_5_gram8_run box26831_5_gram8_left_eq box26831_5_gram8_right_eq box26831_5_gram9_checked box26831_5_gram16_checked

def box26831_5_gram0 : Tree 12 := .split 17 0x8230321021308510321050412130321054a121303210a184b493b183804380412130 1 6 (112494026408898) box26831_5_gram1 box26831_5_gram8
private theorem box26831_5_gram0_checked : box26831_5_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_5_start = true :=
  Tree.checkToFrom_split_eq box26831_5_gram0_run box26831_5_gram0_left_eq box26831_5_gram0_right_eq box26831_5_gram1_checked box26831_5_gram8_checked

def box26831_5 : CoherenceTree 12 := .box box26831_5_gram0

theorem box26831_5_checked : box26831_5.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26831_5_gram0)
    box26831_5_start_eq box26831_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
