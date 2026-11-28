module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26831_6_start : Option (Grid 12) := box26831_6_startRows.map Grid.ofRows
private theorem box26831_6_start_eq : (some (angleStart row26831Pattern row26831Cuts (206004498580110, 206373934487043))) = box26831_6_start := by decide +kernel

private def box26831_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_start.bind (run row26831Orientation.signs 22 0x321082302130321021308510321050412130321054a19140a184908498b3b493b183b08390438043a0818041))).map Grid.toRows)
private def box26831_6_gram0_run0 : Option (Grid 12) := box26831_6_gram0_run0Rows.map Grid.ofRows
private theorem box26831_6_gram0_run0_eq : (box26831_6_start.bind (run row26831Orientation.signs 22 0x321082302130321021308510321050412130321054a19140a184908498b3b493b183b08390438043a0818041)) = box26831_6_gram0_run0 := by decide +kernel

private theorem box26831_6_gram0_run : box26831_6_start.bind (run row26831Orientation.signs 22 0x321082302130321021308510321050412130321054a19140a184908498b3b493b183b08390438043a0818041) = box26831_6_gram0_run0 :=
  box26831_6_gram0_run0_eq

private def box26831_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram0_run0 0 0 1 6 (113219021286510) false).map Grid.toRows)
private def box26831_6_gram0_left : Option (Grid 12) := box26831_6_gram0_leftRows.map Grid.ofRows
private theorem box26831_6_gram0_left_eq : splitChild? row26831Orientation.signs box26831_6_gram0_run0 0 0 1 6 (113219021286510) false = box26831_6_gram0_left := by decide +kernel

private def box26831_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram0_run0 0 0 1 6 (113219021286510) true).map Grid.toRows)
private def box26831_6_gram0_right : Option (Grid 12) := box26831_6_gram0_rightRows.map Grid.ofRows
private theorem box26831_6_gram0_right_eq : splitChild? row26831Orientation.signs box26831_6_gram0_run0 0 0 1 6 (113219021286510) true = box26831_6_gram0_right := by decide +kernel

private theorem box26831_6_gram1_run : box26831_6_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_6_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_6_gram0_left

private def box26831_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram0_left 0 0 6 8 (-113219021286511) false).map Grid.toRows)
private def box26831_6_gram1_left : Option (Grid 12) := box26831_6_gram1_leftRows.map Grid.ofRows
private theorem box26831_6_gram1_left_eq : splitChild? row26831Orientation.signs box26831_6_gram0_left 0 0 6 8 (-113219021286511) false = box26831_6_gram1_left := by decide +kernel

private def box26831_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram0_left 0 0 6 8 (-113219021286511) true).map Grid.toRows)
private def box26831_6_gram1_right : Option (Grid 12) := box26831_6_gram1_rightRows.map Grid.ofRows
private theorem box26831_6_gram1_right_eq : splitChild? row26831Orientation.signs box26831_6_gram0_left 0 0 6 8 (-113219021286511) true = box26831_6_gram1_right := by decide +kernel

private theorem box26831_6_gram2_run : box26831_6_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_6_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_6_gram1_left

private def box26831_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram1_left 0 0 1 6 (66641564686244) false).map Grid.toRows)
private def box26831_6_gram2_left : Option (Grid 12) := box26831_6_gram2_leftRows.map Grid.ofRows
private theorem box26831_6_gram2_left_eq : splitChild? row26831Orientation.signs box26831_6_gram1_left 0 0 1 6 (66641564686244) false = box26831_6_gram2_left := by decide +kernel

private def box26831_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram1_left 0 0 1 6 (66641564686244) true).map Grid.toRows)
private def box26831_6_gram2_right : Option (Grid 12) := box26831_6_gram2_rightRows.map Grid.ofRows
private theorem box26831_6_gram2_right_eq : splitChild? row26831Orientation.signs box26831_6_gram1_left 0 0 1 6 (66641564686244) true = box26831_6_gram2_right := by decide +kernel

private def box26831_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram2_left.bind (run row26831Orientation.signs 11 0x21b6b296b1629261218082b6b29696b3638060816351))).map Grid.toRows)
private def box26831_6_gram3_run0 : Option (Grid 12) := box26831_6_gram3_run0Rows.map Grid.ofRows
private theorem box26831_6_gram3_run0_eq : (box26831_6_gram2_left.bind (run row26831Orientation.signs 11 0x21b6b296b1629261218082b6b29696b3638060816351)) = box26831_6_gram3_run0 := by decide +kernel

private theorem box26831_6_gram3_run : box26831_6_gram2_left.bind (run row26831Orientation.signs 11 0x21b6b296b1629261218082b6b29696b3638060816351) = box26831_6_gram3_run0 :=
  box26831_6_gram3_run0_eq

def box26831_6_gram3 : Tree 12 := .close 11 0x21b6b296b1629261218082b6b29696b3638060816351
private theorem box26831_6_gram3_checked : box26831_6_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_6_gram3_run (by decide +kernel)

private def box26831_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram2_right.bind (run row26831Orientation.signs 1 0x5261))).map Grid.toRows)
private def box26831_6_gram4_run0 : Option (Grid 12) := box26831_6_gram4_run0Rows.map Grid.ofRows
private theorem box26831_6_gram4_run0_eq : (box26831_6_gram2_right.bind (run row26831Orientation.signs 1 0x5261)) = box26831_6_gram4_run0 := by decide +kernel

private theorem box26831_6_gram4_run : box26831_6_gram2_right.bind (run row26831Orientation.signs 1 0x5261) = box26831_6_gram4_run0 :=
  box26831_6_gram4_run0_eq

private def box26831_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram4_run0 0 0 6 8 (-159796477886777) false).map Grid.toRows)
private def box26831_6_gram4_left : Option (Grid 12) := box26831_6_gram4_leftRows.map Grid.ofRows
private theorem box26831_6_gram4_left_eq : splitChild? row26831Orientation.signs box26831_6_gram4_run0 0 0 6 8 (-159796477886777) false = box26831_6_gram4_left := by decide +kernel

private def box26831_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram4_run0 0 0 6 8 (-159796477886777) true).map Grid.toRows)
private def box26831_6_gram4_right : Option (Grid 12) := box26831_6_gram4_rightRows.map Grid.ofRows
private theorem box26831_6_gram4_right_eq : splitChild? row26831Orientation.signs box26831_6_gram4_run0 0 0 6 8 (-159796477886777) true = box26831_6_gram4_right := by decide +kernel

private def box26831_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram4_left.bind (run row26831Orientation.signs 8 0x21b6b2535261218082b6b165b253b586))).map Grid.toRows)
private def box26831_6_gram5_run0 : Option (Grid 12) := box26831_6_gram5_run0Rows.map Grid.ofRows
private theorem box26831_6_gram5_run0_eq : (box26831_6_gram4_left.bind (run row26831Orientation.signs 8 0x21b6b2535261218082b6b165b253b586)) = box26831_6_gram5_run0 := by decide +kernel

private theorem box26831_6_gram5_run : box26831_6_gram4_left.bind (run row26831Orientation.signs 8 0x21b6b2535261218082b6b165b253b586) = box26831_6_gram5_run0 :=
  box26831_6_gram5_run0_eq

def box26831_6_gram5 : Tree 12 := .close 8 0x21b6b2535261218082b6b165b253b586
private theorem box26831_6_gram5_checked : box26831_6_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_6_gram5_run (by decide +kernel)

private def box26831_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram4_right.bind (run row26831Orientation.signs 7 0x8641643163806180861064b86081))).map Grid.toRows)
private def box26831_6_gram6_run0 : Option (Grid 12) := box26831_6_gram6_run0Rows.map Grid.ofRows
private theorem box26831_6_gram6_run0_eq : (box26831_6_gram4_right.bind (run row26831Orientation.signs 7 0x8641643163806180861064b86081)) = box26831_6_gram6_run0 := by decide +kernel

private theorem box26831_6_gram6_run : box26831_6_gram4_right.bind (run row26831Orientation.signs 7 0x8641643163806180861064b86081) = box26831_6_gram6_run0 :=
  box26831_6_gram6_run0_eq

def box26831_6_gram6 : Tree 12 := .close 7 0x8641643163806180861064b86081
private theorem box26831_6_gram6_checked : box26831_6_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_6_gram6_run (by decide +kernel)

def box26831_6_gram4 : Tree 12 := .split 1 0x5261 6 8 (-159796477886777) box26831_6_gram5 box26831_6_gram6
private theorem box26831_6_gram4_checked : box26831_6_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_6_gram4_run box26831_6_gram4_left_eq box26831_6_gram4_right_eq box26831_6_gram5_checked box26831_6_gram6_checked

def box26831_6_gram2 : Tree 12 := .split 0 0x0 1 6 (66641564686244) box26831_6_gram3 box26831_6_gram4
private theorem box26831_6_gram2_checked : box26831_6_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_6_gram2_run box26831_6_gram2_left_eq box26831_6_gram2_right_eq box26831_6_gram3_checked box26831_6_gram4_checked

private def box26831_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_6_gram7_run0 : Option (Grid 12) := box26831_6_gram7_run0Rows.map Grid.ofRows
private theorem box26831_6_gram7_run0_eq : (box26831_6_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_6_gram7_run0 := by decide +kernel

private theorem box26831_6_gram7_run : box26831_6_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_6_gram7_run0 :=
  box26831_6_gram7_run0_eq

def box26831_6_gram7 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_6_gram7_checked : box26831_6_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_6_gram7_run (by decide +kernel)

def box26831_6_gram1 : Tree 12 := .split 0 0x0 6 8 (-113219021286511) box26831_6_gram2 box26831_6_gram7
private theorem box26831_6_gram1_checked : box26831_6_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_6_gram1_run box26831_6_gram1_left_eq box26831_6_gram1_right_eq box26831_6_gram2_checked box26831_6_gram7_checked

private def box26831_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram0_right.bind (run row26831Orientation.signs 1 0x6051))).map Grid.toRows)
private def box26831_6_gram8_run0 : Option (Grid 12) := box26831_6_gram8_run0Rows.map Grid.ofRows
private theorem box26831_6_gram8_run0_eq : (box26831_6_gram0_right.bind (run row26831Orientation.signs 1 0x6051)) = box26831_6_gram8_run0 := by decide +kernel

private theorem box26831_6_gram8_run : box26831_6_gram0_right.bind (run row26831Orientation.signs 1 0x6051) = box26831_6_gram8_run0 :=
  box26831_6_gram8_run0_eq

private def box26831_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram8_run0 0 0 6 8 (-113219021286511) false).map Grid.toRows)
private def box26831_6_gram8_left : Option (Grid 12) := box26831_6_gram8_leftRows.map Grid.ofRows
private theorem box26831_6_gram8_left_eq : splitChild? row26831Orientation.signs box26831_6_gram8_run0 0 0 6 8 (-113219021286511) false = box26831_6_gram8_left := by decide +kernel

private def box26831_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram8_run0 0 0 6 8 (-113219021286511) true).map Grid.toRows)
private def box26831_6_gram8_right : Option (Grid 12) := box26831_6_gram8_rightRows.map Grid.ofRows
private theorem box26831_6_gram8_right_eq : splitChild? row26831Orientation.signs box26831_6_gram8_run0 0 0 6 8 (-113219021286511) true = box26831_6_gram8_right := by decide +kernel

private theorem box26831_6_gram9_run : box26831_6_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_6_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_6_gram8_left

private def box26831_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram8_left 0 0 1 6 (159796477886776) false).map Grid.toRows)
private def box26831_6_gram9_left : Option (Grid 12) := box26831_6_gram9_leftRows.map Grid.ofRows
private theorem box26831_6_gram9_left_eq : splitChild? row26831Orientation.signs box26831_6_gram8_left 0 0 1 6 (159796477886776) false = box26831_6_gram9_left := by decide +kernel

private def box26831_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram8_left 0 0 1 6 (159796477886776) true).map Grid.toRows)
private def box26831_6_gram9_right : Option (Grid 12) := box26831_6_gram9_rightRows.map Grid.ofRows
private theorem box26831_6_gram9_right_eq : splitChild? row26831Orientation.signs box26831_6_gram8_left 0 0 1 6 (159796477886776) true = box26831_6_gram9_right := by decide +kernel

private def box26831_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram9_left.bind (run row26831Orientation.signs 3 0x851052615061))).map Grid.toRows)
private def box26831_6_gram10_run0 : Option (Grid 12) := box26831_6_gram10_run0Rows.map Grid.ofRows
private theorem box26831_6_gram10_run0_eq : (box26831_6_gram9_left.bind (run row26831Orientation.signs 3 0x851052615061)) = box26831_6_gram10_run0 := by decide +kernel

private theorem box26831_6_gram10_run : box26831_6_gram9_left.bind (run row26831Orientation.signs 3 0x851052615061) = box26831_6_gram10_run0 :=
  box26831_6_gram10_run0_eq

private def box26831_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram10_run0 0 0 6 8 (-159796477886777) false).map Grid.toRows)
private def box26831_6_gram10_left : Option (Grid 12) := box26831_6_gram10_leftRows.map Grid.ofRows
private theorem box26831_6_gram10_left_eq : splitChild? row26831Orientation.signs box26831_6_gram10_run0 0 0 6 8 (-159796477886777) false = box26831_6_gram10_left := by decide +kernel

private def box26831_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram10_run0 0 0 6 8 (-159796477886777) true).map Grid.toRows)
private def box26831_6_gram10_right : Option (Grid 12) := box26831_6_gram10_rightRows.map Grid.ofRows
private theorem box26831_6_gram10_right_eq : splitChild? row26831Orientation.signs box26831_6_gram10_run0 0 0 6 8 (-159796477886777) true = box26831_6_gram10_right := by decide +kernel

private def box26831_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram10_left.bind (run row26831Orientation.signs 23 0xb160b130b31060b8b165b084b563b453b06254a1b2818261632160213280218082b6b165a165b253a6b8b5866381))).map Grid.toRows)
private def box26831_6_gram11_run0 : Option (Grid 12) := box26831_6_gram11_run0Rows.map Grid.ofRows
private theorem box26831_6_gram11_run0_eq : (box26831_6_gram10_left.bind (run row26831Orientation.signs 23 0xb160b130b31060b8b165b084b563b453b06254a1b2818261632160213280218082b6b165a165b253a6b8b5866381)) = box26831_6_gram11_run0 := by decide +kernel

private theorem box26831_6_gram11_run : box26831_6_gram10_left.bind (run row26831Orientation.signs 23 0xb160b130b31060b8b165b084b563b453b06254a1b2818261632160213280218082b6b165a165b253a6b8b5866381) = box26831_6_gram11_run0 :=
  box26831_6_gram11_run0_eq

def box26831_6_gram11 : Tree 12 := .close 23 0xb160b130b31060b8b165b084b563b453b06254a1b2818261632160213280218082b6b165a165b253a6b8b5866381
private theorem box26831_6_gram11_checked : box26831_6_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_6_gram11_run (by decide +kernel)

private def box26831_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram10_right.bind (run row26831Orientation.signs 13 0x20b6b084b453b2535481608185615261618021608610b5866081))).map Grid.toRows)
private def box26831_6_gram12_run0 : Option (Grid 12) := box26831_6_gram12_run0Rows.map Grid.ofRows
private theorem box26831_6_gram12_run0_eq : (box26831_6_gram10_right.bind (run row26831Orientation.signs 13 0x20b6b084b453b2535481608185615261618021608610b5866081)) = box26831_6_gram12_run0 := by decide +kernel

private theorem box26831_6_gram12_run : box26831_6_gram10_right.bind (run row26831Orientation.signs 13 0x20b6b084b453b2535481608185615261618021608610b5866081) = box26831_6_gram12_run0 :=
  box26831_6_gram12_run0_eq

def box26831_6_gram12 : Tree 12 := .close 13 0x20b6b084b453b2535481608185615261618021608610b5866081
private theorem box26831_6_gram12_checked : box26831_6_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_6_gram12_run (by decide +kernel)

def box26831_6_gram10 : Tree 12 := .split 3 0x851052615061 6 8 (-159796477886777) box26831_6_gram11 box26831_6_gram12
private theorem box26831_6_gram10_checked : box26831_6_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_6_gram10_run box26831_6_gram10_left_eq box26831_6_gram10_right_eq box26831_6_gram11_checked box26831_6_gram12_checked

private def box26831_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram9_right.bind (run row26831Orientation.signs 25 0xb58654a160515041a16554a1a640a051a1656480a6408510a051a165a640641064516051504154a1a0515410a165a6815061))).map Grid.toRows)
private def box26831_6_gram13_run0 : Option (Grid 12) := box26831_6_gram13_run0Rows.map Grid.ofRows
private theorem box26831_6_gram13_run0_eq : (box26831_6_gram9_right.bind (run row26831Orientation.signs 25 0xb58654a160515041a16554a1a640a051a1656480a6408510a051a165a640641064516051504154a1a0515410a165a6815061)) = box26831_6_gram13_run0 := by decide +kernel

private theorem box26831_6_gram13_run : box26831_6_gram9_right.bind (run row26831Orientation.signs 25 0xb58654a160515041a16554a1a640a051a1656480a6408510a051a165a640641064516051504154a1a0515410a165a6815061) = box26831_6_gram13_run0 :=
  box26831_6_gram13_run0_eq

private def box26831_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram13_run0 0 0 6 8 (-159796477886777) false).map Grid.toRows)
private def box26831_6_gram13_left : Option (Grid 12) := box26831_6_gram13_leftRows.map Grid.ofRows
private theorem box26831_6_gram13_left_eq : splitChild? row26831Orientation.signs box26831_6_gram13_run0 0 0 6 8 (-159796477886777) false = box26831_6_gram13_left := by decide +kernel

private def box26831_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_6_gram13_run0 0 0 6 8 (-159796477886777) true).map Grid.toRows)
private def box26831_6_gram13_right : Option (Grid 12) := box26831_6_gram13_rightRows.map Grid.ofRows
private theorem box26831_6_gram13_right_eq : splitChild? row26831Orientation.signs box26831_6_gram13_run0 0 0 6 8 (-159796477886777) true = box26831_6_gram13_right := by decide +kernel

private def box26831_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram13_left.bind (run row26831Orientation.signs 18 0x8261218082b6b25352a182613280218082b6b29661a5a16596b3b563a681826163806310))).map Grid.toRows)
private def box26831_6_gram14_run0 : Option (Grid 12) := box26831_6_gram14_run0Rows.map Grid.ofRows
private theorem box26831_6_gram14_run0_eq : (box26831_6_gram13_left.bind (run row26831Orientation.signs 18 0x8261218082b6b25352a182613280218082b6b29661a5a16596b3b563a681826163806310)) = box26831_6_gram14_run0 := by decide +kernel

private theorem box26831_6_gram14_run : box26831_6_gram13_left.bind (run row26831Orientation.signs 18 0x8261218082b6b25352a182613280218082b6b29661a5a16596b3b563a681826163806310) = box26831_6_gram14_run0 :=
  box26831_6_gram14_run0_eq

def box26831_6_gram14 : Tree 12 := .close 18 0x8261218082b6b25352a182613280218082b6b29661a5a16596b3b563a681826163806310
private theorem box26831_6_gram14_checked : box26831_6_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box26831_6_gram14_run (by decide +kernel)

private def box26831_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram13_right.bind (run row26831Orientation.signs 22 0x806282618621218082508620521082b6b2538261526160213280218082b6b586b25352608510b58660515041))).map Grid.toRows)
private def box26831_6_gram15_run0 : Option (Grid 12) := box26831_6_gram15_run0Rows.map Grid.ofRows
private theorem box26831_6_gram15_run0_eq : (box26831_6_gram13_right.bind (run row26831Orientation.signs 22 0x806282618621218082508620521082b6b2538261526160213280218082b6b586b25352608510b58660515041)) = box26831_6_gram15_run0 := by decide +kernel

private theorem box26831_6_gram15_run : box26831_6_gram13_right.bind (run row26831Orientation.signs 22 0x806282618621218082508620521082b6b2538261526160213280218082b6b586b25352608510b58660515041) = box26831_6_gram15_run0 :=
  box26831_6_gram15_run0_eq

def box26831_6_gram15 : Tree 12 := .close 22 0x806282618621218082508620521082b6b2538261526160213280218082b6b586b25352608510b58660515041
private theorem box26831_6_gram15_checked : box26831_6_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_6_gram15_run (by decide +kernel)

def box26831_6_gram13 : Tree 12 := .split 25 0xb58654a160515041a16554a1a640a051a1656480a6408510a051a165a640641064516051504154a1a0515410a165a6815061 6 8 (-159796477886777) box26831_6_gram14 box26831_6_gram15
private theorem box26831_6_gram13_checked : box26831_6_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box26831_6_gram13_run box26831_6_gram13_left_eq box26831_6_gram13_right_eq box26831_6_gram14_checked box26831_6_gram15_checked

def box26831_6_gram9 : Tree 12 := .split 0 0x0 1 6 (159796477886776) box26831_6_gram10 box26831_6_gram13
private theorem box26831_6_gram9_checked : box26831_6_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_6_gram9_run box26831_6_gram9_left_eq box26831_6_gram9_right_eq box26831_6_gram10_checked box26831_6_gram13_checked

private def box26831_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_6_gram8_right.bind (run row26831Orientation.signs 25 0x806161806081605161806051618060515041618054a160516180a1656051618060515041618054a160516180a16560516180))).map Grid.toRows)
private def box26831_6_gram16_run0 : Option (Grid 12) := box26831_6_gram16_run0Rows.map Grid.ofRows
private theorem box26831_6_gram16_run0_eq : (box26831_6_gram8_right.bind (run row26831Orientation.signs 25 0x806161806081605161806051618060515041618054a160516180a1656051618060515041618054a160516180a16560516180)) = box26831_6_gram16_run0 := by decide +kernel

private theorem box26831_6_gram16_run : box26831_6_gram8_right.bind (run row26831Orientation.signs 25 0x806161806081605161806051618060515041618054a160516180a1656051618060515041618054a160516180a16560516180) = box26831_6_gram16_run0 :=
  box26831_6_gram16_run0_eq

def box26831_6_gram16 : Tree 12 := .close 25 0x806161806081605161806051618060515041618054a160516180a1656051618060515041618054a160516180a16560516180
private theorem box26831_6_gram16_checked : box26831_6_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box26831_6_gram16_run (by decide +kernel)

def box26831_6_gram8 : Tree 12 := .split 1 0x6051 6 8 (-113219021286511) box26831_6_gram9 box26831_6_gram16
private theorem box26831_6_gram8_checked : box26831_6_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_6_gram8_run box26831_6_gram8_left_eq box26831_6_gram8_right_eq box26831_6_gram9_checked box26831_6_gram16_checked

def box26831_6_gram0 : Tree 12 := .split 22 0x321082302130321021308510321050412130321054a19140a184908498b3b493b183b08390438043a0818041 1 6 (113219021286510) box26831_6_gram1 box26831_6_gram8
private theorem box26831_6_gram0_checked : box26831_6_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_6_start = true :=
  Tree.checkToFrom_split_eq box26831_6_gram0_run box26831_6_gram0_left_eq box26831_6_gram0_right_eq box26831_6_gram1_checked box26831_6_gram8_checked

def box26831_6 : CoherenceTree 12 := .box box26831_6_gram0

theorem box26831_6_checked : box26831_6.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26831_6_gram0)
    box26831_6_start_eq box26831_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
