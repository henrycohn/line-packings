module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26831_7_start : Option (Grid 12) := box26831_7_startRows.map Grid.ofRows
private theorem box26831_7_start_eq : (some (angleStart row26831Pattern row26831Cuts (206373934487043, 206743370393976))) = box26831_7_start := by decide +kernel

private def box26831_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_start.bind (run row26831Orientation.signs 16 0x3210823021303210213085103210504154a1a081a184b493b183b08380438041))).map Grid.toRows)
private def box26831_7_gram0_run0 : Option (Grid 12) := box26831_7_gram0_run0Rows.map Grid.ofRows
private theorem box26831_7_gram0_run0_eq : (box26831_7_start.bind (run row26831Orientation.signs 16 0x3210823021303210213085103210504154a1a081a184b493b183b08380438041)) = box26831_7_gram0_run0 := by decide +kernel

private theorem box26831_7_gram0_run : box26831_7_start.bind (run row26831Orientation.signs 16 0x3210823021303210213085103210504154a1a081a184b493b183b08380438041) = box26831_7_gram0_run0 :=
  box26831_7_gram0_run0_eq

private def box26831_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram0_run0 0 0 1 6 (113944985933378) false).map Grid.toRows)
private def box26831_7_gram0_left : Option (Grid 12) := box26831_7_gram0_leftRows.map Grid.ofRows
private theorem box26831_7_gram0_left_eq : splitChild? row26831Orientation.signs box26831_7_gram0_run0 0 0 1 6 (113944985933378) false = box26831_7_gram0_left := by decide +kernel

private def box26831_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram0_run0 0 0 1 6 (113944985933378) true).map Grid.toRows)
private def box26831_7_gram0_right : Option (Grid 12) := box26831_7_gram0_rightRows.map Grid.ofRows
private theorem box26831_7_gram0_right_eq : splitChild? row26831Orientation.signs box26831_7_gram0_run0 0 0 1 6 (113944985933378) true = box26831_7_gram0_right := by decide +kernel

private theorem box26831_7_gram1_run : box26831_7_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_7_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_7_gram0_left

private def box26831_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram0_left 0 0 6 8 (-113944985933378) false).map Grid.toRows)
private def box26831_7_gram1_left : Option (Grid 12) := box26831_7_gram1_leftRows.map Grid.ofRows
private theorem box26831_7_gram1_left_eq : splitChild? row26831Orientation.signs box26831_7_gram0_left 0 0 6 8 (-113944985933378) false = box26831_7_gram1_left := by decide +kernel

private def box26831_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram0_left 0 0 6 8 (-113944985933378) true).map Grid.toRows)
private def box26831_7_gram1_right : Option (Grid 12) := box26831_7_gram1_rightRows.map Grid.ofRows
private theorem box26831_7_gram1_right_eq : splitChild? row26831Orientation.signs box26831_7_gram0_left 0 0 6 8 (-113944985933378) true = box26831_7_gram1_right := by decide +kernel

private theorem box26831_7_gram2_run : box26831_7_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_7_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_7_gram1_left

private def box26831_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram1_left 0 0 1 6 (67545793703079) false).map Grid.toRows)
private def box26831_7_gram2_left : Option (Grid 12) := box26831_7_gram2_leftRows.map Grid.ofRows
private theorem box26831_7_gram2_left_eq : splitChild? row26831Orientation.signs box26831_7_gram1_left 0 0 1 6 (67545793703079) false = box26831_7_gram2_left := by decide +kernel

private def box26831_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram1_left 0 0 1 6 (67545793703079) true).map Grid.toRows)
private def box26831_7_gram2_right : Option (Grid 12) := box26831_7_gram2_rightRows.map Grid.ofRows
private theorem box26831_7_gram2_right_eq : splitChild? row26831Orientation.signs box26831_7_gram1_left 0 0 1 6 (67545793703079) true = box26831_7_gram2_right := by decide +kernel

private def box26831_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram2_left.bind (run row26831Orientation.signs 9 0x61b8b162218082b6b29696b3638060816351))).map Grid.toRows)
private def box26831_7_gram3_run0 : Option (Grid 12) := box26831_7_gram3_run0Rows.map Grid.ofRows
private theorem box26831_7_gram3_run0_eq : (box26831_7_gram2_left.bind (run row26831Orientation.signs 9 0x61b8b162218082b6b29696b3638060816351)) = box26831_7_gram3_run0 := by decide +kernel

private theorem box26831_7_gram3_run : box26831_7_gram2_left.bind (run row26831Orientation.signs 9 0x61b8b162218082b6b29696b3638060816351) = box26831_7_gram3_run0 :=
  box26831_7_gram3_run0_eq

def box26831_7_gram3 : Tree 12 := .close 9 0x61b8b162218082b6b29696b3638060816351
private theorem box26831_7_gram3_checked : box26831_7_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_7_gram3_run (by decide +kernel)

private theorem box26831_7_gram4_run : box26831_7_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_7_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_7_gram2_right

private def box26831_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram2_right 0 0 6 8 (-160344178163677) false).map Grid.toRows)
private def box26831_7_gram4_left : Option (Grid 12) := box26831_7_gram4_leftRows.map Grid.ofRows
private theorem box26831_7_gram4_left_eq : splitChild? row26831Orientation.signs box26831_7_gram2_right 0 0 6 8 (-160344178163677) false = box26831_7_gram4_left := by decide +kernel

private def box26831_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram2_right 0 0 6 8 (-160344178163677) true).map Grid.toRows)
private def box26831_7_gram4_right : Option (Grid 12) := box26831_7_gram4_rightRows.map Grid.ofRows
private theorem box26831_7_gram4_right_eq : splitChild? row26831Orientation.signs box26831_7_gram2_right 0 0 6 8 (-160344178163677) true = box26831_7_gram4_right := by decide +kernel

private def box26831_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram4_left.bind (run row26831Orientation.signs 14 0x10b3b162b062b281608182616021218082b6b253526161b8b165b586))).map Grid.toRows)
private def box26831_7_gram5_run0 : Option (Grid 12) := box26831_7_gram5_run0Rows.map Grid.ofRows
private theorem box26831_7_gram5_run0_eq : (box26831_7_gram4_left.bind (run row26831Orientation.signs 14 0x10b3b162b062b281608182616021218082b6b253526161b8b165b586)) = box26831_7_gram5_run0 := by decide +kernel

private theorem box26831_7_gram5_run : box26831_7_gram4_left.bind (run row26831Orientation.signs 14 0x10b3b162b062b281608182616021218082b6b253526161b8b165b586) = box26831_7_gram5_run0 :=
  box26831_7_gram5_run0_eq

def box26831_7_gram5 : Tree 12 := .close 14 0x10b3b162b062b281608182616021218082b6b253526161b8b165b586
private theorem box26831_7_gram5_checked : box26831_7_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_7_gram5_run (by decide +kernel)

private def box26831_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram4_right.bind (run row26831Orientation.signs 10 0x1063614360816341643163806180631064b86081))).map Grid.toRows)
private def box26831_7_gram6_run0 : Option (Grid 12) := box26831_7_gram6_run0Rows.map Grid.ofRows
private theorem box26831_7_gram6_run0_eq : (box26831_7_gram4_right.bind (run row26831Orientation.signs 10 0x1063614360816341643163806180631064b86081)) = box26831_7_gram6_run0 := by decide +kernel

private theorem box26831_7_gram6_run : box26831_7_gram4_right.bind (run row26831Orientation.signs 10 0x1063614360816341643163806180631064b86081) = box26831_7_gram6_run0 :=
  box26831_7_gram6_run0_eq

def box26831_7_gram6 : Tree 12 := .close 10 0x1063614360816341643163806180631064b86081
private theorem box26831_7_gram6_checked : box26831_7_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_7_gram6_run (by decide +kernel)

def box26831_7_gram4 : Tree 12 := .split 0 0x0 6 8 (-160344178163677) box26831_7_gram5 box26831_7_gram6
private theorem box26831_7_gram4_checked : box26831_7_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_7_gram4_run box26831_7_gram4_left_eq box26831_7_gram4_right_eq box26831_7_gram5_checked box26831_7_gram6_checked

def box26831_7_gram2 : Tree 12 := .split 0 0x0 1 6 (67545793703079) box26831_7_gram3 box26831_7_gram4
private theorem box26831_7_gram2_checked : box26831_7_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_7_gram2_run box26831_7_gram2_left_eq box26831_7_gram2_right_eq box26831_7_gram3_checked box26831_7_gram4_checked

private def box26831_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_7_gram7_run0 : Option (Grid 12) := box26831_7_gram7_run0Rows.map Grid.ofRows
private theorem box26831_7_gram7_run0_eq : (box26831_7_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_7_gram7_run0 := by decide +kernel

private theorem box26831_7_gram7_run : box26831_7_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_7_gram7_run0 :=
  box26831_7_gram7_run0_eq

def box26831_7_gram7 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_7_gram7_checked : box26831_7_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_7_gram7_run (by decide +kernel)

def box26831_7_gram1 : Tree 12 := .split 0 0x0 6 8 (-113944985933378) box26831_7_gram2 box26831_7_gram7
private theorem box26831_7_gram1_checked : box26831_7_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_7_gram1_run box26831_7_gram1_left_eq box26831_7_gram1_right_eq box26831_7_gram2_checked box26831_7_gram7_checked

private theorem box26831_7_gram8_run : box26831_7_gram0_right.bind (run row26831Orientation.signs 0 0x0) = box26831_7_gram0_right :=
  run_from_zero row26831Orientation.signs 0 box26831_7_gram0_right

private def box26831_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram0_right 0 0 6 8 (-113944985933378) false).map Grid.toRows)
private def box26831_7_gram8_left : Option (Grid 12) := box26831_7_gram8_leftRows.map Grid.ofRows
private theorem box26831_7_gram8_left_eq : splitChild? row26831Orientation.signs box26831_7_gram0_right 0 0 6 8 (-113944985933378) false = box26831_7_gram8_left := by decide +kernel

private def box26831_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram0_right 0 0 6 8 (-113944985933378) true).map Grid.toRows)
private def box26831_7_gram8_right : Option (Grid 12) := box26831_7_gram8_rightRows.map Grid.ofRows
private theorem box26831_7_gram8_right_eq : splitChild? row26831Orientation.signs box26831_7_gram0_right 0 0 6 8 (-113944985933378) true = box26831_7_gram8_right := by decide +kernel

private theorem box26831_7_gram9_run : box26831_7_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_7_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_7_gram8_left

private def box26831_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram8_left 0 0 1 6 (160344178163677) false).map Grid.toRows)
private def box26831_7_gram9_left : Option (Grid 12) := box26831_7_gram9_leftRows.map Grid.ofRows
private theorem box26831_7_gram9_left_eq : splitChild? row26831Orientation.signs box26831_7_gram8_left 0 0 1 6 (160344178163677) false = box26831_7_gram9_left := by decide +kernel

private def box26831_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram8_left 0 0 1 6 (160344178163677) true).map Grid.toRows)
private def box26831_7_gram9_right : Option (Grid 12) := box26831_7_gram9_rightRows.map Grid.ofRows
private theorem box26831_7_gram9_right_eq : splitChild? row26831Orientation.signs box26831_7_gram8_left 0 0 1 6 (160344178163677) true = box26831_7_gram9_right := by decide +kernel

private def box26831_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051))).map Grid.toRows)
private def box26831_7_gram10_run0 : Option (Grid 12) := box26831_7_gram10_run0Rows.map Grid.ofRows
private theorem box26831_7_gram10_run0_eq : (box26831_7_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051)) = box26831_7_gram10_run0 := by decide +kernel

private theorem box26831_7_gram10_run : box26831_7_gram9_left.bind (run row26831Orientation.signs 4 0x8510526150616051) = box26831_7_gram10_run0 :=
  box26831_7_gram10_run0_eq

private def box26831_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram10_run0 0 0 6 8 (-160344178163677) false).map Grid.toRows)
private def box26831_7_gram10_left : Option (Grid 12) := box26831_7_gram10_leftRows.map Grid.ofRows
private theorem box26831_7_gram10_left_eq : splitChild? row26831Orientation.signs box26831_7_gram10_run0 0 0 6 8 (-160344178163677) false = box26831_7_gram10_left := by decide +kernel

private def box26831_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram10_run0 0 0 6 8 (-160344178163677) true).map Grid.toRows)
private def box26831_7_gram10_right : Option (Grid 12) := box26831_7_gram10_rightRows.map Grid.ofRows
private theorem box26831_7_gram10_right_eq : splitChild? row26831Orientation.signs box26831_7_gram10_run0 0 0 6 8 (-160344178163677) true = box26831_7_gram10_right := by decide +kernel

private def box26831_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram10_left.bind (run row26831Orientation.signs 20 0x31b0b180b165b084b563b453b06254a1b281826163216021218082b6b165a165b253a6b8b5866381))).map Grid.toRows)
private def box26831_7_gram11_run0 : Option (Grid 12) := box26831_7_gram11_run0Rows.map Grid.ofRows
private theorem box26831_7_gram11_run0_eq : (box26831_7_gram10_left.bind (run row26831Orientation.signs 20 0x31b0b180b165b084b563b453b06254a1b281826163216021218082b6b165a165b253a6b8b5866381)) = box26831_7_gram11_run0 := by decide +kernel

private theorem box26831_7_gram11_run : box26831_7_gram10_left.bind (run row26831Orientation.signs 20 0x31b0b180b165b084b563b453b06254a1b281826163216021218082b6b165a165b253a6b8b5866381) = box26831_7_gram11_run0 :=
  box26831_7_gram11_run0_eq

def box26831_7_gram11 : Tree 12 := .close 20 0x31b0b180b165b084b563b453b06254a1b281826163216021218082b6b165a165b253a6b8b5866381
private theorem box26831_7_gram11_checked : box26831_7_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_7_gram11_run (by decide +kernel)

private def box26831_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram10_right.bind (run row26831Orientation.signs 16 0xb521528021808230321082b6b165b563b25352615061618021606310b5866081))).map Grid.toRows)
private def box26831_7_gram12_run0 : Option (Grid 12) := box26831_7_gram12_run0Rows.map Grid.ofRows
private theorem box26831_7_gram12_run0_eq : (box26831_7_gram10_right.bind (run row26831Orientation.signs 16 0xb521528021808230321082b6b165b563b25352615061618021606310b5866081)) = box26831_7_gram12_run0 := by decide +kernel

private theorem box26831_7_gram12_run : box26831_7_gram10_right.bind (run row26831Orientation.signs 16 0xb521528021808230321082b6b165b563b25352615061618021606310b5866081) = box26831_7_gram12_run0 :=
  box26831_7_gram12_run0_eq

def box26831_7_gram12 : Tree 12 := .close 16 0xb521528021808230321082b6b165b563b25352615061618021606310b5866081
private theorem box26831_7_gram12_checked : box26831_7_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_7_gram12_run (by decide +kernel)

def box26831_7_gram10 : Tree 12 := .split 4 0x8510526150616051 6 8 (-160344178163677) box26831_7_gram11 box26831_7_gram12
private theorem box26831_7_gram10_checked : box26831_7_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_7_gram10_run box26831_7_gram10_left_eq box26831_7_gram10_right_eq box26831_7_gram11_checked box26831_7_gram12_checked

private def box26831_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram9_right.bind (run row26831Orientation.signs 26 0xb58654a1a165a64085106410a0516480a16560515041a64054a1a051a165a640a051648064106051504154a1a165a68150616051))).map Grid.toRows)
private def box26831_7_gram13_run0 : Option (Grid 12) := box26831_7_gram13_run0Rows.map Grid.ofRows
private theorem box26831_7_gram13_run0_eq : (box26831_7_gram9_right.bind (run row26831Orientation.signs 26 0xb58654a1a165a64085106410a0516480a16560515041a64054a1a051a165a640a051648064106051504154a1a165a68150616051)) = box26831_7_gram13_run0 := by decide +kernel

private theorem box26831_7_gram13_run : box26831_7_gram9_right.bind (run row26831Orientation.signs 26 0xb58654a1a165a64085106410a0516480a16560515041a64054a1a051a165a640a051648064106051504154a1a165a68150616051) = box26831_7_gram13_run0 :=
  box26831_7_gram13_run0_eq

private def box26831_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram13_run0 0 0 6 8 (-160344178163677) false).map Grid.toRows)
private def box26831_7_gram13_left : Option (Grid 12) := box26831_7_gram13_leftRows.map Grid.ofRows
private theorem box26831_7_gram13_left_eq : splitChild? row26831Orientation.signs box26831_7_gram13_run0 0 0 6 8 (-160344178163677) false = box26831_7_gram13_left := by decide +kernel

private def box26831_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram13_run0 0 0 6 8 (-160344178163677) true).map Grid.toRows)
private def box26831_7_gram13_right : Option (Grid 12) := box26831_7_gram13_rightRows.map Grid.ofRows
private theorem box26831_7_gram13_right_eq : splitChild? row26831Orientation.signs box26831_7_gram13_run0 0 0 6 8 (-160344178163677) true = box26831_7_gram13_right := by decide +kernel

private def box26831_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram13_left.bind (run row26831Orientation.signs 16 0x8261218082b6b25382615261218082b6b29661a596b3b563a681826163806310))).map Grid.toRows)
private def box26831_7_gram14_run0 : Option (Grid 12) := box26831_7_gram14_run0Rows.map Grid.ofRows
private theorem box26831_7_gram14_run0_eq : (box26831_7_gram13_left.bind (run row26831Orientation.signs 16 0x8261218082b6b25382615261218082b6b29661a596b3b563a681826163806310)) = box26831_7_gram14_run0 := by decide +kernel

private theorem box26831_7_gram14_run : box26831_7_gram13_left.bind (run row26831Orientation.signs 16 0x8261218082b6b25382615261218082b6b29661a596b3b563a681826163806310) = box26831_7_gram14_run0 :=
  box26831_7_gram14_run0_eq

def box26831_7_gram14 : Tree 12 := .close 16 0x8261218082b6b25382615261218082b6b29661a596b3b563a681826163806310
private theorem box26831_7_gram14_checked : box26831_7_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box26831_7_gram14_run (by decide +kernel)

private def box26831_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram13_right.bind (run row26831Orientation.signs 26 0xb062b2505210b084b563b453b253b06254a15261632163803280218082b6b586a165b2535260a6408510b5866481a05160515041))).map Grid.toRows)
private def box26831_7_gram15_run0 : Option (Grid 12) := box26831_7_gram15_run0Rows.map Grid.ofRows
private theorem box26831_7_gram15_run0_eq : (box26831_7_gram13_right.bind (run row26831Orientation.signs 26 0xb062b2505210b084b563b453b253b06254a15261632163803280218082b6b586a165b2535260a6408510b5866481a05160515041)) = box26831_7_gram15_run0 := by decide +kernel

private theorem box26831_7_gram15_run : box26831_7_gram13_right.bind (run row26831Orientation.signs 26 0xb062b2505210b084b563b453b253b06254a15261632163803280218082b6b586a165b2535260a6408510b5866481a05160515041) = box26831_7_gram15_run0 :=
  box26831_7_gram15_run0_eq

def box26831_7_gram15 : Tree 12 := .close 26 0xb062b2505210b084b563b453b253b06254a15261632163803280218082b6b586a165b2535260a6408510b5866481a05160515041
private theorem box26831_7_gram15_checked : box26831_7_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_7_gram15_run (by decide +kernel)

def box26831_7_gram13 : Tree 12 := .split 26 0xb58654a1a165a64085106410a0516480a16560515041a64054a1a051a165a640a051648064106051504154a1a165a68150616051 6 8 (-160344178163677) box26831_7_gram14 box26831_7_gram15
private theorem box26831_7_gram13_checked : box26831_7_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box26831_7_gram13_run box26831_7_gram13_left_eq box26831_7_gram13_right_eq box26831_7_gram14_checked box26831_7_gram15_checked

def box26831_7_gram9 : Tree 12 := .split 0 0x0 1 6 (160344178163677) box26831_7_gram10 box26831_7_gram13
private theorem box26831_7_gram9_checked : box26831_7_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_7_gram9_run box26831_7_gram9_left_eq box26831_7_gram9_right_eq box26831_7_gram10_checked box26831_7_gram13_checked

private def box26831_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram8_right.bind (run row26831Orientation.signs 22 0x64816180605161806051618060515041618054a160516180a165605161806051618060516180605161806051))).map Grid.toRows)
private def box26831_7_gram16_run0 : Option (Grid 12) := box26831_7_gram16_run0Rows.map Grid.ofRows
private theorem box26831_7_gram16_run0_eq : (box26831_7_gram8_right.bind (run row26831Orientation.signs 22 0x64816180605161806051618060515041618054a160516180a165605161806051618060516180605161806051)) = box26831_7_gram16_run0 := by decide +kernel

private theorem box26831_7_gram16_run : box26831_7_gram8_right.bind (run row26831Orientation.signs 22 0x64816180605161806051618060515041618054a160516180a165605161806051618060516180605161806051) = box26831_7_gram16_run0 :=
  box26831_7_gram16_run0_eq

private def box26831_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram16_run0 0 0 6 8 (-70017701487210) false).map Grid.toRows)
private def box26831_7_gram16_left : Option (Grid 12) := box26831_7_gram16_leftRows.map Grid.ofRows
private theorem box26831_7_gram16_left_eq : splitChild? row26831Orientation.signs box26831_7_gram16_run0 0 0 6 8 (-70017701487210) false = box26831_7_gram16_left := by decide +kernel

private def box26831_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_7_gram16_run0 0 0 6 8 (-70017701487210) true).map Grid.toRows)
private def box26831_7_gram16_right : Option (Grid 12) := box26831_7_gram16_rightRows.map Grid.ofRows
private theorem box26831_7_gram16_right_eq : splitChild? row26831Orientation.signs box26831_7_gram16_run0 0 0 6 8 (-70017701487210) true = box26831_7_gram16_right := by decide +kernel

private def box26831_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram16_left.bind (run row26831Orientation.signs 23 0x862082b6b2536021218082308620321082b6b58652a4b26442316480218082304210321060516180218082b66051))).map Grid.toRows)
private def box26831_7_gram17_run0 : Option (Grid 12) := box26831_7_gram17_run0Rows.map Grid.ofRows
private theorem box26831_7_gram17_run0_eq : (box26831_7_gram16_left.bind (run row26831Orientation.signs 23 0x862082b6b2536021218082308620321082b6b58652a4b26442316480218082304210321060516180218082b66051)) = box26831_7_gram17_run0 := by decide +kernel

private theorem box26831_7_gram17_run : box26831_7_gram16_left.bind (run row26831Orientation.signs 23 0x862082b6b2536021218082308620321082b6b58652a4b26442316480218082304210321060516180218082b66051) = box26831_7_gram17_run0 :=
  box26831_7_gram17_run0_eq

def box26831_7_gram17 : Tree 12 := .close 23 0x862082b6b2536021218082308620321082b6b58652a4b26442316480218082304210321060516180218082b66051
private theorem box26831_7_gram17_checked : box26831_7_gram17.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box26831_7_gram17_run (by decide +kernel)

private def box26831_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_7_gram16_right.bind (run row26831Orientation.signs 2 0x80616180))).map Grid.toRows)
private def box26831_7_gram18_run0 : Option (Grid 12) := box26831_7_gram18_run0Rows.map Grid.ofRows
private theorem box26831_7_gram18_run0_eq : (box26831_7_gram16_right.bind (run row26831Orientation.signs 2 0x80616180)) = box26831_7_gram18_run0 := by decide +kernel

private theorem box26831_7_gram18_run : box26831_7_gram16_right.bind (run row26831Orientation.signs 2 0x80616180) = box26831_7_gram18_run0 :=
  box26831_7_gram18_run0_eq

def box26831_7_gram18 : Tree 12 := .close 2 0x80616180
private theorem box26831_7_gram18_checked : box26831_7_gram18.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box26831_7_gram18_run (by decide +kernel)

def box26831_7_gram16 : Tree 12 := .split 22 0x64816180605161806051618060515041618054a160516180a165605161806051618060516180605161806051 6 8 (-70017701487210) box26831_7_gram17 box26831_7_gram18
private theorem box26831_7_gram16_checked : box26831_7_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box26831_7_gram16_run box26831_7_gram16_left_eq box26831_7_gram16_right_eq box26831_7_gram17_checked box26831_7_gram18_checked

def box26831_7_gram8 : Tree 12 := .split 0 0x0 6 8 (-113944985933378) box26831_7_gram9 box26831_7_gram16
private theorem box26831_7_gram8_checked : box26831_7_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_7_gram8_run box26831_7_gram8_left_eq box26831_7_gram8_right_eq box26831_7_gram9_checked box26831_7_gram16_checked

def box26831_7_gram0 : Tree 12 := .split 16 0x3210823021303210213085103210504154a1a081a184b493b183b08380438041 1 6 (113944985933378) box26831_7_gram1 box26831_7_gram8
private theorem box26831_7_gram0_checked : box26831_7_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_7_start = true :=
  Tree.checkToFrom_split_eq box26831_7_gram0_run box26831_7_gram0_left_eq box26831_7_gram0_right_eq box26831_7_gram1_checked box26831_7_gram8_checked

def box26831_7 : CoherenceTree 12 := .box box26831_7_gram0

theorem box26831_7_checked : box26831_7.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26831_7_gram0)
    box26831_7_start_eq box26831_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
