module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26831_9_start : Option (Grid 12) := box26831_9_startRows.map Grid.ofRows
private theorem box26831_9_start_eq : (some (angleStart row26831Pattern row26831Cuts (207112806300908, 207482242207841))) = box26831_9_start := by decide +kernel

private def box26831_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_start.bind (run row26831Orientation.signs 18 0x82302130321021308510321050419140213054a1a081a184908498b3b183904380438041))).map Grid.toRows)
private def box26831_9_gram0_run0 : Option (Grid 12) := box26831_9_gram0_run0Rows.map Grid.ofRows
private theorem box26831_9_gram0_run0_eq : (box26831_9_start.bind (run row26831Orientation.signs 18 0x82302130321021308510321050419140213054a1a081a184908498b3b183904380438041)) = box26831_9_gram0_run0 := by decide +kernel

private theorem box26831_9_gram0_run : box26831_9_start.bind (run row26831Orientation.signs 18 0x82302130321021308510321050419140213054a1a081a184908498b3b183904380438041) = box26831_9_gram0_run0 :=
  box26831_9_gram0_run0_eq

private def box26831_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram0_run0 0 0 1 6 (115399824534877) false).map Grid.toRows)
private def box26831_9_gram0_left : Option (Grid 12) := box26831_9_gram0_leftRows.map Grid.ofRows
private theorem box26831_9_gram0_left_eq : splitChild? row26831Orientation.signs box26831_9_gram0_run0 0 0 1 6 (115399824534877) false = box26831_9_gram0_left := by decide +kernel

private def box26831_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram0_run0 0 0 1 6 (115399824534877) true).map Grid.toRows)
private def box26831_9_gram0_right : Option (Grid 12) := box26831_9_gram0_rightRows.map Grid.ofRows
private theorem box26831_9_gram0_right_eq : splitChild? row26831Orientation.signs box26831_9_gram0_run0 0 0 1 6 (115399824534877) true = box26831_9_gram0_right := by decide +kernel

private theorem box26831_9_gram1_run : box26831_9_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_9_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_9_gram0_left

private def box26831_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram0_left 0 0 6 8 (-115399824534878) false).map Grid.toRows)
private def box26831_9_gram1_left : Option (Grid 12) := box26831_9_gram1_leftRows.map Grid.ofRows
private theorem box26831_9_gram1_left_eq : splitChild? row26831Orientation.signs box26831_9_gram0_left 0 0 6 8 (-115399824534878) false = box26831_9_gram1_left := by decide +kernel

private def box26831_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram0_left 0 0 6 8 (-115399824534878) true).map Grid.toRows)
private def box26831_9_gram1_right : Option (Grid 12) := box26831_9_gram1_rightRows.map Grid.ofRows
private theorem box26831_9_gram1_right_eq : splitChild? row26831Orientation.signs box26831_9_gram0_left 0 0 6 8 (-115399824534878) true = box26831_9_gram1_right := by decide +kernel

private theorem box26831_9_gram2_run : box26831_9_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_9_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_9_gram1_left

private def box26831_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram1_left 0 0 1 6 (69358615698395) false).map Grid.toRows)
private def box26831_9_gram2_left : Option (Grid 12) := box26831_9_gram2_leftRows.map Grid.ofRows
private theorem box26831_9_gram2_left_eq : splitChild? row26831Orientation.signs box26831_9_gram1_left 0 0 1 6 (69358615698395) false = box26831_9_gram2_left := by decide +kernel

private def box26831_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram1_left 0 0 1 6 (69358615698395) true).map Grid.toRows)
private def box26831_9_gram2_right : Option (Grid 12) := box26831_9_gram2_rightRows.map Grid.ofRows
private theorem box26831_9_gram2_right_eq : splitChild? row26831Orientation.signs box26831_9_gram1_left 0 0 1 6 (69358615698395) true = box26831_9_gram2_right := by decide +kernel

private def box26831_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram2_left.bind (run row26831Orientation.signs 25 0x21b6b165b253526121808230321061b882b6b296b586b1629261218082308510321082b6b29696b350616380216060816351))).map Grid.toRows)
private def box26831_9_gram3_run0 : Option (Grid 12) := box26831_9_gram3_run0Rows.map Grid.ofRows
private theorem box26831_9_gram3_run0_eq : (box26831_9_gram2_left.bind (run row26831Orientation.signs 25 0x21b6b165b253526121808230321061b882b6b296b586b1629261218082308510321082b6b29696b350616380216060816351)) = box26831_9_gram3_run0 := by decide +kernel

private theorem box26831_9_gram3_run : box26831_9_gram2_left.bind (run row26831Orientation.signs 25 0x21b6b165b253526121808230321061b882b6b296b586b1629261218082308510321082b6b29696b350616380216060816351) = box26831_9_gram3_run0 :=
  box26831_9_gram3_run0_eq

def box26831_9_gram3 : Tree 12 := .close 25 0x21b6b165b253526121808230321061b882b6b296b586b1629261218082308510321082b6b29696b350616380216060816351
private theorem box26831_9_gram3_checked : box26831_9_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_9_gram3_run (by decide +kernel)

private theorem box26831_9_gram4_run : box26831_9_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_9_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_9_gram2_right

private def box26831_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram2_right 0 0 6 8 (-161441033371360) false).map Grid.toRows)
private def box26831_9_gram4_left : Option (Grid 12) := box26831_9_gram4_leftRows.map Grid.ofRows
private theorem box26831_9_gram4_left_eq : splitChild? row26831Orientation.signs box26831_9_gram2_right 0 0 6 8 (-161441033371360) false = box26831_9_gram4_left := by decide +kernel

private def box26831_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram2_right 0 0 6 8 (-161441033371360) true).map Grid.toRows)
private def box26831_9_gram4_right : Option (Grid 12) := box26831_9_gram4_rightRows.map Grid.ofRows
private theorem box26831_9_gram4_right_eq : splitChild? row26831Orientation.signs box26831_9_gram2_right 0 0 6 8 (-161441033371360) true = box26831_9_gram4_right := by decide +kernel

private def box26831_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram4_left.bind (run row26831Orientation.signs 15 0xb162b2818231321082b621b6b2535261218082b6b253526161b8b165b586))).map Grid.toRows)
private def box26831_9_gram5_run0 : Option (Grid 12) := box26831_9_gram5_run0Rows.map Grid.ofRows
private theorem box26831_9_gram5_run0_eq : (box26831_9_gram4_left.bind (run row26831Orientation.signs 15 0xb162b2818231321082b621b6b2535261218082b6b253526161b8b165b586)) = box26831_9_gram5_run0 := by decide +kernel

private theorem box26831_9_gram5_run : box26831_9_gram4_left.bind (run row26831Orientation.signs 15 0xb162b2818231321082b621b6b2535261218082b6b253526161b8b165b586) = box26831_9_gram5_run0 :=
  box26831_9_gram5_run0_eq

def box26831_9_gram5 : Tree 12 := .close 15 0xb162b2818231321082b621b6b2535261218082b6b253526161b8b165b586
private theorem box26831_9_gram5_checked : box26831_9_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box26831_9_gram5_run (by decide +kernel)

private def box26831_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram4_right.bind (run row26831Orientation.signs 7 0xb186b16561808610b58660818561))).map Grid.toRows)
private def box26831_9_gram6_run0 : Option (Grid 12) := box26831_9_gram6_run0Rows.map Grid.ofRows
private theorem box26831_9_gram6_run0_eq : (box26831_9_gram4_right.bind (run row26831Orientation.signs 7 0xb186b16561808610b58660818561)) = box26831_9_gram6_run0 := by decide +kernel

private theorem box26831_9_gram6_run : box26831_9_gram4_right.bind (run row26831Orientation.signs 7 0xb186b16561808610b58660818561) = box26831_9_gram6_run0 :=
  box26831_9_gram6_run0_eq

def box26831_9_gram6 : Tree 12 := .close 7 0xb186b16561808610b58660818561
private theorem box26831_9_gram6_checked : box26831_9_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_9_gram6_run (by decide +kernel)

def box26831_9_gram4 : Tree 12 := .split 0 0x0 6 8 (-161441033371360) box26831_9_gram5 box26831_9_gram6
private theorem box26831_9_gram4_checked : box26831_9_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_9_gram4_run box26831_9_gram4_left_eq box26831_9_gram4_right_eq box26831_9_gram5_checked box26831_9_gram6_checked

def box26831_9_gram2 : Tree 12 := .split 0 0x0 1 6 (69358615698395) box26831_9_gram3 box26831_9_gram4
private theorem box26831_9_gram2_checked : box26831_9_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_9_gram2_run box26831_9_gram2_left_eq box26831_9_gram2_right_eq box26831_9_gram3_checked box26831_9_gram4_checked

private def box26831_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_9_gram7_run0 : Option (Grid 12) := box26831_9_gram7_run0Rows.map Grid.ofRows
private theorem box26831_9_gram7_run0_eq : (box26831_9_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_9_gram7_run0 := by decide +kernel

private theorem box26831_9_gram7_run : box26831_9_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_9_gram7_run0 :=
  box26831_9_gram7_run0_eq

def box26831_9_gram7 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_9_gram7_checked : box26831_9_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_9_gram7_run (by decide +kernel)

def box26831_9_gram1 : Tree 12 := .split 0 0x0 6 8 (-115399824534878) box26831_9_gram2 box26831_9_gram7
private theorem box26831_9_gram1_checked : box26831_9_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_9_gram1_run box26831_9_gram1_left_eq box26831_9_gram1_right_eq box26831_9_gram2_checked box26831_9_gram7_checked

private def box26831_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram0_right.bind (run row26831Orientation.signs 2 0x64516051))).map Grid.toRows)
private def box26831_9_gram8_run0 : Option (Grid 12) := box26831_9_gram8_run0Rows.map Grid.ofRows
private theorem box26831_9_gram8_run0_eq : (box26831_9_gram0_right.bind (run row26831Orientation.signs 2 0x64516051)) = box26831_9_gram8_run0 := by decide +kernel

private theorem box26831_9_gram8_run : box26831_9_gram0_right.bind (run row26831Orientation.signs 2 0x64516051) = box26831_9_gram8_run0 :=
  box26831_9_gram8_run0_eq

private def box26831_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram8_run0 0 0 6 8 (-115399824534878) false).map Grid.toRows)
private def box26831_9_gram8_left : Option (Grid 12) := box26831_9_gram8_leftRows.map Grid.ofRows
private theorem box26831_9_gram8_left_eq : splitChild? row26831Orientation.signs box26831_9_gram8_run0 0 0 6 8 (-115399824534878) false = box26831_9_gram8_left := by decide +kernel

private def box26831_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram8_run0 0 0 6 8 (-115399824534878) true).map Grid.toRows)
private def box26831_9_gram8_right : Option (Grid 12) := box26831_9_gram8_rightRows.map Grid.ofRows
private theorem box26831_9_gram8_right_eq : splitChild? row26831Orientation.signs box26831_9_gram8_run0 0 0 6 8 (-115399824534878) true = box26831_9_gram8_right := by decide +kernel

private theorem box26831_9_gram9_run : box26831_9_gram8_left.bind (run row26831Orientation.signs 0 0x0) = box26831_9_gram8_left :=
  run_from_zero row26831Orientation.signs 0 box26831_9_gram8_left

private def box26831_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram8_left 0 0 1 6 (161441033371359) false).map Grid.toRows)
private def box26831_9_gram9_left : Option (Grid 12) := box26831_9_gram9_leftRows.map Grid.ofRows
private theorem box26831_9_gram9_left_eq : splitChild? row26831Orientation.signs box26831_9_gram8_left 0 0 1 6 (161441033371359) false = box26831_9_gram9_left := by decide +kernel

private def box26831_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram8_left 0 0 1 6 (161441033371359) true).map Grid.toRows)
private def box26831_9_gram9_right : Option (Grid 12) := box26831_9_gram9_rightRows.map Grid.ofRows
private theorem box26831_9_gram9_right_eq : splitChild? row26831Orientation.signs box26831_9_gram8_left 0 0 1 6 (161441033371359) true = box26831_9_gram9_right := by decide +kernel

private def box26831_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram9_left.bind (run row26831Orientation.signs 1 0x5261))).map Grid.toRows)
private def box26831_9_gram10_run0 : Option (Grid 12) := box26831_9_gram10_run0Rows.map Grid.ofRows
private theorem box26831_9_gram10_run0_eq : (box26831_9_gram9_left.bind (run row26831Orientation.signs 1 0x5261)) = box26831_9_gram10_run0 := by decide +kernel

private theorem box26831_9_gram10_run : box26831_9_gram9_left.bind (run row26831Orientation.signs 1 0x5261) = box26831_9_gram10_run0 :=
  box26831_9_gram10_run0_eq

private def box26831_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram10_run0 0 0 6 8 (-161441033371360) false).map Grid.toRows)
private def box26831_9_gram10_left : Option (Grid 12) := box26831_9_gram10_leftRows.map Grid.ofRows
private theorem box26831_9_gram10_left_eq : splitChild? row26831Orientation.signs box26831_9_gram10_run0 0 0 6 8 (-161441033371360) false = box26831_9_gram10_left := by decide +kernel

private def box26831_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram10_run0 0 0 6 8 (-161441033371360) true).map Grid.toRows)
private def box26831_9_gram10_right : Option (Grid 12) := box26831_9_gram10_rightRows.map Grid.ofRows
private theorem box26831_9_gram10_right_eq : splitChild? row26831Orientation.signs box26831_9_gram10_run0 0 0 6 8 (-161441033371360) true = box26831_9_gram10_right := by decide +kernel

private def box26831_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram10_left.bind (run row26831Orientation.signs 18 0xb084b453b062b251b165b5635261632160213280218082b6b25354a1b586a165a6816381))).map Grid.toRows)
private def box26831_9_gram11_run0 : Option (Grid 12) := box26831_9_gram11_run0Rows.map Grid.ofRows
private theorem box26831_9_gram11_run0_eq : (box26831_9_gram10_left.bind (run row26831Orientation.signs 18 0xb084b453b062b251b165b5635261632160213280218082b6b25354a1b586a165a6816381)) = box26831_9_gram11_run0 := by decide +kernel

private theorem box26831_9_gram11_run : box26831_9_gram10_left.bind (run row26831Orientation.signs 18 0xb084b453b062b251b165b5635261632160213280218082b6b25354a1b586a165a6816381) = box26831_9_gram11_run0 :=
  box26831_9_gram11_run0_eq

def box26831_9_gram11 : Tree 12 := .close 18 0xb084b453b062b251b165b5635261632160213280218082b6b25354a1b586a165a6816381
private theorem box26831_9_gram11_checked : box26831_9_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box26831_9_gram11_run (by decide +kernel)

private def box26831_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram10_right.bind (run row26831Orientation.signs 14 0xb084b453b062b251218082b6b165b563b253526121606310b5866081))).map Grid.toRows)
private def box26831_9_gram12_run0 : Option (Grid 12) := box26831_9_gram12_run0Rows.map Grid.ofRows
private theorem box26831_9_gram12_run0_eq : (box26831_9_gram10_right.bind (run row26831Orientation.signs 14 0xb084b453b062b251218082b6b165b563b253526121606310b5866081)) = box26831_9_gram12_run0 := by decide +kernel

private theorem box26831_9_gram12_run : box26831_9_gram10_right.bind (run row26831Orientation.signs 14 0xb084b453b062b251218082b6b165b563b253526121606310b5866081) = box26831_9_gram12_run0 :=
  box26831_9_gram12_run0_eq

def box26831_9_gram12 : Tree 12 := .close 14 0xb084b453b062b251218082b6b165b563b253526121606310b5866081
private theorem box26831_9_gram12_checked : box26831_9_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box26831_9_gram12_run (by decide +kernel)

def box26831_9_gram10 : Tree 12 := .split 1 0x5261 6 8 (-161441033371360) box26831_9_gram11 box26831_9_gram12
private theorem box26831_9_gram10_checked : box26831_9_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box26831_9_gram10_run box26831_9_gram10_left_eq box26831_9_gram10_right_eq box26831_9_gram11_checked box26831_9_gram12_checked

private def box26831_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram9_right.bind (run row26831Orientation.signs 9 0x218082a0b58654a1a0518510a165a6815061))).map Grid.toRows)
private def box26831_9_gram13_run0 : Option (Grid 12) := box26831_9_gram13_run0Rows.map Grid.ofRows
private theorem box26831_9_gram13_run0_eq : (box26831_9_gram9_right.bind (run row26831Orientation.signs 9 0x218082a0b58654a1a0518510a165a6815061)) = box26831_9_gram13_run0 := by decide +kernel

private theorem box26831_9_gram13_run : box26831_9_gram9_right.bind (run row26831Orientation.signs 9 0x218082a0b58654a1a0518510a165a6815061) = box26831_9_gram13_run0 :=
  box26831_9_gram13_run0_eq

private def box26831_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram13_run0 0 0 6 8 (-160772692021725) false).map Grid.toRows)
private def box26831_9_gram13_left : Option (Grid 12) := box26831_9_gram13_leftRows.map Grid.ofRows
private theorem box26831_9_gram13_left_eq : splitChild? row26831Orientation.signs box26831_9_gram13_run0 0 0 6 8 (-160772692021725) false = box26831_9_gram13_left := by decide +kernel

private def box26831_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram13_run0 0 0 6 8 (-160772692021725) true).map Grid.toRows)
private def box26831_9_gram13_right : Option (Grid 12) := box26831_9_gram13_rightRows.map Grid.ofRows
private theorem box26831_9_gram13_right_eq : splitChild? row26831Orientation.signs box26831_9_gram13_run0 0 0 6 8 (-160772692021725) true = box26831_9_gram13_right := by decide +kernel

private def box26831_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram13_left.bind (run row26831Orientation.signs 11 0x8261218082b6b253826152613280218061a5a6818261))).map Grid.toRows)
private def box26831_9_gram14_run0 : Option (Grid 12) := box26831_9_gram14_run0Rows.map Grid.ofRows
private theorem box26831_9_gram14_run0_eq : (box26831_9_gram13_left.bind (run row26831Orientation.signs 11 0x8261218082b6b253826152613280218061a5a6818261)) = box26831_9_gram14_run0 := by decide +kernel

private theorem box26831_9_gram14_run : box26831_9_gram13_left.bind (run row26831Orientation.signs 11 0x8261218082b6b253826152613280218061a5a6818261) = box26831_9_gram14_run0 :=
  box26831_9_gram14_run0_eq

def box26831_9_gram14 : Tree 12 := .close 11 0x8261218082b6b253826152613280218061a5a6818261
private theorem box26831_9_gram14_checked : box26831_9_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box26831_9_gram14_run (by decide +kernel)

private def box26831_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram13_right.bind (run row26831Orientation.signs 31 0x6021218082506120851082b621655263b2535261632160215021638032802180321082b6b586b25321805260823085103210b58660515041218082303210))).map Grid.toRows)
private def box26831_9_gram15_run0 : Option (Grid 12) := box26831_9_gram15_run0Rows.map Grid.ofRows
private theorem box26831_9_gram15_run0_eq : (box26831_9_gram13_right.bind (run row26831Orientation.signs 31 0x6021218082506120851082b621655263b2535261632160215021638032802180321082b6b586b25321805260823085103210b58660515041218082303210)) = box26831_9_gram15_run0 := by decide +kernel

private theorem box26831_9_gram15_run : box26831_9_gram13_right.bind (run row26831Orientation.signs 31 0x6021218082506120851082b621655263b2535261632160215021638032802180321082b6b586b25321805260823085103210b58660515041218082303210) = box26831_9_gram15_run0 :=
  box26831_9_gram15_run0_eq

def box26831_9_gram15 : Tree 12 := .close 31 0x6021218082506120851082b621655263b2535261632160215021638032802180321082b6b586b25321805260823085103210b58660515041218082303210
private theorem box26831_9_gram15_checked : box26831_9_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_9_gram15_run (by decide +kernel)

def box26831_9_gram13 : Tree 12 := .split 9 0x218082a0b58654a1a0518510a165a6815061 6 8 (-160772692021725) box26831_9_gram14 box26831_9_gram15
private theorem box26831_9_gram13_checked : box26831_9_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box26831_9_gram13_run box26831_9_gram13_left_eq box26831_9_gram13_right_eq box26831_9_gram14_checked box26831_9_gram15_checked

def box26831_9_gram9 : Tree 12 := .split 0 0x0 1 6 (161441033371359) box26831_9_gram10 box26831_9_gram13
private theorem box26831_9_gram9_checked : box26831_9_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box26831_9_gram9_run box26831_9_gram9_left_eq box26831_9_gram9_right_eq box26831_9_gram10_checked box26831_9_gram13_checked

private theorem box26831_9_gram16_run : box26831_9_gram8_right.bind (run row26831Orientation.signs 0 0x0) = box26831_9_gram8_right :=
  run_from_zero row26831Orientation.signs 0 box26831_9_gram8_right

private def box26831_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram8_right 0 0 1 6 (161441033371359) false).map Grid.toRows)
private def box26831_9_gram16_left : Option (Grid 12) := box26831_9_gram16_leftRows.map Grid.ofRows
private theorem box26831_9_gram16_left_eq : splitChild? row26831Orientation.signs box26831_9_gram8_right 0 0 1 6 (161441033371359) false = box26831_9_gram16_left := by decide +kernel

private def box26831_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_9_gram8_right 0 0 1 6 (161441033371359) true).map Grid.toRows)
private def box26831_9_gram16_right : Option (Grid 12) := box26831_9_gram16_rightRows.map Grid.ofRows
private theorem box26831_9_gram16_right_eq : splitChild? row26831Orientation.signs box26831_9_gram8_right 0 0 1 6 (161441033371359) true = box26831_9_gram16_right := by decide +kernel

private def box26831_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram16_left.bind (run row26831Orientation.signs 1 0x8061))).map Grid.toRows)
private def box26831_9_gram17_run0 : Option (Grid 12) := box26831_9_gram17_run0Rows.map Grid.ofRows
private theorem box26831_9_gram17_run0_eq : (box26831_9_gram16_left.bind (run row26831Orientation.signs 1 0x8061)) = box26831_9_gram17_run0 := by decide +kernel

private theorem box26831_9_gram17_run : box26831_9_gram16_left.bind (run row26831Orientation.signs 1 0x8061) = box26831_9_gram17_run0 :=
  box26831_9_gram17_run0_eq

def box26831_9_gram17 : Tree 12 := .close 1 0x8061
private theorem box26831_9_gram17_checked : box26831_9_gram17.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box26831_9_gram17_run (by decide +kernel)

private def box26831_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_9_gram16_right.bind (run row26831Orientation.signs 8 0x80616041648061806410608160518610))).map Grid.toRows)
private def box26831_9_gram18_run0 : Option (Grid 12) := box26831_9_gram18_run0Rows.map Grid.ofRows
private theorem box26831_9_gram18_run0_eq : (box26831_9_gram16_right.bind (run row26831Orientation.signs 8 0x80616041648061806410608160518610)) = box26831_9_gram18_run0 := by decide +kernel

private theorem box26831_9_gram18_run : box26831_9_gram16_right.bind (run row26831Orientation.signs 8 0x80616041648061806410608160518610) = box26831_9_gram18_run0 :=
  box26831_9_gram18_run0_eq

def box26831_9_gram18 : Tree 12 := .close 8 0x80616041648061806410608160518610
private theorem box26831_9_gram18_checked : box26831_9_gram18.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box26831_9_gram18_run (by decide +kernel)

def box26831_9_gram16 : Tree 12 := .split 0 0x0 1 6 (161441033371359) box26831_9_gram17 box26831_9_gram18
private theorem box26831_9_gram16_checked : box26831_9_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box26831_9_gram16_run box26831_9_gram16_left_eq box26831_9_gram16_right_eq box26831_9_gram17_checked box26831_9_gram18_checked

def box26831_9_gram8 : Tree 12 := .split 2 0x64516051 6 8 (-115399824534878) box26831_9_gram9 box26831_9_gram16
private theorem box26831_9_gram8_checked : box26831_9_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_9_gram8_run box26831_9_gram8_left_eq box26831_9_gram8_right_eq box26831_9_gram9_checked box26831_9_gram16_checked

def box26831_9_gram0 : Tree 12 := .split 18 0x82302130321021308510321050419140213054a1a081a184908498b3b183904380438041 1 6 (115399824534877) box26831_9_gram1 box26831_9_gram8
private theorem box26831_9_gram0_checked : box26831_9_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_9_start = true :=
  Tree.checkToFrom_split_eq box26831_9_gram0_run box26831_9_gram0_left_eq box26831_9_gram0_right_eq box26831_9_gram1_checked box26831_9_gram8_checked

def box26831_9 : CoherenceTree 12 := .box box26831_9_gram0

theorem box26831_9_checked : box26831_9.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26831_9_gram0)
    box26831_9_start_eq box26831_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
