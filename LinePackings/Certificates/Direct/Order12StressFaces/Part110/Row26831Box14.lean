module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26831_14_start : Option (Grid 12) := box26831_14_startRows.map Grid.ofRows
private theorem box26831_14_start_eq : (some (angleStart row26831Pattern row26831Cuts (208959985835573, 209329421742506))) = box26831_14_start := by decide +kernel

private def box26831_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_start.bind (run row26831Orientation.signs 18 0x8230213032102130321050412130321054a121303210a184b183b0838043a04180412130))).map Grid.toRows)
private def box26831_14_gram0_run0 : Option (Grid 12) := box26831_14_gram0_run0Rows.map Grid.ofRows
private theorem box26831_14_gram0_run0_eq : (box26831_14_start.bind (run row26831Orientation.signs 18 0x8230213032102130321050412130321054a121303210a184b183b0838043a04180412130)) = box26831_14_gram0_run0 := by decide +kernel

private theorem box26831_14_gram0_run : box26831_14_start.bind (run row26831Orientation.signs 18 0x8230213032102130321050412130321054a121303210a184b183b0838043a04180412130) = box26831_14_gram0_run0 :=
  box26831_14_gram0_run0_eq

private def box26831_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram0_run0 0 0 1 6 (119053892000608) false).map Grid.toRows)
private def box26831_14_gram0_left : Option (Grid 12) := box26831_14_gram0_leftRows.map Grid.ofRows
private theorem box26831_14_gram0_left_eq : splitChild? row26831Orientation.signs box26831_14_gram0_run0 0 0 1 6 (119053892000608) false = box26831_14_gram0_left := by decide +kernel

private def box26831_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram0_run0 0 0 1 6 (119053892000608) true).map Grid.toRows)
private def box26831_14_gram0_right : Option (Grid 12) := box26831_14_gram0_rightRows.map Grid.ofRows
private theorem box26831_14_gram0_right_eq : splitChild? row26831Orientation.signs box26831_14_gram0_run0 0 0 1 6 (119053892000608) true = box26831_14_gram0_right := by decide +kernel

private theorem box26831_14_gram1_run : box26831_14_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_14_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_14_gram0_left

private def box26831_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram0_left 0 0 6 8 (-119053892000608) false).map Grid.toRows)
private def box26831_14_gram1_left : Option (Grid 12) := box26831_14_gram1_leftRows.map Grid.ofRows
private theorem box26831_14_gram1_left_eq : splitChild? row26831Orientation.signs box26831_14_gram0_left 0 0 6 8 (-119053892000608) false = box26831_14_gram1_left := by decide +kernel

private def box26831_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram0_left 0 0 6 8 (-119053892000608) true).map Grid.toRows)
private def box26831_14_gram1_right : Option (Grid 12) := box26831_14_gram1_rightRows.map Grid.ofRows
private theorem box26831_14_gram1_right_eq : splitChild? row26831Orientation.signs box26831_14_gram0_left 0 0 6 8 (-119053892000608) true = box26831_14_gram1_right := by decide +kernel

private theorem box26831_14_gram2_run : box26831_14_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_14_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_14_gram1_left

private def box26831_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram1_left 0 0 1 6 (73916127129659) false).map Grid.toRows)
private def box26831_14_gram2_left : Option (Grid 12) := box26831_14_gram2_leftRows.map Grid.ofRows
private theorem box26831_14_gram2_left_eq : splitChild? row26831Orientation.signs box26831_14_gram1_left 0 0 1 6 (73916127129659) false = box26831_14_gram2_left := by decide +kernel

private def box26831_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram1_left 0 0 1 6 (73916127129659) true).map Grid.toRows)
private def box26831_14_gram2_right : Option (Grid 12) := box26831_14_gram2_rightRows.map Grid.ofRows
private theorem box26831_14_gram2_right_eq : splitChild? row26831Orientation.signs box26831_14_gram1_left 0 0 1 6 (73916127129659) true = box26831_14_gram2_right := by decide +kernel

private def box26831_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram2_left.bind (run row26831Orientation.signs 13 0x61b8b165b58685105061608161b8b165b5868510506160816351))).map Grid.toRows)
private def box26831_14_gram3_run0 : Option (Grid 12) := box26831_14_gram3_run0Rows.map Grid.ofRows
private theorem box26831_14_gram3_run0_eq : (box26831_14_gram2_left.bind (run row26831Orientation.signs 13 0x61b8b165b58685105061608161b8b165b5868510506160816351)) = box26831_14_gram3_run0 := by decide +kernel

private theorem box26831_14_gram3_run : box26831_14_gram2_left.bind (run row26831Orientation.signs 13 0x61b8b165b58685105061608161b8b165b5868510506160816351) = box26831_14_gram3_run0 :=
  box26831_14_gram3_run0_eq

private def box26831_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram3_run0 0 0 6 8 (-164191656871557) false).map Grid.toRows)
private def box26831_14_gram3_left : Option (Grid 12) := box26831_14_gram3_leftRows.map Grid.ofRows
private theorem box26831_14_gram3_left_eq : splitChild? row26831Orientation.signs box26831_14_gram3_run0 0 0 6 8 (-164191656871557) false = box26831_14_gram3_left := by decide +kernel

private def box26831_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram3_run0 0 0 6 8 (-164191656871557) true).map Grid.toRows)
private def box26831_14_gram3_right : Option (Grid 12) := box26831_14_gram3_rightRows.map Grid.ofRows
private theorem box26831_14_gram3_right_eq : splitChild? row26831Orientation.signs box26831_14_gram3_run0 0 0 6 8 (-164191656871557) true = box26831_14_gram3_right := by decide +kernel

private def box26831_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram3_left.bind (run row26831Orientation.signs 6 0xb186b165b56386b163816380))).map Grid.toRows)
private def box26831_14_gram4_run0 : Option (Grid 12) := box26831_14_gram4_run0Rows.map Grid.ofRows
private theorem box26831_14_gram4_run0_eq : (box26831_14_gram3_left.bind (run row26831Orientation.signs 6 0xb186b165b56386b163816380)) = box26831_14_gram4_run0 := by decide +kernel

private theorem box26831_14_gram4_run : box26831_14_gram3_left.bind (run row26831Orientation.signs 6 0xb186b165b56386b163816380) = box26831_14_gram4_run0 :=
  box26831_14_gram4_run0_eq

def box26831_14_gram4 : Tree 12 := .close 6 0xb186b165b56386b163816380
private theorem box26831_14_gram4_checked : box26831_14_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box26831_14_gram4_run (by decide +kernel)

private def box26831_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram3_right.bind (run row26831Orientation.signs 4 0x816386b163816380))).map Grid.toRows)
private def box26831_14_gram5_run0 : Option (Grid 12) := box26831_14_gram5_run0Rows.map Grid.ofRows
private theorem box26831_14_gram5_run0_eq : (box26831_14_gram3_right.bind (run row26831Orientation.signs 4 0x816386b163816380)) = box26831_14_gram5_run0 := by decide +kernel

private theorem box26831_14_gram5_run : box26831_14_gram3_right.bind (run row26831Orientation.signs 4 0x816386b163816380) = box26831_14_gram5_run0 :=
  box26831_14_gram5_run0_eq

def box26831_14_gram5 : Tree 12 := .close 4 0x816386b163816380
private theorem box26831_14_gram5_checked : box26831_14_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram5_run (by decide +kernel)

def box26831_14_gram3 : Tree 12 := .split 13 0x61b8b165b58685105061608161b8b165b5868510506160816351 6 8 (-164191656871557) box26831_14_gram4 box26831_14_gram5
private theorem box26831_14_gram3_checked : box26831_14_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box26831_14_gram3_run box26831_14_gram3_left_eq box26831_14_gram3_right_eq box26831_14_gram4_checked box26831_14_gram5_checked

private theorem box26831_14_gram6_run : box26831_14_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_14_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_14_gram2_right

private def box26831_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram2_right 0 0 6 8 (-164191656871557) false).map Grid.toRows)
private def box26831_14_gram6_left : Option (Grid 12) := box26831_14_gram6_leftRows.map Grid.ofRows
private theorem box26831_14_gram6_left_eq : splitChild? row26831Orientation.signs box26831_14_gram2_right 0 0 6 8 (-164191656871557) false = box26831_14_gram6_left := by decide +kernel

private def box26831_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram2_right 0 0 6 8 (-164191656871557) true).map Grid.toRows)
private def box26831_14_gram6_right : Option (Grid 12) := box26831_14_gram6_rightRows.map Grid.ofRows
private theorem box26831_14_gram6_right_eq : splitChild? row26831Orientation.signs box26831_14_gram2_right 0 0 6 8 (-164191656871557) true = box26831_14_gram6_right := by decide +kernel

private def box26831_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram6_left.bind (run row26831Orientation.signs 16 0xb165b5868510504154a1a165a6b8ba81a165a6b8ba81a165a6b8ba81a165a6b8))).map Grid.toRows)
private def box26831_14_gram7_run0 : Option (Grid 12) := box26831_14_gram7_run0Rows.map Grid.ofRows
private theorem box26831_14_gram7_run0_eq : (box26831_14_gram6_left.bind (run row26831Orientation.signs 16 0xb165b5868510504154a1a165a6b8ba81a165a6b8ba81a165a6b8ba81a165a6b8)) = box26831_14_gram7_run0 := by decide +kernel

private theorem box26831_14_gram7_run : box26831_14_gram6_left.bind (run row26831Orientation.signs 16 0xb165b5868510504154a1a165a6b8ba81a165a6b8ba81a165a6b8ba81a165a6b8) = box26831_14_gram7_run0 :=
  box26831_14_gram7_run0_eq

private def box26831_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram7_run0 0 0 1 6 (96485009565133) false).map Grid.toRows)
private def box26831_14_gram7_left : Option (Grid 12) := box26831_14_gram7_leftRows.map Grid.ofRows
private theorem box26831_14_gram7_left_eq : splitChild? row26831Orientation.signs box26831_14_gram7_run0 0 0 1 6 (96485009565133) false = box26831_14_gram7_left := by decide +kernel

private def box26831_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram7_run0 0 0 1 6 (96485009565133) true).map Grid.toRows)
private def box26831_14_gram7_right : Option (Grid 12) := box26831_14_gram7_rightRows.map Grid.ofRows
private theorem box26831_14_gram7_right_eq : splitChild? row26831Orientation.signs box26831_14_gram7_run0 0 0 1 6 (96485009565133) true = box26831_14_gram7_right := by decide +kernel

private def box26831_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram7_left.bind (run row26831Orientation.signs 13 0xb281b2618261218082b6b165b563b25352616380216063816081))).map Grid.toRows)
private def box26831_14_gram8_run0 : Option (Grid 12) := box26831_14_gram8_run0Rows.map Grid.ofRows
private theorem box26831_14_gram8_run0_eq : (box26831_14_gram7_left.bind (run row26831Orientation.signs 13 0xb281b2618261218082b6b165b563b25352616380216063816081)) = box26831_14_gram8_run0 := by decide +kernel

private theorem box26831_14_gram8_run : box26831_14_gram7_left.bind (run row26831Orientation.signs 13 0xb281b2618261218082b6b165b563b25352616380216063816081) = box26831_14_gram8_run0 :=
  box26831_14_gram8_run0_eq

def box26831_14_gram8 : Tree 12 := .close 13 0xb281b2618261218082b6b165b563b25352616380216063816081
private theorem box26831_14_gram8_checked : box26831_14_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box26831_14_gram8_run (by decide +kernel)

private def box26831_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram7_right.bind (run row26831Orientation.signs 16 0xb261b2313280b18021b6b162b062b281608182616021218082b6b25382615261))).map Grid.toRows)
private def box26831_14_gram9_run0 : Option (Grid 12) := box26831_14_gram9_run0Rows.map Grid.ofRows
private theorem box26831_14_gram9_run0_eq : (box26831_14_gram7_right.bind (run row26831Orientation.signs 16 0xb261b2313280b18021b6b162b062b281608182616021218082b6b25382615261)) = box26831_14_gram9_run0 := by decide +kernel

private theorem box26831_14_gram9_run : box26831_14_gram7_right.bind (run row26831Orientation.signs 16 0xb261b2313280b18021b6b162b062b281608182616021218082b6b25382615261) = box26831_14_gram9_run0 :=
  box26831_14_gram9_run0_eq

def box26831_14_gram9 : Tree 12 := .close 16 0xb261b2313280b18021b6b162b062b281608182616021218082b6b25382615261
private theorem box26831_14_gram9_checked : box26831_14_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram9_run (by decide +kernel)

def box26831_14_gram7 : Tree 12 := .split 16 0xb165b5868510504154a1a165a6b8ba81a165a6b8ba81a165a6b8ba81a165a6b8 1 6 (96485009565133) box26831_14_gram8 box26831_14_gram9
private theorem box26831_14_gram7_checked : box26831_14_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box26831_14_gram7_run box26831_14_gram7_left_eq box26831_14_gram7_right_eq box26831_14_gram8_checked box26831_14_gram9_checked

private def box26831_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram6_right.bind (run row26831Orientation.signs 9 0x81b6b186b165b563638163806310b5866081))).map Grid.toRows)
private def box26831_14_gram10_run0 : Option (Grid 12) := box26831_14_gram10_run0Rows.map Grid.ofRows
private theorem box26831_14_gram10_run0_eq : (box26831_14_gram6_right.bind (run row26831Orientation.signs 9 0x81b6b186b165b563638163806310b5866081)) = box26831_14_gram10_run0 := by decide +kernel

private theorem box26831_14_gram10_run : box26831_14_gram6_right.bind (run row26831Orientation.signs 9 0x81b6b186b165b563638163806310b5866081) = box26831_14_gram10_run0 :=
  box26831_14_gram10_run0_eq

def box26831_14_gram10 : Tree 12 := .close 9 0x81b6b186b165b563638163806310b5866081
private theorem box26831_14_gram10_checked : box26831_14_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram10_run (by decide +kernel)

def box26831_14_gram6 : Tree 12 := .split 0 0x0 6 8 (-164191656871557) box26831_14_gram7 box26831_14_gram10
private theorem box26831_14_gram6_checked : box26831_14_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_14_gram6_run box26831_14_gram6_left_eq box26831_14_gram6_right_eq box26831_14_gram7_checked box26831_14_gram10_checked

def box26831_14_gram2 : Tree 12 := .split 0 0x0 1 6 (73916127129659) box26831_14_gram3 box26831_14_gram6
private theorem box26831_14_gram2_checked : box26831_14_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_14_gram2_run box26831_14_gram2_left_eq box26831_14_gram2_right_eq box26831_14_gram3_checked box26831_14_gram6_checked

private def box26831_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram1_right.bind (run row26831Orientation.signs 7 0x8163615363816351638061806081))).map Grid.toRows)
private def box26831_14_gram11_run0 : Option (Grid 12) := box26831_14_gram11_run0Rows.map Grid.ofRows
private theorem box26831_14_gram11_run0_eq : (box26831_14_gram1_right.bind (run row26831Orientation.signs 7 0x8163615363816351638061806081)) = box26831_14_gram11_run0 := by decide +kernel

private theorem box26831_14_gram11_run : box26831_14_gram1_right.bind (run row26831Orientation.signs 7 0x8163615363816351638061806081) = box26831_14_gram11_run0 :=
  box26831_14_gram11_run0_eq

def box26831_14_gram11 : Tree 12 := .close 7 0x8163615363816351638061806081
private theorem box26831_14_gram11_checked : box26831_14_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram11_run (by decide +kernel)

def box26831_14_gram1 : Tree 12 := .split 0 0x0 6 8 (-119053892000608) box26831_14_gram2 box26831_14_gram11
private theorem box26831_14_gram1_checked : box26831_14_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_14_gram1_run box26831_14_gram1_left_eq box26831_14_gram1_right_eq box26831_14_gram2_checked box26831_14_gram11_checked

private theorem box26831_14_gram12_run : box26831_14_gram0_right.bind (run row26831Orientation.signs 0 0x0) = box26831_14_gram0_right :=
  run_from_zero row26831Orientation.signs 0 box26831_14_gram0_right

private def box26831_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram0_right 0 0 6 8 (-119053892000608) false).map Grid.toRows)
private def box26831_14_gram12_left : Option (Grid 12) := box26831_14_gram12_leftRows.map Grid.ofRows
private theorem box26831_14_gram12_left_eq : splitChild? row26831Orientation.signs box26831_14_gram0_right 0 0 6 8 (-119053892000608) false = box26831_14_gram12_left := by decide +kernel

private def box26831_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram0_right 0 0 6 8 (-119053892000608) true).map Grid.toRows)
private def box26831_14_gram12_right : Option (Grid 12) := box26831_14_gram12_rightRows.map Grid.ofRows
private theorem box26831_14_gram12_right_eq : splitChild? row26831Orientation.signs box26831_14_gram0_right 0 0 6 8 (-119053892000608) true = box26831_14_gram12_right := by decide +kernel

private theorem box26831_14_gram13_run : box26831_14_gram12_left.bind (run row26831Orientation.signs 0 0x0) = box26831_14_gram12_left :=
  run_from_zero row26831Orientation.signs 0 box26831_14_gram12_left

private def box26831_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram12_left 0 0 1 6 (164191656871557) false).map Grid.toRows)
private def box26831_14_gram13_left : Option (Grid 12) := box26831_14_gram13_leftRows.map Grid.ofRows
private theorem box26831_14_gram13_left_eq : splitChild? row26831Orientation.signs box26831_14_gram12_left 0 0 1 6 (164191656871557) false = box26831_14_gram13_left := by decide +kernel

private def box26831_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram12_left 0 0 1 6 (164191656871557) true).map Grid.toRows)
private def box26831_14_gram13_right : Option (Grid 12) := box26831_14_gram13_rightRows.map Grid.ofRows
private theorem box26831_14_gram13_right_eq : splitChild? row26831Orientation.signs box26831_14_gram12_left 0 0 1 6 (164191656871557) true = box26831_14_gram13_right := by decide +kernel

private def box26831_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram13_left.bind (run row26831Orientation.signs 3 0x851052615061))).map Grid.toRows)
private def box26831_14_gram14_run0 : Option (Grid 12) := box26831_14_gram14_run0Rows.map Grid.ofRows
private theorem box26831_14_gram14_run0_eq : (box26831_14_gram13_left.bind (run row26831Orientation.signs 3 0x851052615061)) = box26831_14_gram14_run0 := by decide +kernel

private theorem box26831_14_gram14_run : box26831_14_gram13_left.bind (run row26831Orientation.signs 3 0x851052615061) = box26831_14_gram14_run0 :=
  box26831_14_gram14_run0_eq

private def box26831_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram14_run0 0 0 6 8 (-164191656871557) false).map Grid.toRows)
private def box26831_14_gram14_left : Option (Grid 12) := box26831_14_gram14_leftRows.map Grid.ofRows
private theorem box26831_14_gram14_left_eq : splitChild? row26831Orientation.signs box26831_14_gram14_run0 0 0 6 8 (-164191656871557) false = box26831_14_gram14_left := by decide +kernel

private def box26831_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram14_run0 0 0 6 8 (-164191656871557) true).map Grid.toRows)
private def box26831_14_gram14_right : Option (Grid 12) := box26831_14_gram14_rightRows.map Grid.ofRows
private theorem box26831_14_gram14_right_eq : splitChild? row26831Orientation.signs box26831_14_gram14_run0 0 0 6 8 (-164191656871557) true = box26831_14_gram14_right := by decide +kernel

private def box26831_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram14_left.bind (run row26831Orientation.signs 28 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b25382615261218082a1b586a165a68163818261))).map Grid.toRows)
private def box26831_14_gram15_run0 : Option (Grid 12) := box26831_14_gram15_run0Rows.map Grid.ofRows
private theorem box26831_14_gram15_run0_eq : (box26831_14_gram14_left.bind (run row26831Orientation.signs 28 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b25382615261218082a1b586a165a68163818261)) = box26831_14_gram15_run0 := by decide +kernel

private theorem box26831_14_gram15_run : box26831_14_gram14_left.bind (run row26831Orientation.signs 28 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b25382615261218082a1b586a165a68163818261) = box26831_14_gram15_run0 :=
  box26831_14_gram15_run0_eq

def box26831_14_gram15 : Tree 12 := .close 28 0xb084b453b0625481b25185216021218082b6b165b563b2538261526163213280218082b6b25382615261218082a1b586a165a68163818261
private theorem box26831_14_gram15_checked : box26831_14_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box26831_14_gram15_run (by decide +kernel)

private def box26831_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram14_right.bind (run row26831Orientation.signs 20 0xb062b231b180b084b453b162b0625481852121808230321082b6b25352616021218082b6b253b586))).map Grid.toRows)
private def box26831_14_gram16_run0 : Option (Grid 12) := box26831_14_gram16_run0Rows.map Grid.ofRows
private theorem box26831_14_gram16_run0_eq : (box26831_14_gram14_right.bind (run row26831Orientation.signs 20 0xb062b231b180b084b453b162b0625481852121808230321082b6b25352616021218082b6b253b586)) = box26831_14_gram16_run0 := by decide +kernel

private theorem box26831_14_gram16_run : box26831_14_gram14_right.bind (run row26831Orientation.signs 20 0xb062b231b180b084b453b162b0625481852121808230321082b6b25352616021218082b6b253b586) = box26831_14_gram16_run0 :=
  box26831_14_gram16_run0_eq

def box26831_14_gram16 : Tree 12 := .close 20 0xb062b231b180b084b453b162b0625481852121808230321082b6b25352616021218082b6b253b586
private theorem box26831_14_gram16_checked : box26831_14_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram16_run (by decide +kernel)

def box26831_14_gram14 : Tree 12 := .split 3 0x851052615061 6 8 (-164191656871557) box26831_14_gram15 box26831_14_gram16
private theorem box26831_14_gram14_checked : box26831_14_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box26831_14_gram14_run box26831_14_gram14_left_eq box26831_14_gram14_right_eq box26831_14_gram15_checked box26831_14_gram16_checked

private def box26831_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram13_right.bind (run row26831Orientation.signs 32 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b0628621632132802180825082b6b563b253632121803250b58652a48261423163802180823086108510421032106051504182a0a480218054a182a1a081a051a165a68150616051))).map Grid.toRows)
private def box26831_14_gram17_run0 : Option (Grid 12) := box26831_14_gram17_run0Rows.map Grid.ofRows
private theorem box26831_14_gram17_run0_eq : (box26831_14_gram13_right.bind (run row26831Orientation.signs 32 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b0628621632132802180825082b6b563b253632121803250b58652a48261423163802180823086108510421032106051504182a0a480218054a182a1a081a051a165a68150616051)) = box26831_14_gram17_run0 := by decide +kernel

private def box26831_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram17_run0.bind (run row26831Orientation.signs 19 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b062862163213280))).map Grid.toRows)
private def box26831_14_gram17_run32 : Option (Grid 12) := box26831_14_gram17_run32Rows.map Grid.ofRows
private theorem box26831_14_gram17_run32_eq : (box26831_14_gram17_run0.bind (run row26831Orientation.signs 19 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b062862163213280)) = box26831_14_gram17_run32 := by decide +kernel

private theorem box26831_14_gram17_run : box26831_14_gram13_right.bind (run row26831Orientation.signs 51 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b0628621632132802180825082b6b563b253632121803250b58652a48261423163802180823086108510421032106051504182a0a480218054a182a1a081a051a165a68150616051) = box26831_14_gram17_run32 :=
  run_from_eq row26831Orientation.signs 32 19 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b0628621632132802180825082b6b563b253632121803250b58652a48261423163802180823086108510421032106051504182a0a480218054a182a1a081a051a165a68150616051 box26831_14_gram17_run0_eq (box26831_14_gram17_run32_eq)

def box26831_14_gram17 : Tree 12 := .close 51 0xb084b453b0625481852152802180b250825082b6b084b5635263b453b253b0628621632132802180825082b6b563b253632121803250b58652a48261423163802180823086108510421032106051504182a0a480218054a182a1a081a051a165a68150616051
private theorem box26831_14_gram17_checked : box26831_14_gram17.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram17_run (by decide +kernel)

def box26831_14_gram13 : Tree 12 := .split 0 0x0 1 6 (164191656871557) box26831_14_gram14 box26831_14_gram17
private theorem box26831_14_gram13_checked : box26831_14_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box26831_14_gram13_run box26831_14_gram13_left_eq box26831_14_gram13_right_eq box26831_14_gram14_checked box26831_14_gram17_checked

private theorem box26831_14_gram18_run : box26831_14_gram12_right.bind (run row26831Orientation.signs 0 0x0) = box26831_14_gram12_right :=
  run_from_zero row26831Orientation.signs 0 box26831_14_gram12_right

private def box26831_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram12_right 0 0 1 6 (164191656871557) false).map Grid.toRows)
private def box26831_14_gram18_left : Option (Grid 12) := box26831_14_gram18_leftRows.map Grid.ofRows
private theorem box26831_14_gram18_left_eq : splitChild? row26831Orientation.signs box26831_14_gram12_right 0 0 1 6 (164191656871557) false = box26831_14_gram18_left := by decide +kernel

private def box26831_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_14_gram12_right 0 0 1 6 (164191656871557) true).map Grid.toRows)
private def box26831_14_gram18_right : Option (Grid 12) := box26831_14_gram18_rightRows.map Grid.ofRows
private theorem box26831_14_gram18_right_eq : splitChild? row26831Orientation.signs box26831_14_gram12_right 0 0 1 6 (164191656871557) true = box26831_14_gram18_right := by decide +kernel

private def box26831_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram18_left.bind (run row26831Orientation.signs 3 0x861060816051))).map Grid.toRows)
private def box26831_14_gram19_run0 : Option (Grid 12) := box26831_14_gram19_run0Rows.map Grid.ofRows
private theorem box26831_14_gram19_run0_eq : (box26831_14_gram18_left.bind (run row26831Orientation.signs 3 0x861060816051)) = box26831_14_gram19_run0 := by decide +kernel

private theorem box26831_14_gram19_run : box26831_14_gram18_left.bind (run row26831Orientation.signs 3 0x861060816051) = box26831_14_gram19_run0 :=
  box26831_14_gram19_run0_eq

def box26831_14_gram19 : Tree 12 := .close 3 0x861060816051
private theorem box26831_14_gram19_checked : box26831_14_gram19.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box26831_14_gram19_run (by decide +kernel)

private def box26831_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram18_right.bind (run row26831Orientation.signs 32 0x812082b621655263b2535341618052603250541063105086506460816180526063408610641060816051504154a1a165a640b5866451a0516480861085105410648150616051))).map Grid.toRows)
private def box26831_14_gram20_run0 : Option (Grid 12) := box26831_14_gram20_run0Rows.map Grid.ofRows
private theorem box26831_14_gram20_run0_eq : (box26831_14_gram18_right.bind (run row26831Orientation.signs 32 0x812082b621655263b2535341618052603250541063105086506460816180526063408610641060816051504154a1a165a640b5866451a0516480861085105410648150616051)) = box26831_14_gram20_run0 := by decide +kernel

private def box26831_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_14_gram20_run0.bind (run row26831Orientation.signs 3 0x812082b62165))).map Grid.toRows)
private def box26831_14_gram20_run32 : Option (Grid 12) := box26831_14_gram20_run32Rows.map Grid.ofRows
private theorem box26831_14_gram20_run32_eq : (box26831_14_gram20_run0.bind (run row26831Orientation.signs 3 0x812082b62165)) = box26831_14_gram20_run32 := by decide +kernel

private theorem box26831_14_gram20_run : box26831_14_gram18_right.bind (run row26831Orientation.signs 35 0x812082b621655263b2535341618052603250541063105086506460816180526063408610641060816051504154a1a165a640b5866451a0516480861085105410648150616051) = box26831_14_gram20_run32 :=
  run_from_eq row26831Orientation.signs 32 3 0x812082b621655263b2535341618052603250541063105086506460816180526063408610641060816051504154a1a165a640b5866451a0516480861085105410648150616051 box26831_14_gram20_run0_eq (box26831_14_gram20_run32_eq)

def box26831_14_gram20 : Tree 12 := .close 35 0x812082b621655263b2535341618052603250541063105086506460816180526063408610641060816051504154a1a165a640b5866451a0516480861085105410648150616051
private theorem box26831_14_gram20_checked : box26831_14_gram20.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box26831_14_gram20_run (by decide +kernel)

def box26831_14_gram18 : Tree 12 := .split 0 0x0 1 6 (164191656871557) box26831_14_gram19 box26831_14_gram20
private theorem box26831_14_gram18_checked : box26831_14_gram18.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box26831_14_gram18_run box26831_14_gram18_left_eq box26831_14_gram18_right_eq box26831_14_gram19_checked box26831_14_gram20_checked

def box26831_14_gram12 : Tree 12 := .split 0 0x0 6 8 (-119053892000608) box26831_14_gram13 box26831_14_gram18
private theorem box26831_14_gram12_checked : box26831_14_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_14_gram12_run box26831_14_gram12_left_eq box26831_14_gram12_right_eq box26831_14_gram13_checked box26831_14_gram18_checked

def box26831_14_gram0 : Tree 12 := .split 18 0x8230213032102130321050412130321054a121303210a184b183b0838043a04180412130 1 6 (119053892000608) box26831_14_gram1 box26831_14_gram12
private theorem box26831_14_gram0_checked : box26831_14_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_14_start = true :=
  Tree.checkToFrom_split_eq box26831_14_gram0_run box26831_14_gram0_left_eq box26831_14_gram0_right_eq box26831_14_gram1_checked box26831_14_gram12_checked

def box26831_14 : CoherenceTree 12 := .box box26831_14_gram0

theorem box26831_14_checked : box26831_14.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26831_14_gram0)
    box26831_14_start_eq box26831_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
