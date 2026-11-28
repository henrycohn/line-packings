module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27121_3_start : Option (Grid 12) := box27121_3_startRows.map Grid.ofRows
private theorem box27121_3_start_eq : (some (angleStart row27121Pattern row27121Cuts (204896190859312, 205265626766245))) = box27121_3_start := by decide +kernel

private def box27121_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_start.bind (run row27121Orientation.signs 13 0xa2b742b674959275a06454a350a3b043a0438591938190418531))).map Grid.toRows)
private def box27121_3_gram0_run0 : Option (Grid 12) := box27121_3_gram0_run0Rows.map Grid.ofRows
private theorem box27121_3_gram0_run0_eq : (box27121_3_start.bind (run row27121Orientation.signs 13 0xa2b742b674959275a06454a350a3b043a0438591938190418531)) = box27121_3_gram0_run0 := by decide +kernel

private theorem box27121_3_gram0_run : box27121_3_start.bind (run row27121Orientation.signs 13 0xa2b742b674959275a06454a350a3b043a0438591938190418531) = box27121_3_gram0_run0 :=
  box27121_3_gram0_run0_eq

private def box27121_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box27121_3_gram0_left : Option (Grid 12) := box27121_3_gram0_leftRows.map Grid.ofRows
private theorem box27121_3_gram0_left_eq : splitChild? row27121Orientation.signs box27121_3_gram0_run0 0 0 0 7 (111046945961443) false = box27121_3_gram0_left := by decide +kernel

private def box27121_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box27121_3_gram0_right : Option (Grid 12) := box27121_3_gram0_rightRows.map Grid.ofRows
private theorem box27121_3_gram0_right_eq : splitChild? row27121Orientation.signs box27121_3_gram0_run0 0 0 0 7 (111046945961443) true = box27121_3_gram0_right := by decide +kernel

private theorem box27121_3_gram1_run : box27121_3_gram0_left.bind (run row27121Orientation.signs 0 0x0) = box27121_3_gram0_left :=
  run_from_zero row27121Orientation.signs 0 box27121_3_gram0_left

private def box27121_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram0_left 0 0 4 7 (-117416537395020) false).map Grid.toRows)
private def box27121_3_gram1_left : Option (Grid 12) := box27121_3_gram1_leftRows.map Grid.ofRows
private theorem box27121_3_gram1_left_eq : splitChild? row27121Orientation.signs box27121_3_gram0_left 0 0 4 7 (-117416537395020) false = box27121_3_gram1_left := by decide +kernel

private def box27121_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram0_left 0 0 4 7 (-117416537395020) true).map Grid.toRows)
private def box27121_3_gram1_right : Option (Grid 12) := box27121_3_gram1_rightRows.map Grid.ofRows
private theorem box27121_3_gram1_right_eq : splitChild? row27121Orientation.signs box27121_3_gram0_left 0 0 4 7 (-117416537395020) true = box27121_3_gram1_right := by decide +kernel

private def box27121_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram1_left.bind (run row27121Orientation.signs 1 0x7394))).map Grid.toRows)
private def box27121_3_gram2_run0 : Option (Grid 12) := box27121_3_gram2_run0Rows.map Grid.ofRows
private theorem box27121_3_gram2_run0_eq : (box27121_3_gram1_left.bind (run row27121Orientation.signs 1 0x7394)) = box27121_3_gram2_run0 := by decide +kernel

private theorem box27121_3_gram2_run : box27121_3_gram1_left.bind (run row27121Orientation.signs 1 0x7394) = box27121_3_gram2_run0 :=
  box27121_3_gram2_run0_eq

private def box27121_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram2_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27121_3_gram2_left : Option (Grid 12) := box27121_3_gram2_leftRows.map Grid.ofRows
private theorem box27121_3_gram2_left_eq : splitChild? row27121Orientation.signs box27121_3_gram2_run0 0 0 0 7 (63937605559042) false = box27121_3_gram2_left := by decide +kernel

private def box27121_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram2_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27121_3_gram2_right : Option (Grid 12) := box27121_3_gram2_rightRows.map Grid.ofRows
private theorem box27121_3_gram2_right_eq : splitChild? row27121Orientation.signs box27121_3_gram2_run0 0 0 0 7 (63937605559042) true = box27121_3_gram2_right := by decide +kernel

private def box27121_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram2_left.bind (run row27121Orientation.signs 6 0x4097907570a4a073907273a0))).map Grid.toRows)
private def box27121_3_gram3_run0 : Option (Grid 12) := box27121_3_gram3_run0Rows.map Grid.ofRows
private theorem box27121_3_gram3_run0_eq : (box27121_3_gram2_left.bind (run row27121Orientation.signs 6 0x4097907570a4a073907273a0)) = box27121_3_gram3_run0 := by decide +kernel

private theorem box27121_3_gram3_run : box27121_3_gram2_left.bind (run row27121Orientation.signs 6 0x4097907570a4a073907273a0) = box27121_3_gram3_run0 :=
  box27121_3_gram3_run0_eq

def box27121_3_gram3 : Tree 12 := .close 6 0x4097907570a4a073907273a0
private theorem box27121_3_gram3_checked : box27121_3_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_3_gram3_run (by decide +kernel)

private def box27121_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram2_right.bind (run row27121Orientation.signs 5 0x90747490907550919072))).map Grid.toRows)
private def box27121_3_gram4_run0 : Option (Grid 12) := box27121_3_gram4_run0Rows.map Grid.ofRows
private theorem box27121_3_gram4_run0_eq : (box27121_3_gram2_right.bind (run row27121Orientation.signs 5 0x90747490907550919072)) = box27121_3_gram4_run0 := by decide +kernel

private theorem box27121_3_gram4_run : box27121_3_gram2_right.bind (run row27121Orientation.signs 5 0x90747490907550919072) = box27121_3_gram4_run0 :=
  box27121_3_gram4_run0_eq

def box27121_3_gram4 : Tree 12 := .close 5 0x90747490907550919072
private theorem box27121_3_gram4_checked : box27121_3_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_3_gram4_run (by decide +kernel)

def box27121_3_gram2 : Tree 12 := .split 1 0x7394 0 7 (63937605559042) box27121_3_gram3 box27121_3_gram4
private theorem box27121_3_gram2_checked : box27121_3_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_3_gram2_run box27121_3_gram2_left_eq box27121_3_gram2_right_eq box27121_3_gram3_checked box27121_3_gram4_checked

private def box27121_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box27121_3_gram5_run0 : Option (Grid 12) := box27121_3_gram5_run0Rows.map Grid.ofRows
private theorem box27121_3_gram5_run0_eq : (box27121_3_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470)) = box27121_3_gram5_run0 := by decide +kernel

private theorem box27121_3_gram5_run : box27121_3_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470) = box27121_3_gram5_run0 :=
  box27121_3_gram5_run0_eq

def box27121_3_gram5 : Tree 12 := .close 3 0x507450415470
private theorem box27121_3_gram5_checked : box27121_3_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_3_gram5_run (by decide +kernel)

def box27121_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-117416537395020) box27121_3_gram2 box27121_3_gram5
private theorem box27121_3_gram1_checked : box27121_3_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_3_gram1_run box27121_3_gram1_left_eq box27121_3_gram1_right_eq box27121_3_gram2_checked box27121_3_gram5_checked

private def box27121_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram0_right.bind (run row27121Orientation.signs 2 0xb0647320))).map Grid.toRows)
private def box27121_3_gram6_run0 : Option (Grid 12) := box27121_3_gram6_run0Rows.map Grid.ofRows
private theorem box27121_3_gram6_run0_eq : (box27121_3_gram0_right.bind (run row27121Orientation.signs 2 0xb0647320)) = box27121_3_gram6_run0 := by decide +kernel

private theorem box27121_3_gram6_run : box27121_3_gram0_right.bind (run row27121Orientation.signs 2 0xb0647320) = box27121_3_gram6_run0 :=
  box27121_3_gram6_run0_eq

private def box27121_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram6_run0 0 0 4 7 (-117416537395020) false).map Grid.toRows)
private def box27121_3_gram6_left : Option (Grid 12) := box27121_3_gram6_leftRows.map Grid.ofRows
private theorem box27121_3_gram6_left_eq : splitChild? row27121Orientation.signs box27121_3_gram6_run0 0 0 4 7 (-117416537395020) false = box27121_3_gram6_left := by decide +kernel

private def box27121_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram6_run0 0 0 4 7 (-117416537395020) true).map Grid.toRows)
private def box27121_3_gram6_right : Option (Grid 12) := box27121_3_gram6_rightRows.map Grid.ofRows
private theorem box27121_3_gram6_right_eq : splitChild? row27121Orientation.signs box27121_3_gram6_run0 0 0 4 7 (-117416537395020) true = box27121_3_gram6_right := by decide +kernel

private theorem box27121_3_gram7_run : box27121_3_gram6_left.bind (run row27121Orientation.signs 0 0x0) = box27121_3_gram6_left :=
  run_from_zero row27121Orientation.signs 0 box27121_3_gram6_left

private def box27121_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram6_left 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27121_3_gram7_left : Option (Grid 12) := box27121_3_gram7_leftRows.map Grid.ofRows
private theorem box27121_3_gram7_left_eq : splitChild? row27121Orientation.signs box27121_3_gram6_left 0 0 0 7 (158156286363844) false = box27121_3_gram7_left := by decide +kernel

private def box27121_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram6_left 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27121_3_gram7_right : Option (Grid 12) := box27121_3_gram7_rightRows.map Grid.ofRows
private theorem box27121_3_gram7_right_eq : splitChild? row27121Orientation.signs box27121_3_gram6_left 0 0 0 7 (158156286363844) true = box27121_3_gram7_right := by decide +kernel

private theorem box27121_3_gram8_run : box27121_3_gram7_left.bind (run row27121Orientation.signs 0 0x0) = box27121_3_gram7_left :=
  run_from_zero row27121Orientation.signs 0 box27121_3_gram7_left

private def box27121_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram7_left 0 0 4 7 (-161341082080633) false).map Grid.toRows)
private def box27121_3_gram8_left : Option (Grid 12) := box27121_3_gram8_leftRows.map Grid.ofRows
private theorem box27121_3_gram8_left_eq : splitChild? row27121Orientation.signs box27121_3_gram7_left 0 0 4 7 (-161341082080633) false = box27121_3_gram8_left := by decide +kernel

private def box27121_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram7_left 0 0 4 7 (-161341082080633) true).map Grid.toRows)
private def box27121_3_gram8_right : Option (Grid 12) := box27121_3_gram8_rightRows.map Grid.ofRows
private theorem box27121_3_gram8_right_eq : splitChild? row27121Orientation.signs box27121_3_gram7_left 0 0 4 7 (-161341082080633) true = box27121_3_gram8_right := by decide +kernel

private def box27121_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram8_left.bind (run row27121Orientation.signs 8 0x2130b3a8719571a4a194a97432707340))).map Grid.toRows)
private def box27121_3_gram9_run0 : Option (Grid 12) := box27121_3_gram9_run0Rows.map Grid.ofRows
private theorem box27121_3_gram9_run0_eq : (box27121_3_gram8_left.bind (run row27121Orientation.signs 8 0x2130b3a8719571a4a194a97432707340)) = box27121_3_gram9_run0 := by decide +kernel

private theorem box27121_3_gram9_run : box27121_3_gram8_left.bind (run row27121Orientation.signs 8 0x2130b3a8719571a4a194a97432707340) = box27121_3_gram9_run0 :=
  box27121_3_gram9_run0_eq

private def box27121_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram9_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27121_3_gram9_left : Option (Grid 12) := box27121_3_gram9_leftRows.map Grid.ofRows
private theorem box27121_3_gram9_left_eq : splitChild? row27121Orientation.signs box27121_3_gram9_run0 0 0 0 7 (134601616162643) false = box27121_3_gram9_left := by decide +kernel

private def box27121_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram9_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27121_3_gram9_right : Option (Grid 12) := box27121_3_gram9_rightRows.map Grid.ofRows
private theorem box27121_3_gram9_right_eq : splitChild? row27121Orientation.signs box27121_3_gram9_run0 0 0 0 7 (134601616162643) true = box27121_3_gram9_right := by decide +kernel

private def box27121_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram9_left.bind (run row27121Orientation.signs 9 0x85b686958573b53287915371327071307310))).map Grid.toRows)
private def box27121_3_gram10_run0 : Option (Grid 12) := box27121_3_gram10_run0Rows.map Grid.ofRows
private theorem box27121_3_gram10_run0_eq : (box27121_3_gram9_left.bind (run row27121Orientation.signs 9 0x85b686958573b53287915371327071307310)) = box27121_3_gram10_run0 := by decide +kernel

private theorem box27121_3_gram10_run : box27121_3_gram9_left.bind (run row27121Orientation.signs 9 0x85b686958573b53287915371327071307310) = box27121_3_gram10_run0 :=
  box27121_3_gram10_run0_eq

def box27121_3_gram10 : Tree 12 := .close 9 0x85b686958573b53287915371327071307310
private theorem box27121_3_gram10_checked : box27121_3_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27121_3_gram10_run (by decide +kernel)

private def box27121_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram9_right.bind (run row27121Orientation.signs 14 0x21402130421032104297219792878273879142314270327071307320))).map Grid.toRows)
private def box27121_3_gram11_run0 : Option (Grid 12) := box27121_3_gram11_run0Rows.map Grid.ofRows
private theorem box27121_3_gram11_run0_eq : (box27121_3_gram9_right.bind (run row27121Orientation.signs 14 0x21402130421032104297219792878273879142314270327071307320)) = box27121_3_gram11_run0 := by decide +kernel

private theorem box27121_3_gram11_run : box27121_3_gram9_right.bind (run row27121Orientation.signs 14 0x21402130421032104297219792878273879142314270327071307320) = box27121_3_gram11_run0 :=
  box27121_3_gram11_run0_eq

def box27121_3_gram11 : Tree 12 := .close 14 0x21402130421032104297219792878273879142314270327071307320
private theorem box27121_3_gram11_checked : box27121_3_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_3_gram11_run (by decide +kernel)

def box27121_3_gram9 : Tree 12 := .split 8 0x2130b3a8719571a4a194a97432707340 0 7 (134601616162643) box27121_3_gram10 box27121_3_gram11
private theorem box27121_3_gram9_checked : box27121_3_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27121_3_gram9_run box27121_3_gram9_left_eq box27121_3_gram9_right_eq box27121_3_gram10_checked box27121_3_gram11_checked

private def box27121_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram8_right.bind (run row27121Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27121_3_gram12_run0 : Option (Grid 12) := box27121_3_gram12_run0Rows.map Grid.ofRows
private theorem box27121_3_gram12_run0_eq : (box27121_3_gram8_right.bind (run row27121Orientation.signs 1 0xa974)) = box27121_3_gram12_run0 := by decide +kernel

private theorem box27121_3_gram12_run : box27121_3_gram8_right.bind (run row27121Orientation.signs 1 0xa974) = box27121_3_gram12_run0 :=
  box27121_3_gram12_run0_eq

private def box27121_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram12_run0 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27121_3_gram12_left : Option (Grid 12) := box27121_3_gram12_leftRows.map Grid.ofRows
private theorem box27121_3_gram12_left_eq : splitChild? row27121Orientation.signs box27121_3_gram12_run0 0 0 0 7 (134601616162643) false = box27121_3_gram12_left := by decide +kernel

private def box27121_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_3_gram12_run0 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27121_3_gram12_right : Option (Grid 12) := box27121_3_gram12_rightRows.map Grid.ofRows
private theorem box27121_3_gram12_right_eq : splitChild? row27121Orientation.signs box27121_3_gram12_run0 0 0 0 7 (134601616162643) true = box27121_3_gram12_right := by decide +kernel

private def box27121_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram12_left.bind (run row27121Orientation.signs 7 0xa074a07373a0749090a7a0979072))).map Grid.toRows)
private def box27121_3_gram13_run0 : Option (Grid 12) := box27121_3_gram13_run0Rows.map Grid.ofRows
private theorem box27121_3_gram13_run0_eq : (box27121_3_gram12_left.bind (run row27121Orientation.signs 7 0xa074a07373a0749090a7a0979072)) = box27121_3_gram13_run0 := by decide +kernel

private theorem box27121_3_gram13_run : box27121_3_gram12_left.bind (run row27121Orientation.signs 7 0xa074a07373a0749090a7a0979072) = box27121_3_gram13_run0 :=
  box27121_3_gram13_run0_eq

def box27121_3_gram13 : Tree 12 := .close 7 0xa074a07373a0749090a7a0979072
private theorem box27121_3_gram13_checked : box27121_3_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27121_3_gram13_run (by decide +kernel)

private def box27121_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram12_right.bind (run row27121Orientation.signs 8 0x70a4a074a073a043a372327073407320))).map Grid.toRows)
private def box27121_3_gram14_run0 : Option (Grid 12) := box27121_3_gram14_run0Rows.map Grid.ofRows
private theorem box27121_3_gram14_run0_eq : (box27121_3_gram12_right.bind (run row27121Orientation.signs 8 0x70a4a074a073a043a372327073407320)) = box27121_3_gram14_run0 := by decide +kernel

private theorem box27121_3_gram14_run : box27121_3_gram12_right.bind (run row27121Orientation.signs 8 0x70a4a074a073a043a372327073407320) = box27121_3_gram14_run0 :=
  box27121_3_gram14_run0_eq

def box27121_3_gram14 : Tree 12 := .close 8 0x70a4a074a073a043a372327073407320
private theorem box27121_3_gram14_checked : box27121_3_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box27121_3_gram14_run (by decide +kernel)

def box27121_3_gram12 : Tree 12 := .split 1 0xa974 0 7 (134601616162643) box27121_3_gram13 box27121_3_gram14
private theorem box27121_3_gram12_checked : box27121_3_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_3_gram12_run box27121_3_gram12_left_eq box27121_3_gram12_right_eq box27121_3_gram13_checked box27121_3_gram14_checked

def box27121_3_gram8 : Tree 12 := .split 0 0x0 4 7 (-161341082080633) box27121_3_gram9 box27121_3_gram12
private theorem box27121_3_gram8_checked : box27121_3_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_3_gram8_run box27121_3_gram8_left_eq box27121_3_gram8_right_eq box27121_3_gram9_checked box27121_3_gram12_checked

private def box27121_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram7_right.bind (run row27121Orientation.signs 17 0xa32032a7a287829686959275a87382735273a0723270732073a832a7a87373407320))).map Grid.toRows)
private def box27121_3_gram15_run0 : Option (Grid 12) := box27121_3_gram15_run0Rows.map Grid.ofRows
private theorem box27121_3_gram15_run0_eq : (box27121_3_gram7_right.bind (run row27121Orientation.signs 17 0xa32032a7a287829686959275a87382735273a0723270732073a832a7a87373407320)) = box27121_3_gram15_run0 := by decide +kernel

private theorem box27121_3_gram15_run : box27121_3_gram7_right.bind (run row27121Orientation.signs 17 0xa32032a7a287829686959275a87382735273a0723270732073a832a7a87373407320) = box27121_3_gram15_run0 :=
  box27121_3_gram15_run0_eq

def box27121_3_gram15 : Tree 12 := .close 17 0xa32032a7a287829686959275a87382735273a0723270732073a832a7a87373407320
private theorem box27121_3_gram15_checked : box27121_3_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_3_gram15_run (by decide +kernel)

def box27121_3_gram7 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box27121_3_gram8 box27121_3_gram15
private theorem box27121_3_gram7_checked : box27121_3_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_3_gram7_run box27121_3_gram7_left_eq box27121_3_gram7_right_eq box27121_3_gram8_checked box27121_3_gram15_checked

private def box27121_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_3_gram6_right.bind (run row27121Orientation.signs 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974))).map Grid.toRows)
private def box27121_3_gram16_run0 : Option (Grid 12) := box27121_3_gram16_run0Rows.map Grid.ofRows
private theorem box27121_3_gram16_run0_eq : (box27121_3_gram6_right.bind (run row27121Orientation.signs 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974)) = box27121_3_gram16_run0 := by decide +kernel

private theorem box27121_3_gram16_run : box27121_3_gram6_right.bind (run row27121Orientation.signs 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974) = box27121_3_gram16_run0 :=
  box27121_3_gram16_run0_eq

def box27121_3_gram16 : Tree 12 := .close 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974
private theorem box27121_3_gram16_checked : box27121_3_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_3_gram16_run (by decide +kernel)

def box27121_3_gram6 : Tree 12 := .split 2 0xb0647320 4 7 (-117416537395020) box27121_3_gram7 box27121_3_gram16
private theorem box27121_3_gram6_checked : box27121_3_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_3_gram6_run box27121_3_gram6_left_eq box27121_3_gram6_right_eq box27121_3_gram7_checked box27121_3_gram16_checked

def box27121_3_gram0 : Tree 12 := .split 13 0xa2b742b674959275a06454a350a3b043a0438591938190418531 0 7 (111046945961443) box27121_3_gram1 box27121_3_gram6
private theorem box27121_3_gram0_checked : box27121_3_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_3_start = true :=
  Tree.checkToFrom_split_eq box27121_3_gram0_run box27121_3_gram0_left_eq box27121_3_gram0_right_eq box27121_3_gram1_checked box27121_3_gram6_checked

def box27121_3 : CoherenceTree 12 := .box box27121_3_gram0

theorem box27121_3_checked : box27121_3.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27121_3_gram0)
    box27121_3_start_eq box27121_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
