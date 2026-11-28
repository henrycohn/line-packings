module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27121_5_start : Option (Grid 12) := box27121_5_startRows.map Grid.ofRows
private theorem box27121_5_start_eq : (some (angleStart row27121Pattern row27121Cuts (205635062673177, 206004498580110))) = box27121_5_start := by decide +kernel

private def box27121_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_start.bind (run row27121Orientation.signs 17 0x321021303210a2b742b674957195927554a350a3a153b043a0438491904185312130))).map Grid.toRows)
private def box27121_5_gram0_run0 : Option (Grid 12) := box27121_5_gram0_run0Rows.map Grid.ofRows
private theorem box27121_5_gram0_run0_eq : (box27121_5_start.bind (run row27121Orientation.signs 17 0x321021303210a2b742b674957195927554a350a3a153b043a0438491904185312130)) = box27121_5_gram0_run0 := by decide +kernel

private theorem box27121_5_gram0_run : box27121_5_start.bind (run row27121Orientation.signs 17 0x321021303210a2b742b674957195927554a350a3a153b043a0438491904185312130) = box27121_5_gram0_run0 :=
  box27121_5_gram0_run0_eq

private def box27121_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box27121_5_gram0_left : Option (Grid 12) := box27121_5_gram0_leftRows.map Grid.ofRows
private theorem box27121_5_gram0_left_eq : splitChild? row27121Orientation.signs box27121_5_gram0_run0 0 0 0 7 (112494026408898) false = box27121_5_gram0_left := by decide +kernel

private def box27121_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box27121_5_gram0_right : Option (Grid 12) := box27121_5_gram0_rightRows.map Grid.ofRows
private theorem box27121_5_gram0_right_eq : splitChild? row27121Orientation.signs box27121_5_gram0_run0 0 0 0 7 (112494026408898) true = box27121_5_gram0_right := by decide +kernel

private def box27121_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_5_gram1_run0 : Option (Grid 12) := box27121_5_gram1_run0Rows.map Grid.ofRows
private theorem box27121_5_gram1_run0_eq : (box27121_5_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_5_gram1_run0 := by decide +kernel

private theorem box27121_5_gram1_run : box27121_5_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_5_gram1_run0 :=
  box27121_5_gram1_run0_eq

private def box27121_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram1_run0 0 0 4 7 (-119953948935385) false).map Grid.toRows)
private def box27121_5_gram1_left : Option (Grid 12) := box27121_5_gram1_leftRows.map Grid.ofRows
private theorem box27121_5_gram1_left_eq : splitChild? row27121Orientation.signs box27121_5_gram1_run0 0 0 4 7 (-119953948935385) false = box27121_5_gram1_left := by decide +kernel

private def box27121_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram1_run0 0 0 4 7 (-119953948935385) true).map Grid.toRows)
private def box27121_5_gram1_right : Option (Grid 12) := box27121_5_gram1_rightRows.map Grid.ofRows
private theorem box27121_5_gram1_right_eq : splitChild? row27121Orientation.signs box27121_5_gram1_run0 0 0 4 7 (-119953948935385) true = box27121_5_gram1_right := by decide +kernel

private theorem box27121_5_gram2_run : box27121_5_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_5_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_5_gram1_left

private def box27121_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram1_left 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27121_5_gram2_left : Option (Grid 12) := box27121_5_gram2_leftRows.map Grid.ofRows
private theorem box27121_5_gram2_left_eq : splitChild? row27121Orientation.signs box27121_5_gram1_left 0 0 0 7 (65738790323292) false = box27121_5_gram2_left := by decide +kernel

private def box27121_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram1_left 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27121_5_gram2_right : Option (Grid 12) := box27121_5_gram2_rightRows.map Grid.ofRows
private theorem box27121_5_gram2_right_eq : splitChild? row27121Orientation.signs box27121_5_gram1_left 0 0 0 7 (65738790323292) true = box27121_5_gram2_right := by decide +kernel

private def box27121_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_5_gram3_run0 : Option (Grid 12) := box27121_5_gram3_run0Rows.map Grid.ofRows
private theorem box27121_5_gram3_run0_eq : (box27121_5_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_5_gram3_run0 := by decide +kernel

private theorem box27121_5_gram3_run : box27121_5_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_5_gram3_run0 :=
  box27121_5_gram3_run0_eq

def box27121_5_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_5_gram3_checked : box27121_5_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_5_gram3_run (by decide +kernel)

private def box27121_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram2_right.bind (run row27121Orientation.signs 7 0x9074749090755091907550919072))).map Grid.toRows)
private def box27121_5_gram4_run0 : Option (Grid 12) := box27121_5_gram4_run0Rows.map Grid.ofRows
private theorem box27121_5_gram4_run0_eq : (box27121_5_gram2_right.bind (run row27121Orientation.signs 7 0x9074749090755091907550919072)) = box27121_5_gram4_run0 := by decide +kernel

private theorem box27121_5_gram4_run : box27121_5_gram2_right.bind (run row27121Orientation.signs 7 0x9074749090755091907550919072) = box27121_5_gram4_run0 :=
  box27121_5_gram4_run0_eq

def box27121_5_gram4 : Tree 12 := .close 7 0x9074749090755091907550919072
private theorem box27121_5_gram4_checked : box27121_5_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_5_gram4_run (by decide +kernel)

def box27121_5_gram2 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27121_5_gram3 box27121_5_gram4
private theorem box27121_5_gram2_checked : box27121_5_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_5_gram2_run box27121_5_gram2_left_eq box27121_5_gram2_right_eq box27121_5_gram3_checked box27121_5_gram4_checked

private def box27121_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box27121_5_gram5_run0 : Option (Grid 12) := box27121_5_gram5_run0Rows.map Grid.ofRows
private theorem box27121_5_gram5_run0_eq : (box27121_5_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470)) = box27121_5_gram5_run0 := by decide +kernel

private theorem box27121_5_gram5_run : box27121_5_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470) = box27121_5_gram5_run0 :=
  box27121_5_gram5_run0_eq

def box27121_5_gram5 : Tree 12 := .close 3 0x507450415470
private theorem box27121_5_gram5_checked : box27121_5_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_5_gram5_run (by decide +kernel)

def box27121_5_gram1 : Tree 12 := .split 1 0xb072 4 7 (-119953948935385) box27121_5_gram2 box27121_5_gram5
private theorem box27121_5_gram1_checked : box27121_5_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_5_gram1_run box27121_5_gram1_left_eq box27121_5_gram1_right_eq box27121_5_gram2_checked box27121_5_gram5_checked

private def box27121_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram0_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_5_gram6_run0 : Option (Grid 12) := box27121_5_gram6_run0Rows.map Grid.ofRows
private theorem box27121_5_gram6_run0_eq : (box27121_5_gram0_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_5_gram6_run0 := by decide +kernel

private theorem box27121_5_gram6_run : box27121_5_gram0_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_5_gram6_run0 :=
  box27121_5_gram6_run0_eq

private def box27121_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram6_run0 0 0 4 7 (-119953948935385) false).map Grid.toRows)
private def box27121_5_gram6_left : Option (Grid 12) := box27121_5_gram6_leftRows.map Grid.ofRows
private theorem box27121_5_gram6_left_eq : splitChild? row27121Orientation.signs box27121_5_gram6_run0 0 0 4 7 (-119953948935385) false = box27121_5_gram6_left := by decide +kernel

private def box27121_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram6_run0 0 0 4 7 (-119953948935385) true).map Grid.toRows)
private def box27121_5_gram6_right : Option (Grid 12) := box27121_5_gram6_rightRows.map Grid.ofRows
private theorem box27121_5_gram6_right_eq : splitChild? row27121Orientation.signs box27121_5_gram6_run0 0 0 4 7 (-119953948935385) true = box27121_5_gram6_right := by decide +kernel

private def box27121_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4))).map Grid.toRows)
private def box27121_5_gram7_run0 : Option (Grid 12) := box27121_5_gram7_run0Rows.map Grid.ofRows
private theorem box27121_5_gram7_run0_eq : (box27121_5_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4)) = box27121_5_gram7_run0 := by decide +kernel

private theorem box27121_5_gram7_run : box27121_5_gram6_left.bind (run row27121Orientation.signs 3 0x8591857171a4) = box27121_5_gram7_run0 :=
  box27121_5_gram7_run0_eq

private def box27121_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram7_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27121_5_gram7_left : Option (Grid 12) := box27121_5_gram7_leftRows.map Grid.ofRows
private theorem box27121_5_gram7_left_eq : splitChild? row27121Orientation.signs box27121_5_gram7_run0 0 0 0 7 (159249262494504) false = box27121_5_gram7_left := by decide +kernel

private def box27121_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram7_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27121_5_gram7_right : Option (Grid 12) := box27121_5_gram7_rightRows.map Grid.ofRows
private theorem box27121_5_gram7_right_eq : splitChild? row27121Orientation.signs box27121_5_gram7_run0 0 0 0 7 (159249262494504) true = box27121_5_gram7_right := by decide +kernel

private def box27121_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram7_left.bind (run row27121Orientation.signs 4 0xb3a8a87360727340))).map Grid.toRows)
private def box27121_5_gram8_run0 : Option (Grid 12) := box27121_5_gram8_run0Rows.map Grid.ofRows
private theorem box27121_5_gram8_run0_eq : (box27121_5_gram7_left.bind (run row27121Orientation.signs 4 0xb3a8a87360727340)) = box27121_5_gram8_run0 := by decide +kernel

private theorem box27121_5_gram8_run : box27121_5_gram7_left.bind (run row27121Orientation.signs 4 0xb3a8a87360727340) = box27121_5_gram8_run0 :=
  box27121_5_gram8_run0_eq

private def box27121_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram8_run0 0 0 4 7 (-162979223757748) false).map Grid.toRows)
private def box27121_5_gram8_left : Option (Grid 12) := box27121_5_gram8_leftRows.map Grid.ofRows
private theorem box27121_5_gram8_left_eq : splitChild? row27121Orientation.signs box27121_5_gram8_run0 0 0 4 7 (-162979223757748) false = box27121_5_gram8_left := by decide +kernel

private def box27121_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram8_run0 0 0 4 7 (-162979223757748) true).map Grid.toRows)
private def box27121_5_gram8_right : Option (Grid 12) := box27121_5_gram8_rightRows.map Grid.ofRows
private theorem box27121_5_gram8_right_eq : splitChild? row27121Orientation.signs box27121_5_gram8_run0 0 0 4 7 (-162979223757748) true = box27121_5_gram8_right := by decide +kernel

private def box27121_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram8_left.bind (run row27121Orientation.signs 10 0x5041504321305497719571a4a194a97432707340))).map Grid.toRows)
private def box27121_5_gram9_run0 : Option (Grid 12) := box27121_5_gram9_run0Rows.map Grid.ofRows
private theorem box27121_5_gram9_run0_eq : (box27121_5_gram8_left.bind (run row27121Orientation.signs 10 0x5041504321305497719571a4a194a97432707340)) = box27121_5_gram9_run0 := by decide +kernel

private theorem box27121_5_gram9_run : box27121_5_gram8_left.bind (run row27121Orientation.signs 10 0x5041504321305497719571a4a194a97432707340) = box27121_5_gram9_run0 :=
  box27121_5_gram9_run0_eq

private def box27121_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram9_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27121_5_gram9_left : Option (Grid 12) := box27121_5_gram9_leftRows.map Grid.ofRows
private theorem box27121_5_gram9_left_eq : splitChild? row27121Orientation.signs box27121_5_gram9_run0 0 0 0 7 (135871644451701) false = box27121_5_gram9_left := by decide +kernel

private def box27121_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram9_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27121_5_gram9_right : Option (Grid 12) := box27121_5_gram9_rightRows.map Grid.ofRows
private theorem box27121_5_gram9_right_eq : splitChild? row27121Orientation.signs box27121_5_gram9_run0 0 0 0 7 (135871644451701) true = box27121_5_gram9_right := by decide +kernel

private def box27121_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram9_left.bind (run row27121Orientation.signs 12 0x50315387508785b686958073b53287918571327073507130))).map Grid.toRows)
private def box27121_5_gram10_run0 : Option (Grid 12) := box27121_5_gram10_run0Rows.map Grid.ofRows
private theorem box27121_5_gram10_run0_eq : (box27121_5_gram9_left.bind (run row27121Orientation.signs 12 0x50315387508785b686958073b53287918571327073507130)) = box27121_5_gram10_run0 := by decide +kernel

private theorem box27121_5_gram10_run : box27121_5_gram9_left.bind (run row27121Orientation.signs 12 0x50315387508785b686958073b53287918571327073507130) = box27121_5_gram10_run0 :=
  box27121_5_gram10_run0_eq

def box27121_5_gram10 : Tree 12 := .close 12 0x50315387508785b686958073b53287918571327073507130
private theorem box27121_5_gram10_checked : box27121_5_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27121_5_gram10_run (by decide +kernel)

private def box27121_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram9_right.bind (run row27121Orientation.signs 18 0x103232413240214021304210321042972197928782738791423142703270734071307320))).map Grid.toRows)
private def box27121_5_gram11_run0 : Option (Grid 12) := box27121_5_gram11_run0Rows.map Grid.ofRows
private theorem box27121_5_gram11_run0_eq : (box27121_5_gram9_right.bind (run row27121Orientation.signs 18 0x103232413240214021304210321042972197928782738791423142703270734071307320)) = box27121_5_gram11_run0 := by decide +kernel

private theorem box27121_5_gram11_run : box27121_5_gram9_right.bind (run row27121Orientation.signs 18 0x103232413240214021304210321042972197928782738791423142703270734071307320) = box27121_5_gram11_run0 :=
  box27121_5_gram11_run0_eq

def box27121_5_gram11 : Tree 12 := .close 18 0x103232413240214021304210321042972197928782738791423142703270734071307320
private theorem box27121_5_gram11_checked : box27121_5_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_5_gram11_run (by decide +kernel)

def box27121_5_gram9 : Tree 12 := .split 10 0x5041504321305497719571a4a194a97432707340 0 7 (135871644451701) box27121_5_gram10 box27121_5_gram11
private theorem box27121_5_gram9_checked : box27121_5_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27121_5_gram9_run box27121_5_gram9_left_eq box27121_5_gram9_right_eq box27121_5_gram10_checked box27121_5_gram11_checked

private def box27121_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram8_right.bind (run row27121Orientation.signs 6 0x85b68695b5a9719571a4a974))).map Grid.toRows)
private def box27121_5_gram12_run0 : Option (Grid 12) := box27121_5_gram12_run0Rows.map Grid.ofRows
private theorem box27121_5_gram12_run0_eq : (box27121_5_gram8_right.bind (run row27121Orientation.signs 6 0x85b68695b5a9719571a4a974)) = box27121_5_gram12_run0 := by decide +kernel

private theorem box27121_5_gram12_run : box27121_5_gram8_right.bind (run row27121Orientation.signs 6 0x85b68695b5a9719571a4a974) = box27121_5_gram12_run0 :=
  box27121_5_gram12_run0_eq

private def box27121_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram12_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27121_5_gram12_left : Option (Grid 12) := box27121_5_gram12_leftRows.map Grid.ofRows
private theorem box27121_5_gram12_left_eq : splitChild? row27121Orientation.signs box27121_5_gram12_run0 0 0 0 7 (135871644451701) false = box27121_5_gram12_left := by decide +kernel

private def box27121_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_5_gram12_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27121_5_gram12_right : Option (Grid 12) := box27121_5_gram12_rightRows.map Grid.ofRows
private theorem box27121_5_gram12_right_eq : splitChild? row27121Orientation.signs box27121_5_gram12_run0 0 0 0 7 (135871644451701) true = box27121_5_gram12_right := by decide +kernel

private def box27121_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram12_left.bind (run row27121Orientation.signs 30 0x764076206420609842a78695908590758074a273804350918571423173a0847042307130213090a785b68695a0738073b53287918571327073407130))).map Grid.toRows)
private def box27121_5_gram13_run0 : Option (Grid 12) := box27121_5_gram13_run0Rows.map Grid.ofRows
private theorem box27121_5_gram13_run0_eq : (box27121_5_gram12_left.bind (run row27121Orientation.signs 30 0x764076206420609842a78695908590758074a273804350918571423173a0847042307130213090a785b68695a0738073b53287918571327073407130)) = box27121_5_gram13_run0 := by decide +kernel

private theorem box27121_5_gram13_run : box27121_5_gram12_left.bind (run row27121Orientation.signs 30 0x764076206420609842a78695908590758074a273804350918571423173a0847042307130213090a785b68695a0738073b53287918571327073407130) = box27121_5_gram13_run0 :=
  box27121_5_gram13_run0_eq

def box27121_5_gram13 : Tree 12 := .close 30 0x764076206420609842a78695908590758074a273804350918571423173a0847042307130213090a785b68695a0738073b53287918571327073407130
private theorem box27121_5_gram13_checked : box27121_5_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27121_5_gram13_run (by decide +kernel)

private def box27121_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram12_right.bind (run row27121Orientation.signs 22 0x829192818271875171407130213032a785b682968695927552a3a2738273a372b53285713270734071307320))).map Grid.toRows)
private def box27121_5_gram14_run0 : Option (Grid 12) := box27121_5_gram14_run0Rows.map Grid.ofRows
private theorem box27121_5_gram14_run0_eq : (box27121_5_gram12_right.bind (run row27121Orientation.signs 22 0x829192818271875171407130213032a785b682968695927552a3a2738273a372b53285713270734071307320)) = box27121_5_gram14_run0 := by decide +kernel

private theorem box27121_5_gram14_run : box27121_5_gram12_right.bind (run row27121Orientation.signs 22 0x829192818271875171407130213032a785b682968695927552a3a2738273a372b53285713270734071307320) = box27121_5_gram14_run0 :=
  box27121_5_gram14_run0_eq

def box27121_5_gram14 : Tree 12 := .close 22 0x829192818271875171407130213032a785b682968695927552a3a2738273a372b53285713270734071307320
private theorem box27121_5_gram14_checked : box27121_5_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27121_5_gram14_run (by decide +kernel)

def box27121_5_gram12 : Tree 12 := .split 6 0x85b68695b5a9719571a4a974 0 7 (135871644451701) box27121_5_gram13 box27121_5_gram14
private theorem box27121_5_gram12_checked : box27121_5_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_5_gram12_run box27121_5_gram12_left_eq box27121_5_gram12_right_eq box27121_5_gram13_checked box27121_5_gram14_checked

def box27121_5_gram8 : Tree 12 := .split 4 0xb3a8a87360727340 4 7 (-162979223757748) box27121_5_gram9 box27121_5_gram12
private theorem box27121_5_gram8_checked : box27121_5_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_5_gram8_run box27121_5_gram8_left_eq box27121_5_gram8_right_eq box27121_5_gram9_checked box27121_5_gram12_checked

private def box27121_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram7_right.bind (run row27121Orientation.signs 12 0x732073a832a7a873a2733270732073a832a7a87373407320))).map Grid.toRows)
private def box27121_5_gram15_run0 : Option (Grid 12) := box27121_5_gram15_run0Rows.map Grid.ofRows
private theorem box27121_5_gram15_run0_eq : (box27121_5_gram7_right.bind (run row27121Orientation.signs 12 0x732073a832a7a873a2733270732073a832a7a87373407320)) = box27121_5_gram15_run0 := by decide +kernel

private theorem box27121_5_gram15_run : box27121_5_gram7_right.bind (run row27121Orientation.signs 12 0x732073a832a7a873a2733270732073a832a7a87373407320) = box27121_5_gram15_run0 :=
  box27121_5_gram15_run0_eq

def box27121_5_gram15 : Tree 12 := .close 12 0x732073a832a7a873a2733270732073a832a7a87373407320
private theorem box27121_5_gram15_checked : box27121_5_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_5_gram15_run (by decide +kernel)

def box27121_5_gram7 : Tree 12 := .split 3 0x8591857171a4 0 7 (159249262494504) box27121_5_gram8 box27121_5_gram15
private theorem box27121_5_gram7_checked : box27121_5_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_5_gram7_run box27121_5_gram7_left_eq box27121_5_gram7_right_eq box27121_5_gram8_checked box27121_5_gram15_checked

private def box27121_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_5_gram6_right.bind (run row27121Orientation.signs 21 0x42312130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a4a9747140))).map Grid.toRows)
private def box27121_5_gram16_run0 : Option (Grid 12) := box27121_5_gram16_run0Rows.map Grid.ofRows
private theorem box27121_5_gram16_run0_eq : (box27121_5_gram6_right.bind (run row27121Orientation.signs 21 0x42312130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a4a9747140)) = box27121_5_gram16_run0 := by decide +kernel

private theorem box27121_5_gram16_run : box27121_5_gram6_right.bind (run row27121Orientation.signs 21 0x42312130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a4a9747140) = box27121_5_gram16_run0 :=
  box27121_5_gram16_run0_eq

def box27121_5_gram16 : Tree 12 := .close 21 0x42312130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a4a9747140
private theorem box27121_5_gram16_checked : box27121_5_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_5_gram16_run (by decide +kernel)

def box27121_5_gram6 : Tree 12 := .split 1 0x7320 4 7 (-119953948935385) box27121_5_gram7 box27121_5_gram16
private theorem box27121_5_gram6_checked : box27121_5_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_5_gram6_run box27121_5_gram6_left_eq box27121_5_gram6_right_eq box27121_5_gram7_checked box27121_5_gram16_checked

def box27121_5_gram0 : Tree 12 := .split 17 0x321021303210a2b742b674957195927554a350a3a153b043a0438491904185312130 0 7 (112494026408898) box27121_5_gram1 box27121_5_gram6
private theorem box27121_5_gram0_checked : box27121_5_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_5_start = true :=
  Tree.checkToFrom_split_eq box27121_5_gram0_run box27121_5_gram0_left_eq box27121_5_gram0_right_eq box27121_5_gram1_checked box27121_5_gram6_checked

def box27121_5 : CoherenceTree 12 := .box box27121_5_gram0

theorem box27121_5_checked : box27121_5.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27121_5_gram0)
    box27121_5_start_eq box27121_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
