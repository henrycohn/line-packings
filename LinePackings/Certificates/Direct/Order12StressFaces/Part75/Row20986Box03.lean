module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20986 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20986_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20986Pattern row20986Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box20986_3_start : Option (Grid 12) := box20986_3_startRows.map Grid.ofRows
private theorem box20986_3_start_eq : (some (angleStart row20986Pattern row20986Cuts (207482242207841, 207851678114774))) = box20986_3_start := by decide +kernel

private def box20986_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_start.bind (run row20986Orientation.signs 30 0x2153904394535481864032109483b0838453804354818453548184305471805150212130321084759273875342532153326063406140213063103210))).map Grid.toRows)
private def box20986_3_gram0_run0 : Option (Grid 12) := box20986_3_gram0_run0Rows.map Grid.ofRows
private theorem box20986_3_gram0_run0_eq : (box20986_3_start.bind (run row20986Orientation.signs 30 0x2153904394535481864032109483b0838453804354818453548184305471805150212130321084759273875342532153326063406140213063103210)) = box20986_3_gram0_run0 := by decide +kernel

private theorem box20986_3_gram0_run : box20986_3_start.bind (run row20986Orientation.signs 30 0x2153904394535481864032109483b0838453804354818453548184305471805150212130321084759273875342532153326063406140213063103210) = box20986_3_gram0_run0 :=
  box20986_3_gram0_run0_eq

private def box20986_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram0_run0 0 0 0 11 (99384862820784) false).map Grid.toRows)
private def box20986_3_gram0_left : Option (Grid 12) := box20986_3_gram0_leftRows.map Grid.ofRows
private theorem box20986_3_gram0_left_eq : splitChild? row20986Orientation.signs box20986_3_gram0_run0 0 0 0 11 (99384862820784) false = box20986_3_gram0_left := by decide +kernel

private def box20986_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram0_run0 0 0 0 11 (99384862820784) true).map Grid.toRows)
private def box20986_3_gram0_right : Option (Grid 12) := box20986_3_gram0_rightRows.map Grid.ofRows
private theorem box20986_3_gram0_right_eq : splitChild? row20986Orientation.signs box20986_3_gram0_run0 0 0 0 11 (99384862820784) true = box20986_3_gram0_right := by decide +kernel

private def box20986_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram0_left.bind (run row20986Orientation.signs 32 0x87b9b597875397b87364975392537642421087b997b8736497538753215376427032502121304210321087b997b87364975387532153764221304210321087b997b873649753875321537642213042103210a0b873642153764221303210))).map Grid.toRows)
private def box20986_3_gram1_run0 : Option (Grid 12) := box20986_3_gram1_run0Rows.map Grid.ofRows
private theorem box20986_3_gram1_run0_eq : (box20986_3_gram0_left.bind (run row20986Orientation.signs 32 0x87b9b597875397b87364975392537642421087b997b8736497538753215376427032502121304210321087b997b87364975387532153764221304210321087b997b873649753875321537642213042103210a0b873642153764221303210)) = box20986_3_gram1_run0 := by decide +kernel

private def box20986_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram1_run0.bind (run row20986Orientation.signs 15 0x87b9b597875397b87364975392537642421087b997b87364975387532153))).map Grid.toRows)
private def box20986_3_gram1_run32 : Option (Grid 12) := box20986_3_gram1_run32Rows.map Grid.ofRows
private theorem box20986_3_gram1_run32_eq : (box20986_3_gram1_run0.bind (run row20986Orientation.signs 15 0x87b9b597875397b87364975392537642421087b997b87364975387532153)) = box20986_3_gram1_run32 := by decide +kernel

private theorem box20986_3_gram1_run : box20986_3_gram0_left.bind (run row20986Orientation.signs 47 0x87b9b597875397b87364975392537642421087b997b8736497538753215376427032502121304210321087b997b87364975387532153764221304210321087b997b873649753875321537642213042103210a0b873642153764221303210) = box20986_3_gram1_run32 :=
  run_from_eq row20986Orientation.signs 32 15 0x87b9b597875397b87364975392537642421087b997b8736497538753215376427032502121304210321087b997b87364975387532153764221304210321087b997b873649753875321537642213042103210a0b873642153764221303210 box20986_3_gram1_run0_eq (box20986_3_gram1_run32_eq)

private def box20986_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram1_run32 0 0 0 11 (45151455173789) false).map Grid.toRows)
private def box20986_3_gram1_left : Option (Grid 12) := box20986_3_gram1_leftRows.map Grid.ofRows
private theorem box20986_3_gram1_left_eq : splitChild? row20986Orientation.signs box20986_3_gram1_run32 0 0 0 11 (45151455173789) false = box20986_3_gram1_left := by decide +kernel

private def box20986_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram1_run32 0 0 0 11 (45151455173789) true).map Grid.toRows)
private def box20986_3_gram1_right : Option (Grid 12) := box20986_3_gram1_rightRows.map Grid.ofRows
private theorem box20986_3_gram1_right_eq : splitChild? row20986Orientation.signs box20986_3_gram1_run32 0 0 0 11 (45151455173789) true = box20986_3_gram1_right := by decide +kernel

private def box20986_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram1_left.bind (run row20986Orientation.signs 5 0xb395b593b540b340b430))).map Grid.toRows)
private def box20986_3_gram2_run0 : Option (Grid 12) := box20986_3_gram2_run0Rows.map Grid.ofRows
private theorem box20986_3_gram2_run0_eq : (box20986_3_gram1_left.bind (run row20986Orientation.signs 5 0xb395b593b540b340b430)) = box20986_3_gram2_run0 := by decide +kernel

private theorem box20986_3_gram2_run : box20986_3_gram1_left.bind (run row20986Orientation.signs 5 0xb395b593b540b340b430) = box20986_3_gram2_run0 :=
  box20986_3_gram2_run0_eq

def box20986_3_gram2 : Tree 12 := .close 5 0xb395b593b540b340b430
private theorem box20986_3_gram2_checked : box20986_3_gram2.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box20986_3_gram2_run (by decide +kernel)

private def box20986_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram1_right.bind (run row20986Orientation.signs 15 0x97b887b997b887b997b887b997b887b997b887b997b887b997b887b997b8))).map Grid.toRows)
private def box20986_3_gram3_run0 : Option (Grid 12) := box20986_3_gram3_run0Rows.map Grid.ofRows
private theorem box20986_3_gram3_run0_eq : (box20986_3_gram1_right.bind (run row20986Orientation.signs 15 0x97b887b997b887b997b887b997b887b997b887b997b887b997b887b997b8)) = box20986_3_gram3_run0 := by decide +kernel

private theorem box20986_3_gram3_run : box20986_3_gram1_right.bind (run row20986Orientation.signs 15 0x97b887b997b887b997b887b997b887b997b887b997b887b997b887b997b8) = box20986_3_gram3_run0 :=
  box20986_3_gram3_run0_eq

private def box20986_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram3_run0 0 0 0 7 (85622088025045) false).map Grid.toRows)
private def box20986_3_gram3_left : Option (Grid 12) := box20986_3_gram3_leftRows.map Grid.ofRows
private theorem box20986_3_gram3_left_eq : splitChild? row20986Orientation.signs box20986_3_gram3_run0 0 0 0 7 (85622088025045) false = box20986_3_gram3_left := by decide +kernel

private def box20986_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram3_run0 0 0 0 7 (85622088025045) true).map Grid.toRows)
private def box20986_3_gram3_right : Option (Grid 12) := box20986_3_gram3_rightRows.map Grid.ofRows
private theorem box20986_3_gram3_right_eq : splitChild? row20986Orientation.signs box20986_3_gram3_run0 0 0 0 7 (85622088025045) true = box20986_3_gram3_right := by decide +kernel

private def box20986_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_3_gram4_run0 : Option (Grid 12) := box20986_3_gram4_run0Rows.map Grid.ofRows
private theorem box20986_3_gram4_run0_eq : (box20986_3_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_3_gram4_run0 := by decide +kernel

private theorem box20986_3_gram4_run : box20986_3_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_3_gram4_run0 :=
  box20986_3_gram4_run0_eq

def box20986_3_gram4 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_3_gram4_checked : box20986_3_gram4.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box20986_3_gram4_run (by decide +kernel)

private def box20986_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram3_right.bind (run row20986Orientation.signs 32 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9a0b986a997b896a8a79890b75387a486b385b47571848674a0b3b593a083927396729072a7b987b997b8a3b8b38587b997b8b597975387537364b37076407140))).map Grid.toRows)
private def box20986_3_gram5_run0 : Option (Grid 12) := box20986_3_gram5_run0Rows.map Grid.ofRows
private theorem box20986_3_gram5_run0_eq : (box20986_3_gram3_right.bind (run row20986Orientation.signs 32 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9a0b986a997b896a8a79890b75387a486b385b47571848674a0b3b593a083927396729072a7b987b997b8a3b8b38587b997b8b597975387537364b37076407140)) = box20986_3_gram5_run0 := by decide +kernel

private def box20986_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram5_run0.bind (run row20986Orientation.signs 17 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9))).map Grid.toRows)
private def box20986_3_gram5_run32 : Option (Grid 12) := box20986_3_gram5_run32Rows.map Grid.ofRows
private theorem box20986_3_gram5_run32_eq : (box20986_3_gram5_run0.bind (run row20986Orientation.signs 17 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9)) = box20986_3_gram5_run32 := by decide +kernel

private theorem box20986_3_gram5_run : box20986_3_gram3_right.bind (run row20986Orientation.signs 49 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9a0b986a997b896a8a79890b75387a486b385b47571848674a0b3b593a083927396729072a7b987b997b8a3b8b38587b997b8b597975387537364b37076407140) = box20986_3_gram5_run32 :=
  run_from_eq row20986Orientation.signs 32 17 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9a0b986a997b896a8a79890b75387a486b385b47571848674a0b3b593a083927396729072a7b987b997b8a3b8b38587b997b8b597975387537364b37076407140 box20986_3_gram5_run0_eq (box20986_3_gram5_run32_eq)

def box20986_3_gram5 : Tree 12 := .close 49 0x10a6a176a0767684a1847184a7648453a143709260727681a4b0a3b0a460a7b987b9a0b986a997b896a8a79890b75387a486b385b47571848674a0b3b593a083927396729072a7b987b997b8a3b8b38587b997b8b597975387537364b37076407140
private theorem box20986_3_gram5_checked : box20986_3_gram5.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box20986_3_gram5_run (by decide +kernel)

def box20986_3_gram3 : Tree 12 := .split 15 0x97b887b997b887b997b887b997b887b997b887b997b887b997b887b997b8 0 7 (85622088025045) box20986_3_gram4 box20986_3_gram5
private theorem box20986_3_gram3_checked : box20986_3_gram3.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box20986_3_gram3_run box20986_3_gram3_left_eq box20986_3_gram3_right_eq box20986_3_gram4_checked box20986_3_gram5_checked

def box20986_3_gram1 : Tree 12 := .split 47 0x87b9b597875397b87364975392537642421087b997b8736497538753215376427032502121304210321087b997b87364975387532153764221304210321087b997b873649753875321537642213042103210a0b873642153764221303210 0 11 (45151455173789) box20986_3_gram2 box20986_3_gram3
private theorem box20986_3_gram1_checked : box20986_3_gram1.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box20986_3_gram1_run box20986_3_gram1_left_eq box20986_3_gram1_right_eq box20986_3_gram2_checked box20986_3_gram3_checked

private def box20986_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram0_right.bind (run row20986Orientation.signs 27 0x97538753925387b997b8736421537642703250214210321087b997b89753875321532130321073642153764221303210215321303210))).map Grid.toRows)
private def box20986_3_gram6_run0 : Option (Grid 12) := box20986_3_gram6_run0Rows.map Grid.ofRows
private theorem box20986_3_gram6_run0_eq : (box20986_3_gram0_right.bind (run row20986Orientation.signs 27 0x97538753925387b997b8736421537642703250214210321087b997b89753875321532130321073642153764221303210215321303210)) = box20986_3_gram6_run0 := by decide +kernel

private theorem box20986_3_gram6_run : box20986_3_gram0_right.bind (run row20986Orientation.signs 27 0x97538753925387b997b8736421537642703250214210321087b997b89753875321532130321073642153764221303210215321303210) = box20986_3_gram6_run0 :=
  box20986_3_gram6_run0_eq

private def box20986_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram6_run0 0 0 0 11 (153618270467779) false).map Grid.toRows)
private def box20986_3_gram6_left : Option (Grid 12) := box20986_3_gram6_leftRows.map Grid.ofRows
private theorem box20986_3_gram6_left_eq : splitChild? row20986Orientation.signs box20986_3_gram6_run0 0 0 0 11 (153618270467779) false = box20986_3_gram6_left := by decide +kernel

private def box20986_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram6_run0 0 0 0 11 (153618270467779) true).map Grid.toRows)
private def box20986_3_gram6_right : Option (Grid 12) := box20986_3_gram6_rightRows.map Grid.ofRows
private theorem box20986_3_gram6_right_eq : splitChild? row20986Orientation.signs box20986_3_gram6_run0 0 0 0 11 (153618270467779) true = box20986_3_gram6_right := by decide +kernel

private def box20986_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram6_left.bind (run row20986Orientation.signs 6 0x87b997b887b997b887b997b8))).map Grid.toRows)
private def box20986_3_gram7_run0 : Option (Grid 12) := box20986_3_gram7_run0Rows.map Grid.ofRows
private theorem box20986_3_gram7_run0_eq : (box20986_3_gram6_left.bind (run row20986Orientation.signs 6 0x87b997b887b997b887b997b8)) = box20986_3_gram7_run0 := by decide +kernel

private theorem box20986_3_gram7_run : box20986_3_gram6_left.bind (run row20986Orientation.signs 6 0x87b997b887b997b887b997b8) = box20986_3_gram7_run0 :=
  box20986_3_gram7_run0_eq

private def box20986_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram7_run0 0 0 0 7 (85622088025045) false).map Grid.toRows)
private def box20986_3_gram7_left : Option (Grid 12) := box20986_3_gram7_leftRows.map Grid.ofRows
private theorem box20986_3_gram7_left_eq : splitChild? row20986Orientation.signs box20986_3_gram7_run0 0 0 0 7 (85622088025045) false = box20986_3_gram7_left := by decide +kernel

private def box20986_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram7_run0 0 0 0 7 (85622088025045) true).map Grid.toRows)
private def box20986_3_gram7_right : Option (Grid 12) := box20986_3_gram7_rightRows.map Grid.ofRows
private theorem box20986_3_gram7_right_eq : splitChild? row20986Orientation.signs box20986_3_gram7_run0 0 0 0 7 (85622088025045) true = box20986_3_gram7_right := by decide +kernel

private def box20986_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram7_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_3_gram8_run0 : Option (Grid 12) := box20986_3_gram8_run0Rows.map Grid.ofRows
private theorem box20986_3_gram8_run0_eq : (box20986_3_gram7_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_3_gram8_run0 := by decide +kernel

private theorem box20986_3_gram8_run : box20986_3_gram7_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_3_gram8_run0 :=
  box20986_3_gram8_run0_eq

def box20986_3_gram8 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_3_gram8_checked : box20986_3_gram8.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box20986_3_gram8_run (by decide +kernel)

private def box20986_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram7_right.bind (run row20986Orientation.signs 18 0x98a68674967287b986a997b896a886749273967287b997b887b997b89753875373647640))).map Grid.toRows)
private def box20986_3_gram9_run0 : Option (Grid 12) := box20986_3_gram9_run0Rows.map Grid.ofRows
private theorem box20986_3_gram9_run0_eq : (box20986_3_gram7_right.bind (run row20986Orientation.signs 18 0x98a68674967287b986a997b896a886749273967287b997b887b997b89753875373647640)) = box20986_3_gram9_run0 := by decide +kernel

private theorem box20986_3_gram9_run : box20986_3_gram7_right.bind (run row20986Orientation.signs 18 0x98a68674967287b986a997b896a886749273967287b997b887b997b89753875373647640) = box20986_3_gram9_run0 :=
  box20986_3_gram9_run0_eq

def box20986_3_gram9 : Tree 12 := .close 18 0x98a68674967287b986a997b896a886749273967287b997b887b997b89753875373647640
private theorem box20986_3_gram9_checked : box20986_3_gram9.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box20986_3_gram9_run (by decide +kernel)

def box20986_3_gram7 : Tree 12 := .split 6 0x87b997b887b997b887b997b8 0 7 (85622088025045) box20986_3_gram8 box20986_3_gram9
private theorem box20986_3_gram7_checked : box20986_3_gram7.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box20986_3_gram7_run box20986_3_gram7_left_eq box20986_3_gram7_right_eq box20986_3_gram8_checked box20986_3_gram9_checked

private def box20986_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram6_right.bind (run row20986Orientation.signs 15 0x87b997b887b997b887b997b887b997b887b997b887b997b887b997b870b8))).map Grid.toRows)
private def box20986_3_gram10_run0 : Option (Grid 12) := box20986_3_gram10_run0Rows.map Grid.ofRows
private theorem box20986_3_gram10_run0_eq : (box20986_3_gram6_right.bind (run row20986Orientation.signs 15 0x87b997b887b997b887b997b887b997b887b997b887b997b887b997b870b8)) = box20986_3_gram10_run0 := by decide +kernel

private theorem box20986_3_gram10_run : box20986_3_gram6_right.bind (run row20986Orientation.signs 15 0x87b997b887b997b887b997b887b997b887b997b887b997b887b997b870b8) = box20986_3_gram10_run0 :=
  box20986_3_gram10_run0_eq

private def box20986_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram10_run0 0 0 0 7 (91765695283768) false).map Grid.toRows)
private def box20986_3_gram10_left : Option (Grid 12) := box20986_3_gram10_leftRows.map Grid.ofRows
private theorem box20986_3_gram10_left_eq : splitChild? row20986Orientation.signs box20986_3_gram10_run0 0 0 0 7 (91765695283768) false = box20986_3_gram10_left := by decide +kernel

private def box20986_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_3_gram10_run0 0 0 0 7 (91765695283768) true).map Grid.toRows)
private def box20986_3_gram10_right : Option (Grid 12) := box20986_3_gram10_rightRows.map Grid.ofRows
private theorem box20986_3_gram10_right_eq : splitChild? row20986Orientation.signs box20986_3_gram10_run0 0 0 0 7 (91765695283768) true = box20986_3_gram10_right := by decide +kernel

private def box20986_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram10_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_3_gram11_run0 : Option (Grid 12) := box20986_3_gram11_run0Rows.map Grid.ofRows
private theorem box20986_3_gram11_run0_eq : (box20986_3_gram10_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_3_gram11_run0 := by decide +kernel

private theorem box20986_3_gram11_run : box20986_3_gram10_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_3_gram11_run0 :=
  box20986_3_gram11_run0_eq

def box20986_3_gram11 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_3_gram11_checked : box20986_3_gram11.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box20986_3_gram11_run (by decide +kernel)

private def box20986_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_3_gram10_right.bind (run row20986Orientation.signs 24 0x312032b7b385b5938573b230b32087b997b8b387b28782739753875387b997b87364b573975387536340736460727640))).map Grid.toRows)
private def box20986_3_gram12_run0 : Option (Grid 12) := box20986_3_gram12_run0Rows.map Grid.ofRows
private theorem box20986_3_gram12_run0_eq : (box20986_3_gram10_right.bind (run row20986Orientation.signs 24 0x312032b7b385b5938573b230b32087b997b8b387b28782739753875387b997b87364b573975387536340736460727640)) = box20986_3_gram12_run0 := by decide +kernel

private theorem box20986_3_gram12_run : box20986_3_gram10_right.bind (run row20986Orientation.signs 24 0x312032b7b385b5938573b230b32087b997b8b387b28782739753875387b997b87364b573975387536340736460727640) = box20986_3_gram12_run0 :=
  box20986_3_gram12_run0_eq

def box20986_3_gram12 : Tree 12 := .close 24 0x312032b7b385b5938573b230b32087b997b8b387b28782739753875387b997b87364b573975387536340736460727640
private theorem box20986_3_gram12_checked : box20986_3_gram12.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box20986_3_gram12_run (by decide +kernel)

def box20986_3_gram10 : Tree 12 := .split 15 0x87b997b887b997b887b997b887b997b887b997b887b997b887b997b870b8 0 7 (91765695283768) box20986_3_gram11 box20986_3_gram12
private theorem box20986_3_gram10_checked : box20986_3_gram10.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box20986_3_gram10_run box20986_3_gram10_left_eq box20986_3_gram10_right_eq box20986_3_gram11_checked box20986_3_gram12_checked

def box20986_3_gram6 : Tree 12 := .split 27 0x97538753925387b997b8736421537642703250214210321087b997b89753875321532130321073642153764221303210215321303210 0 11 (153618270467779) box20986_3_gram7 box20986_3_gram10
private theorem box20986_3_gram6_checked : box20986_3_gram6.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box20986_3_gram6_run box20986_3_gram6_left_eq box20986_3_gram6_right_eq box20986_3_gram7_checked box20986_3_gram10_checked

def box20986_3_gram0 : Tree 12 := .split 30 0x2153904394535481864032109483b0838453804354818453548184305471805150212130321084759273875342532153326063406140213063103210 0 11 (99384862820784) box20986_3_gram1 box20986_3_gram6
private theorem box20986_3_gram0_checked : box20986_3_gram0.checkToFrom row20986Orientation.signs (fun _ => false) box20986_3_start = true :=
  Tree.checkToFrom_split_eq box20986_3_gram0_run box20986_3_gram0_left_eq box20986_3_gram0_right_eq box20986_3_gram1_checked box20986_3_gram6_checked

def box20986_3 : CoherenceTree 12 := .box box20986_3_gram0

theorem box20986_3_checked : box20986_3.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20986Pattern) (s := row20986Orientation.signs) (cuts := row20986Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box20986_3_gram0)
    box20986_3_start_eq box20986_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
