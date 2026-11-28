module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11156_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11156_6_start : Option (Grid 12) := box11156_6_startRows.map Grid.ofRows
private theorem box11156_6_start_eq : (some (angleStart row11156Pattern row11156Cuts (206004498580110, 206373934487043))) = box11156_6_start := by decide +kernel

private def box11156_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_start.bind (run row11156Orientation.signs 2 0x87a9a042))).map Grid.toRows)
private def box11156_6_gram0_run0 : Option (Grid 12) := box11156_6_gram0_run0Rows.map Grid.ofRows
private theorem box11156_6_gram0_run0_eq : (box11156_6_start.bind (run row11156Orientation.signs 2 0x87a9a042)) = box11156_6_gram0_run0 := by decide +kernel

private theorem box11156_6_gram0_run : box11156_6_start.bind (run row11156Orientation.signs 2 0x87a9a042) = box11156_6_gram0_run0 :=
  box11156_6_gram0_run0_eq

private def box11156_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram0_run0 0 0 3 6 (113219021286510) false).map Grid.toRows)
private def box11156_6_gram0_left : Option (Grid 12) := box11156_6_gram0_leftRows.map Grid.ofRows
private theorem box11156_6_gram0_left_eq : splitChild? row11156Orientation.signs box11156_6_gram0_run0 0 0 3 6 (113219021286510) false = box11156_6_gram0_left := by decide +kernel

private def box11156_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram0_run0 0 0 3 6 (113219021286510) true).map Grid.toRows)
private def box11156_6_gram0_right : Option (Grid 12) := box11156_6_gram0_rightRows.map Grid.ofRows
private theorem box11156_6_gram0_right_eq : splitChild? row11156Orientation.signs box11156_6_gram0_run0 0 0 3 6 (113219021286510) true = box11156_6_gram0_right := by decide +kernel

private theorem box11156_6_gram1_run : box11156_6_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram0_left

private def box11156_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram0_left 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11156_6_gram1_left : Option (Grid 12) := box11156_6_gram1_leftRows.map Grid.ofRows
private theorem box11156_6_gram1_left_eq : splitChild? row11156Orientation.signs box11156_6_gram0_left 0 0 3 4 (101688156262597) false = box11156_6_gram1_left := by decide +kernel

private def box11156_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram0_left 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11156_6_gram1_right : Option (Grid 12) := box11156_6_gram1_rightRows.map Grid.ofRows
private theorem box11156_6_gram1_right_eq : splitChild? row11156Orientation.signs box11156_6_gram0_left 0 0 3 4 (101688156262597) true = box11156_6_gram1_right := by decide +kernel

private def box11156_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11156_6_gram2_run0 : Option (Grid 12) := box11156_6_gram2_run0Rows.map Grid.ofRows
private theorem box11156_6_gram2_run0_eq : (box11156_6_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_6_gram2_run0 := by decide +kernel

private theorem box11156_6_gram2_run : box11156_6_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_6_gram2_run0 :=
  box11156_6_gram2_run0_eq

private def box11156_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram2_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box11156_6_gram2_left : Option (Grid 12) := box11156_6_gram2_leftRows.map Grid.ofRows
private theorem box11156_6_gram2_left_eq : splitChild? row11156Orientation.signs box11156_6_gram2_run0 0 0 3 6 (66641564686244) false = box11156_6_gram2_left := by decide +kernel

private def box11156_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram2_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box11156_6_gram2_right : Option (Grid 12) := box11156_6_gram2_rightRows.map Grid.ofRows
private theorem box11156_6_gram2_right_eq : splitChild? row11156Orientation.signs box11156_6_gram2_run0 0 0 3 6 (66641564686244) true = box11156_6_gram2_right := by decide +kernel

private theorem box11156_6_gram3_run : box11156_6_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram2_left

private def box11156_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram2_left 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11156_6_gram3_left : Option (Grid 12) := box11156_6_gram3_leftRows.map Grid.ofRows
private theorem box11156_6_gram3_left_eq : splitChild? row11156Orientation.signs box11156_6_gram2_left 0 0 3 4 (60876132174287) false = box11156_6_gram3_left := by decide +kernel

private def box11156_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram2_left 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11156_6_gram3_right : Option (Grid 12) := box11156_6_gram3_rightRows.map Grid.ofRows
private theorem box11156_6_gram3_right_eq : splitChild? row11156Orientation.signs box11156_6_gram2_left 0 0 3 4 (60876132174287) true = box11156_6_gram3_right := by decide +kernel

private def box11156_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram3_left.bind (run row11156Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11156_6_gram4_run0 : Option (Grid 12) := box11156_6_gram4_run0Rows.map Grid.ofRows
private theorem box11156_6_gram4_run0_eq : (box11156_6_gram3_left.bind (run row11156Orientation.signs 2 0x32404031)) = box11156_6_gram4_run0 := by decide +kernel

private theorem box11156_6_gram4_run : box11156_6_gram3_left.bind (run row11156Orientation.signs 2 0x32404031) = box11156_6_gram4_run0 :=
  box11156_6_gram4_run0_eq

private def box11156_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram4_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box11156_6_gram4_left : Option (Grid 12) := box11156_6_gram4_leftRows.map Grid.ofRows
private theorem box11156_6_gram4_left_eq : splitChild? row11156Orientation.signs box11156_6_gram4_run0 0 0 3 6 (43352836386111) false = box11156_6_gram4_left := by decide +kernel

private def box11156_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram4_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box11156_6_gram4_right : Option (Grid 12) := box11156_6_gram4_rightRows.map Grid.ofRows
private theorem box11156_6_gram4_right_eq : splitChild? row11156Orientation.signs box11156_6_gram4_run0 0 0 3 6 (43352836386111) true = box11156_6_gram4_right := by decide +kernel

private def box11156_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram4_left.bind (run row11156Orientation.signs 32 0x439884b5b4a5b873b342321054bab4a54263216354bab4a5b4322130321054bab4a542632163b4322130321054ba42632163b4322130321042632163326021409364406360326031))).map Grid.toRows)
private def box11156_6_gram5_run0 : Option (Grid 12) := box11156_6_gram5_run0Rows.map Grid.ofRows
private theorem box11156_6_gram5_run0_eq : (box11156_6_gram4_left.bind (run row11156Orientation.signs 32 0x439884b5b4a5b873b342321054bab4a54263216354bab4a5b4322130321054bab4a542632163b4322130321054ba42632163b4322130321042632163326021409364406360326031)) = box11156_6_gram5_run0 := by decide +kernel

private def box11156_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram5_run0.bind (run row11156Orientation.signs 4 0x439884b5b4a5b873))).map Grid.toRows)
private def box11156_6_gram5_run32 : Option (Grid 12) := box11156_6_gram5_run32Rows.map Grid.ofRows
private theorem box11156_6_gram5_run32_eq : (box11156_6_gram5_run0.bind (run row11156Orientation.signs 4 0x439884b5b4a5b873)) = box11156_6_gram5_run32 := by decide +kernel

private theorem box11156_6_gram5_run : box11156_6_gram4_left.bind (run row11156Orientation.signs 36 0x439884b5b4a5b873b342321054bab4a54263216354bab4a5b4322130321054bab4a542632163b4322130321054ba42632163b4322130321042632163326021409364406360326031) = box11156_6_gram5_run32 :=
  run_from_eq row11156Orientation.signs 32 4 0x439884b5b4a5b873b342321054bab4a54263216354bab4a5b4322130321054bab4a542632163b4322130321054ba42632163b4322130321042632163326021409364406360326031 box11156_6_gram5_run0_eq (box11156_6_gram5_run32_eq)

def box11156_6_gram5 : Tree 12 := .close 36 0x439884b5b4a5b873b342321054bab4a54263216354bab4a5b4322130321054bab4a542632163b4322130321054ba42632163b4322130321042632163326021409364406360326031
private theorem box11156_6_gram5_checked : box11156_6_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram5_run (by decide +kernel)

private def box11156_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram4_right.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_6_gram6_run0 : Option (Grid 12) := box11156_6_gram6_run0Rows.map Grid.ofRows
private theorem box11156_6_gram6_run0_eq : (box11156_6_gram4_right.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_6_gram6_run0 := by decide +kernel

private theorem box11156_6_gram6_run : box11156_6_gram4_right.bind (run row11156Orientation.signs 2 0x91439364) = box11156_6_gram6_run0 :=
  box11156_6_gram6_run0_eq

private def box11156_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram6_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11156_6_gram6_left : Option (Grid 12) := box11156_6_gram6_leftRows.map Grid.ofRows
private theorem box11156_6_gram6_left_eq : splitChild? row11156Orientation.signs box11156_6_gram6_run0 0 0 3 4 (40470120130132) false = box11156_6_gram6_left := by decide +kernel

private def box11156_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram6_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11156_6_gram6_right : Option (Grid 12) := box11156_6_gram6_rightRows.map Grid.ofRows
private theorem box11156_6_gram6_right_eq : splitChild? row11156Orientation.signs box11156_6_gram6_run0 0 0 3 4 (40470120130132) true = box11156_6_gram6_right := by decide +kernel

private def box11156_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram6_left.bind (run row11156Orientation.signs 13 0xa643a631a398a310a198a09891439043a3949364814390414031))).map Grid.toRows)
private def box11156_6_gram7_run0 : Option (Grid 12) := box11156_6_gram7_run0Rows.map Grid.ofRows
private theorem box11156_6_gram7_run0_eq : (box11156_6_gram6_left.bind (run row11156Orientation.signs 13 0xa643a631a398a310a198a09891439043a3949364814390414031)) = box11156_6_gram7_run0 := by decide +kernel

private theorem box11156_6_gram7_run : box11156_6_gram6_left.bind (run row11156Orientation.signs 13 0xa643a631a398a310a198a09891439043a3949364814390414031) = box11156_6_gram7_run0 :=
  box11156_6_gram7_run0_eq

def box11156_6_gram7 : Tree 12 := .close 13 0xa643a631a398a310a198a09891439043a3949364814390414031
private theorem box11156_6_gram7_checked : box11156_6_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram7_run (by decide +kernel)

private def box11156_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram6_right.bind (run row11156Orientation.signs 15 0xa341a130a398a084a3418490a340a14090a8a09893649043a04190414031))).map Grid.toRows)
private def box11156_6_gram8_run0 : Option (Grid 12) := box11156_6_gram8_run0Rows.map Grid.ofRows
private theorem box11156_6_gram8_run0_eq : (box11156_6_gram6_right.bind (run row11156Orientation.signs 15 0xa341a130a398a084a3418490a340a14090a8a09893649043a04190414031)) = box11156_6_gram8_run0 := by decide +kernel

private theorem box11156_6_gram8_run : box11156_6_gram6_right.bind (run row11156Orientation.signs 15 0xa341a130a398a084a3418490a340a14090a8a09893649043a04190414031) = box11156_6_gram8_run0 :=
  box11156_6_gram8_run0_eq

def box11156_6_gram8 : Tree 12 := .close 15 0xa341a130a398a084a3418490a340a14090a8a09893649043a04190414031
private theorem box11156_6_gram8_checked : box11156_6_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram8_run (by decide +kernel)

def box11156_6_gram6 : Tree 12 := .split 2 0x91439364 3 4 (40470120130132) box11156_6_gram7 box11156_6_gram8
private theorem box11156_6_gram6_checked : box11156_6_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram6_run box11156_6_gram6_left_eq box11156_6_gram6_right_eq box11156_6_gram7_checked box11156_6_gram8_checked

def box11156_6_gram4 : Tree 12 := .split 2 0x32404031 3 6 (43352836386111) box11156_6_gram5 box11156_6_gram6
private theorem box11156_6_gram4_checked : box11156_6_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram4_run box11156_6_gram4_left_eq box11156_6_gram4_right_eq box11156_6_gram5_checked box11156_6_gram6_checked

private def box11156_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram3_right.bind (run row11156Orientation.signs 6 0xa142b43232409364a3424031))).map Grid.toRows)
private def box11156_6_gram9_run0 : Option (Grid 12) := box11156_6_gram9_run0Rows.map Grid.ofRows
private theorem box11156_6_gram9_run0_eq : (box11156_6_gram3_right.bind (run row11156Orientation.signs 6 0xa142b43232409364a3424031)) = box11156_6_gram9_run0 := by decide +kernel

private theorem box11156_6_gram9_run : box11156_6_gram3_right.bind (run row11156Orientation.signs 6 0xa142b43232409364a3424031) = box11156_6_gram9_run0 :=
  box11156_6_gram9_run0_eq

private def box11156_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram9_run0 0 0 3 6 (43352836386111) false).map Grid.toRows)
private def box11156_6_gram9_left : Option (Grid 12) := box11156_6_gram9_leftRows.map Grid.ofRows
private theorem box11156_6_gram9_left_eq : splitChild? row11156Orientation.signs box11156_6_gram9_run0 0 0 3 6 (43352836386111) false = box11156_6_gram9_left := by decide +kernel

private def box11156_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram9_run0 0 0 3 6 (43352836386111) true).map Grid.toRows)
private def box11156_6_gram9_right : Option (Grid 12) := box11156_6_gram9_rightRows.map Grid.ofRows
private theorem box11156_6_gram9_right_eq : splitChild? row11156Orientation.signs box11156_6_gram9_run0 0 0 3 6 (43352836386111) true = box11156_6_gram9_right := by decide +kernel

private def box11156_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram9_left.bind (run row11156Orientation.signs 5 0xb4a5a14254ba93642163))).map Grid.toRows)
private def box11156_6_gram10_run0 : Option (Grid 12) := box11156_6_gram10_run0Rows.map Grid.ofRows
private theorem box11156_6_gram10_run0_eq : (box11156_6_gram9_left.bind (run row11156Orientation.signs 5 0xb4a5a14254ba93642163)) = box11156_6_gram10_run0 := by decide +kernel

private theorem box11156_6_gram10_run : box11156_6_gram9_left.bind (run row11156Orientation.signs 5 0xb4a5a14254ba93642163) = box11156_6_gram10_run0 :=
  box11156_6_gram10_run0_eq

private def box11156_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram10_run0 0 0 3 4 (81282144218442) false).map Grid.toRows)
private def box11156_6_gram10_left : Option (Grid 12) := box11156_6_gram10_leftRows.map Grid.ofRows
private theorem box11156_6_gram10_left_eq : splitChild? row11156Orientation.signs box11156_6_gram10_run0 0 0 3 4 (81282144218442) false = box11156_6_gram10_left := by decide +kernel

private def box11156_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram10_run0 0 0 3 4 (81282144218442) true).map Grid.toRows)
private def box11156_6_gram10_right : Option (Grid 12) := box11156_6_gram10_rightRows.map Grid.ofRows
private theorem box11156_6_gram10_right_eq : splitChild? row11156Orientation.signs box11156_6_gram10_run0 0 0 3 4 (81282144218442) true = box11156_6_gram10_right := by decide +kernel

private def box11156_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram10_left.bind (run row11156Orientation.signs 16 0x50a4a084849380435042849054ba93a89364849342639043b432a34190414031))).map Grid.toRows)
private def box11156_6_gram11_run0 : Option (Grid 12) := box11156_6_gram11_run0Rows.map Grid.ofRows
private theorem box11156_6_gram11_run0_eq : (box11156_6_gram10_left.bind (run row11156Orientation.signs 16 0x50a4a084849380435042849054ba93a89364849342639043b432a34190414031)) = box11156_6_gram11_run0 := by decide +kernel

private theorem box11156_6_gram11_run : box11156_6_gram10_left.bind (run row11156Orientation.signs 16 0x50a4a084849380435042849054ba93a89364849342639043b432a34190414031) = box11156_6_gram11_run0 :=
  box11156_6_gram11_run0_eq

def box11156_6_gram11 : Tree 12 := .close 16 0x50a4a084849380435042849054ba93a89364849342639043b432a34190414031
private theorem box11156_6_gram11_checked : box11156_6_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram11_run (by decide +kernel)

private def box11156_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram10_right.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904390414031))).map Grid.toRows)
private def box11156_6_gram12_run0 : Option (Grid 12) := box11156_6_gram12_run0Rows.map Grid.ofRows
private theorem box11156_6_gram12_run0_eq : (box11156_6_gram10_right.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904390414031)) = box11156_6_gram12_run0 := by decide +kernel

private theorem box11156_6_gram12_run : box11156_6_gram10_right.bind (run row11156Orientation.signs 8 0xa398a341a340a140a098904390414031) = box11156_6_gram12_run0 :=
  box11156_6_gram12_run0_eq

def box11156_6_gram12 : Tree 12 := .close 8 0xa398a341a340a140a098904390414031
private theorem box11156_6_gram12_checked : box11156_6_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram12_run (by decide +kernel)

def box11156_6_gram10 : Tree 12 := .split 5 0xb4a5a14254ba93642163 3 4 (81282144218442) box11156_6_gram11 box11156_6_gram12
private theorem box11156_6_gram10_checked : box11156_6_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram10_run box11156_6_gram10_left_eq box11156_6_gram10_right_eq box11156_6_gram11_checked box11156_6_gram12_checked

private def box11156_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram9_right.bind (run row11156Orientation.signs 5 0x92439362924393626031))).map Grid.toRows)
private def box11156_6_gram13_run0 : Option (Grid 12) := box11156_6_gram13_run0Rows.map Grid.ofRows
private theorem box11156_6_gram13_run0_eq : (box11156_6_gram9_right.bind (run row11156Orientation.signs 5 0x92439362924393626031)) = box11156_6_gram13_run0 := by decide +kernel

private theorem box11156_6_gram13_run : box11156_6_gram9_right.bind (run row11156Orientation.signs 5 0x92439362924393626031) = box11156_6_gram13_run0 :=
  box11156_6_gram13_run0_eq

private def box11156_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram13_run0 0 0 3 4 (81282144218442) false).map Grid.toRows)
private def box11156_6_gram13_left : Option (Grid 12) := box11156_6_gram13_leftRows.map Grid.ofRows
private theorem box11156_6_gram13_left_eq : splitChild? row11156Orientation.signs box11156_6_gram13_run0 0 0 3 4 (81282144218442) false = box11156_6_gram13_left := by decide +kernel

private def box11156_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram13_run0 0 0 3 4 (81282144218442) true).map Grid.toRows)
private def box11156_6_gram13_right : Option (Grid 12) := box11156_6_gram13_rightRows.map Grid.ofRows
private theorem box11156_6_gram13_right_eq : splitChild? row11156Orientation.signs box11156_6_gram13_run0 0 0 3 4 (81282144218442) true = box11156_6_gram13_right := by decide +kernel

private def box11156_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram13_left.bind (run row11156Orientation.signs 14 0xa341a130a398a340a140a0989364904390626032a341a04190414031))).map Grid.toRows)
private def box11156_6_gram14_run0 : Option (Grid 12) := box11156_6_gram14_run0Rows.map Grid.ofRows
private theorem box11156_6_gram14_run0_eq : (box11156_6_gram13_left.bind (run row11156Orientation.signs 14 0xa341a130a398a340a140a0989364904390626032a341a04190414031)) = box11156_6_gram14_run0 := by decide +kernel

private theorem box11156_6_gram14_run : box11156_6_gram13_left.bind (run row11156Orientation.signs 14 0xa341a130a398a340a140a0989364904390626032a341a04190414031) = box11156_6_gram14_run0 :=
  box11156_6_gram14_run0_eq

def box11156_6_gram14 : Tree 12 := .close 14 0xa341a130a398a340a140a0989364904390626032a341a04190414031
private theorem box11156_6_gram14_checked : box11156_6_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram14_run (by decide +kernel)

private def box11156_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram13_right.bind (run row11156Orientation.signs 16 0xa983a943a341a14093a8a398a098936490439062a3426032a341a04190414031))).map Grid.toRows)
private def box11156_6_gram15_run0 : Option (Grid 12) := box11156_6_gram15_run0Rows.map Grid.ofRows
private theorem box11156_6_gram15_run0_eq : (box11156_6_gram13_right.bind (run row11156Orientation.signs 16 0xa983a943a341a14093a8a398a098936490439062a3426032a341a04190414031)) = box11156_6_gram15_run0 := by decide +kernel

private theorem box11156_6_gram15_run : box11156_6_gram13_right.bind (run row11156Orientation.signs 16 0xa983a943a341a14093a8a398a098936490439062a3426032a341a04190414031) = box11156_6_gram15_run0 :=
  box11156_6_gram15_run0_eq

def box11156_6_gram15 : Tree 12 := .close 16 0xa983a943a341a14093a8a398a098936490439062a3426032a341a04190414031
private theorem box11156_6_gram15_checked : box11156_6_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram15_run (by decide +kernel)

def box11156_6_gram13 : Tree 12 := .split 5 0x92439362924393626031 3 4 (81282144218442) box11156_6_gram14 box11156_6_gram15
private theorem box11156_6_gram13_checked : box11156_6_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram13_run box11156_6_gram13_left_eq box11156_6_gram13_right_eq box11156_6_gram14_checked box11156_6_gram15_checked

def box11156_6_gram9 : Tree 12 := .split 6 0xa142b43232409364a3424031 3 6 (43352836386111) box11156_6_gram10 box11156_6_gram13
private theorem box11156_6_gram9_checked : box11156_6_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram9_run box11156_6_gram9_left_eq box11156_6_gram9_right_eq box11156_6_gram10_checked box11156_6_gram13_checked

def box11156_6_gram3 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11156_6_gram4 box11156_6_gram9
private theorem box11156_6_gram3_checked : box11156_6_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram3_run box11156_6_gram3_left_eq box11156_6_gram3_right_eq box11156_6_gram4_checked box11156_6_gram9_checked

private theorem box11156_6_gram16_run : box11156_6_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram2_right

private def box11156_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram2_right 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11156_6_gram16_left : Option (Grid 12) := box11156_6_gram16_leftRows.map Grid.ofRows
private theorem box11156_6_gram16_left_eq : splitChild? row11156Orientation.signs box11156_6_gram2_right 0 0 3 4 (60876132174287) false = box11156_6_gram16_left := by decide +kernel

private def box11156_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram2_right 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11156_6_gram16_right : Option (Grid 12) := box11156_6_gram16_rightRows.map Grid.ofRows
private theorem box11156_6_gram16_right_eq : splitChild? row11156Orientation.signs box11156_6_gram2_right 0 0 3 4 (60876132174287) true = box11156_6_gram16_right := by decide +kernel

private theorem box11156_6_gram17_run : box11156_6_gram16_left.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram16_left :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram16_left

private def box11156_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram16_left 0 0 3 6 (89930292986377) false).map Grid.toRows)
private def box11156_6_gram17_left : Option (Grid 12) := box11156_6_gram17_leftRows.map Grid.ofRows
private theorem box11156_6_gram17_left_eq : splitChild? row11156Orientation.signs box11156_6_gram16_left 0 0 3 6 (89930292986377) false = box11156_6_gram17_left := by decide +kernel

private def box11156_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram16_left 0 0 3 6 (89930292986377) true).map Grid.toRows)
private def box11156_6_gram17_right : Option (Grid 12) := box11156_6_gram17_rightRows.map Grid.ofRows
private theorem box11156_6_gram17_right_eq : splitChild? row11156Orientation.signs box11156_6_gram16_left 0 0 3 6 (89930292986377) true = box11156_6_gram17_right := by decide +kernel

private def box11156_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram17_left.bind (run row11156Orientation.signs 2 0x91439364))).map Grid.toRows)
private def box11156_6_gram18_run0 : Option (Grid 12) := box11156_6_gram18_run0Rows.map Grid.ofRows
private theorem box11156_6_gram18_run0_eq : (box11156_6_gram17_left.bind (run row11156Orientation.signs 2 0x91439364)) = box11156_6_gram18_run0 := by decide +kernel

private theorem box11156_6_gram18_run : box11156_6_gram17_left.bind (run row11156Orientation.signs 2 0x91439364) = box11156_6_gram18_run0 :=
  box11156_6_gram18_run0_eq

private def box11156_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram18_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11156_6_gram18_left : Option (Grid 12) := box11156_6_gram18_leftRows.map Grid.ofRows
private theorem box11156_6_gram18_left_eq : splitChild? row11156Orientation.signs box11156_6_gram18_run0 0 0 3 4 (40470120130132) false = box11156_6_gram18_left := by decide +kernel

private def box11156_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram18_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11156_6_gram18_right : Option (Grid 12) := box11156_6_gram18_rightRows.map Grid.ofRows
private theorem box11156_6_gram18_right_eq : splitChild? row11156Orientation.signs box11156_6_gram18_run0 0 0 3 4 (40470120130132) true = box11156_6_gram18_right := by decide +kernel

private def box11156_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram18_left.bind (run row11156Orientation.signs 7 0x3240a0989043a042a34190414031))).map Grid.toRows)
private def box11156_6_gram19_run0 : Option (Grid 12) := box11156_6_gram19_run0Rows.map Grid.ofRows
private theorem box11156_6_gram19_run0_eq : (box11156_6_gram18_left.bind (run row11156Orientation.signs 7 0x3240a0989043a042a34190414031)) = box11156_6_gram19_run0 := by decide +kernel

private theorem box11156_6_gram19_run : box11156_6_gram18_left.bind (run row11156Orientation.signs 7 0x3240a0989043a042a34190414031) = box11156_6_gram19_run0 :=
  box11156_6_gram19_run0_eq

private def box11156_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram19_run0 0 0 3 6 (78285928836310) false).map Grid.toRows)
private def box11156_6_gram19_left : Option (Grid 12) := box11156_6_gram19_leftRows.map Grid.ofRows
private theorem box11156_6_gram19_left_eq : splitChild? row11156Orientation.signs box11156_6_gram19_run0 0 0 3 6 (78285928836310) false = box11156_6_gram19_left := by decide +kernel

private def box11156_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram19_run0 0 0 3 6 (78285928836310) true).map Grid.toRows)
private def box11156_6_gram19_right : Option (Grid 12) := box11156_6_gram19_rightRows.map Grid.ofRows
private theorem box11156_6_gram19_right_eq : splitChild? row11156Orientation.signs box11156_6_gram19_run0 0 0 3 6 (78285928836310) true = box11156_6_gram19_right := by decide +kernel

private def box11156_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram19_left.bind (run row11156Orientation.signs 28 0x3120328682a521a551a4a184a254825486a3a8638463a2638163a6438243a36154ba86a9b4a6a163a643a398a380a0848493b4a593645463))).map Grid.toRows)
private def box11156_6_gram20_run0 : Option (Grid 12) := box11156_6_gram20_run0Rows.map Grid.ofRows
private theorem box11156_6_gram20_run0_eq : (box11156_6_gram19_left.bind (run row11156Orientation.signs 28 0x3120328682a521a551a4a184a254825486a3a8638463a2638163a6438243a36154ba86a9b4a6a163a643a398a380a0848493b4a593645463)) = box11156_6_gram20_run0 := by decide +kernel

private theorem box11156_6_gram20_run : box11156_6_gram19_left.bind (run row11156Orientation.signs 28 0x3120328682a521a551a4a184a254825486a3a8638463a2638163a6438243a36154ba86a9b4a6a163a643a398a380a0848493b4a593645463) = box11156_6_gram20_run0 :=
  box11156_6_gram20_run0_eq

def box11156_6_gram20 : Tree 12 := .close 28 0x3120328682a521a551a4a184a254825486a3a8638463a2638163a6438243a36154ba86a9b4a6a163a643a398a380a0848493b4a593645463
private theorem box11156_6_gram20_checked : box11156_6_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram20_run (by decide +kernel)

private def box11156_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram19_right.bind (run row11156Orientation.signs 32 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5b2a5b3a4a2548463a2638163a643a36154ba87a986a9b4a6a763a163a643a398a3806194a084a6748493b67374639143b3427430b4a593645463706360436031))).map Grid.toRows)
private def box11156_6_gram21_run0 : Option (Grid 12) := box11156_6_gram21_run0Rows.map Grid.ofRows
private theorem box11156_6_gram21_run0_eq : (box11156_6_gram19_right.bind (run row11156Orientation.signs 32 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5b2a5b3a4a2548463a2638163a643a36154ba87a986a9b4a6a763a163a643a398a3806194a084a6748493b67374639143b3427430b4a593645463706360436031)) = box11156_6_gram21_run0 := by decide +kernel

private def box11156_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram21_run0.bind (run row11156Orientation.signs 32 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5))).map Grid.toRows)
private def box11156_6_gram21_run32 : Option (Grid 12) := box11156_6_gram21_run32Rows.map Grid.ofRows
private theorem box11156_6_gram21_run32_eq : (box11156_6_gram21_run0.bind (run row11156Orientation.signs 32 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5)) = box11156_6_gram21_run32 := by decide +kernel

private def box11156_6_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram21_run32.bind (run row11156Orientation.signs 3 0xb0855084b054))).map Grid.toRows)
private def box11156_6_gram21_run64 : Option (Grid 12) := box11156_6_gram21_run64Rows.map Grid.ofRows
private theorem box11156_6_gram21_run64_eq : (box11156_6_gram21_run32.bind (run row11156Orientation.signs 3 0xb0855084b054)) = box11156_6_gram21_run64 := by decide +kernel

private theorem box11156_6_gram21_run : box11156_6_gram19_right.bind (run row11156Orientation.signs 67 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5b2a5b3a4a2548463a2638163a643a36154ba87a986a9b4a6a763a163a643a398a3806194a084a6748493b67374639143b3427430b4a593645463706360436031) = box11156_6_gram21_run64 :=
  run_from_eq row11156Orientation.signs 32 35 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5b2a5b3a4a2548463a2638163a643a36154ba87a986a9b4a6a763a163a643a398a3806194a084a6748493b67374639143b3427430b4a593645463706360436031 box11156_6_gram21_run0_eq (run_from_eq row11156Orientation.signs 32 3 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5 box11156_6_gram21_run32_eq (box11156_6_gram21_run64_eq))

def box11156_6_gram21 : Tree 12 := .close 67 0xb0855084b054b873b073807387637063b36250626052b671603165ba54ba86a9b4a6b1a6b4a5b2a5b3a4b1a450a4a254b4837183b873b6738763a043b34254bab4a681a6b4a5b2a5b3a4a2548463a2638163a643a36154ba87a986a9b4a6a763a163a643a398a3806194a084a6748493b67374639143b3427430b4a593645463706360436031
private theorem box11156_6_gram21_checked : box11156_6_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram21_run (by decide +kernel)

def box11156_6_gram19 : Tree 12 := .split 7 0x3240a0989043a042a34190414031 3 6 (78285928836310) box11156_6_gram20 box11156_6_gram21
private theorem box11156_6_gram19_checked : box11156_6_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram19_run box11156_6_gram19_left_eq box11156_6_gram19_right_eq box11156_6_gram20_checked box11156_6_gram21_checked

private def box11156_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram18_right.bind (run row11156Orientation.signs 20 0x42b7b4a572b342b3b37254bab376b67374637263b342b632b43232407430b4a55463706360434031))).map Grid.toRows)
private def box11156_6_gram22_run0 : Option (Grid 12) := box11156_6_gram22_run0Rows.map Grid.ofRows
private theorem box11156_6_gram22_run0_eq : (box11156_6_gram18_right.bind (run row11156Orientation.signs 20 0x42b7b4a572b342b3b37254bab376b67374637263b342b632b43232407430b4a55463706360434031)) = box11156_6_gram22_run0 := by decide +kernel

private theorem box11156_6_gram22_run : box11156_6_gram18_right.bind (run row11156Orientation.signs 20 0x42b7b4a572b342b3b37254bab376b67374637263b342b632b43232407430b4a55463706360434031) = box11156_6_gram22_run0 :=
  box11156_6_gram22_run0_eq

def box11156_6_gram22 : Tree 12 := .close 20 0x42b7b4a572b342b3b37254bab376b67374637263b342b632b43232407430b4a55463706360434031
private theorem box11156_6_gram22_checked : box11156_6_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram22_run (by decide +kernel)

def box11156_6_gram18 : Tree 12 := .split 2 0x91439364 3 4 (40470120130132) box11156_6_gram19 box11156_6_gram22
private theorem box11156_6_gram18_checked : box11156_6_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram18_run box11156_6_gram18_left_eq box11156_6_gram18_right_eq box11156_6_gram19_checked box11156_6_gram22_checked

private theorem box11156_6_gram23_run : box11156_6_gram17_right.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram17_right :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram17_right

private def box11156_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram17_right 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11156_6_gram23_left : Option (Grid 12) := box11156_6_gram23_leftRows.map Grid.ofRows
private theorem box11156_6_gram23_left_eq : splitChild? row11156Orientation.signs box11156_6_gram17_right 0 0 3 4 (40470120130132) false = box11156_6_gram23_left := by decide +kernel

private def box11156_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram17_right 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11156_6_gram23_right : Option (Grid 12) := box11156_6_gram23_rightRows.map Grid.ofRows
private theorem box11156_6_gram23_right_eq : splitChild? row11156Orientation.signs box11156_6_gram17_right 0 0 3 4 (40470120130132) true = box11156_6_gram23_right := by decide +kernel

private def box11156_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram23_left.bind (run row11156Orientation.signs 8 0x7432a098726390439041324093644031))).map Grid.toRows)
private def box11156_6_gram24_run0 : Option (Grid 12) := box11156_6_gram24_run0Rows.map Grid.ofRows
private theorem box11156_6_gram24_run0_eq : (box11156_6_gram23_left.bind (run row11156Orientation.signs 8 0x7432a098726390439041324093644031)) = box11156_6_gram24_run0 := by decide +kernel

private theorem box11156_6_gram24_run : box11156_6_gram23_left.bind (run row11156Orientation.signs 8 0x7432a098726390439041324093644031) = box11156_6_gram24_run0 :=
  box11156_6_gram24_run0_eq

private def box11156_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram24_run0 0 0 3 6 (101574657136443) false).map Grid.toRows)
private def box11156_6_gram24_left : Option (Grid 12) := box11156_6_gram24_leftRows.map Grid.ofRows
private theorem box11156_6_gram24_left_eq : splitChild? row11156Orientation.signs box11156_6_gram24_run0 0 0 3 6 (101574657136443) false = box11156_6_gram24_left := by decide +kernel

private def box11156_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram24_run0 0 0 3 6 (101574657136443) true).map Grid.toRows)
private def box11156_6_gram24_right : Option (Grid 12) := box11156_6_gram24_rightRows.map Grid.ofRows
private theorem box11156_6_gram24_right_eq : splitChild? row11156Orientation.signs box11156_6_gram24_run0 0 0 3 6 (101574657136443) true = box11156_6_gram24_right := by decide +kernel

private def box11156_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram24_left.bind (run row11156Orientation.signs 6 0xa340a0848493b4a593645463))).map Grid.toRows)
private def box11156_6_gram25_run0 : Option (Grid 12) := box11156_6_gram25_run0Rows.map Grid.ofRows
private theorem box11156_6_gram25_run0_eq : (box11156_6_gram24_left.bind (run row11156Orientation.signs 6 0xa340a0848493b4a593645463)) = box11156_6_gram25_run0 := by decide +kernel

private theorem box11156_6_gram25_run : box11156_6_gram24_left.bind (run row11156Orientation.signs 6 0xa340a0848493b4a593645463) = box11156_6_gram25_run0 :=
  box11156_6_gram25_run0_eq

private def box11156_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram25_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11156_6_gram25_left : Option (Grid 12) := box11156_6_gram25_leftRows.map Grid.ofRows
private theorem box11156_6_gram25_left_eq : splitChild? row11156Orientation.signs box11156_6_gram25_run0 0 0 3 4 (30267114108055) false = box11156_6_gram25_left := by decide +kernel

private def box11156_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram25_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11156_6_gram25_right : Option (Grid 12) := box11156_6_gram25_rightRows.map Grid.ofRows
private theorem box11156_6_gram25_right_eq : splitChild? row11156Orientation.signs box11156_6_gram25_run0 0 0 3 4 (30267114108055) true = box11156_6_gram25_right := by decide +kernel

private def box11156_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram25_left.bind (run row11156Orientation.signs 32 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643a243b632b432b6718761a3617261603154ba86a9b4a6b1a6b3a46194a164b6737263a643b1439143b3423240a398a674936474637163814361436043a3414031))).map Grid.toRows)
private def box11156_6_gram26_run0 : Option (Grid 12) := box11156_6_gram26_run0Rows.map Grid.ofRows
private theorem box11156_6_gram26_run0_eq : (box11156_6_gram25_left.bind (run row11156Orientation.signs 32 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643a243b632b432b6718761a3617261603154ba86a9b4a6b1a6b3a46194a164b6737263a643b1439143b3423240a398a674936474637163814361436043a3414031)) = box11156_6_gram26_run0 := by decide +kernel

private def box11156_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram26_run0.bind (run row11156Orientation.signs 17 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643))).map Grid.toRows)
private def box11156_6_gram26_run32 : Option (Grid 12) := box11156_6_gram26_run32Rows.map Grid.ofRows
private theorem box11156_6_gram26_run32_eq : (box11156_6_gram26_run0.bind (run row11156Orientation.signs 17 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643)) = box11156_6_gram26_run32 := by decide +kernel

private theorem box11156_6_gram26_run : box11156_6_gram25_left.bind (run row11156Orientation.signs 49 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643a243b632b432b6718761a3617261603154ba86a9b4a6b1a6b3a46194a164b6737263a643b1439143b3423240a398a674936474637163814361436043a3414031) = box11156_6_gram26_run32 :=
  run_from_eq row11156Orientation.signs 32 17 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643a243b632b432b6718761a3617261603154ba86a9b4a6b1a6b3a46194a164b6737263a643b1439143b3423240a398a674936474637163814361436043a3414031 box11156_6_gram26_run0_eq (box11156_6_gram26_run32_eq)

def box11156_6_gram26 : Tree 12 := .close 49 0xb873b372b362b63272b1b6712170b1a6b2a5b3a4a164a2547183876381637063a643a243b632b432b6718761a3617261603154ba86a9b4a6b1a6b3a46194a164b6737263a643b1439143b3423240a398a674936474637163814361436043a3414031
private theorem box11156_6_gram26_checked : box11156_6_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram26_run (by decide +kernel)

private def box11156_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram25_right.bind (run row11156Orientation.signs 9 0x42a54263a243a3413240a140a3984031a340))).map Grid.toRows)
private def box11156_6_gram27_run0 : Option (Grid 12) := box11156_6_gram27_run0Rows.map Grid.ofRows
private theorem box11156_6_gram27_run0_eq : (box11156_6_gram25_right.bind (run row11156Orientation.signs 9 0x42a54263a243a3413240a140a3984031a340)) = box11156_6_gram27_run0 := by decide +kernel

private theorem box11156_6_gram27_run : box11156_6_gram25_right.bind (run row11156Orientation.signs 9 0x42a54263a243a3413240a140a3984031a340) = box11156_6_gram27_run0 :=
  box11156_6_gram27_run0_eq

def box11156_6_gram27 : Tree 12 := .close 9 0x42a54263a243a3413240a140a3984031a340
private theorem box11156_6_gram27_checked : box11156_6_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram27_run (by decide +kernel)

def box11156_6_gram25 : Tree 12 := .split 6 0xa340a0848493b4a593645463 3 4 (30267114108055) box11156_6_gram26 box11156_6_gram27
private theorem box11156_6_gram25_checked : box11156_6_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram25_run box11156_6_gram25_left_eq box11156_6_gram25_right_eq box11156_6_gram26_checked box11156_6_gram27_checked

private def box11156_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram24_right.bind (run row11156Orientation.signs 4 0x8493b4a593645463))).map Grid.toRows)
private def box11156_6_gram28_run0 : Option (Grid 12) := box11156_6_gram28_run0Rows.map Grid.ofRows
private theorem box11156_6_gram28_run0_eq : (box11156_6_gram24_right.bind (run row11156Orientation.signs 4 0x8493b4a593645463)) = box11156_6_gram28_run0 := by decide +kernel

private theorem box11156_6_gram28_run : box11156_6_gram24_right.bind (run row11156Orientation.signs 4 0x8493b4a593645463) = box11156_6_gram28_run0 :=
  box11156_6_gram28_run0_eq

private def box11156_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram28_run0 0 0 3 4 (30267114108055) false).map Grid.toRows)
private def box11156_6_gram28_left : Option (Grid 12) := box11156_6_gram28_leftRows.map Grid.ofRows
private theorem box11156_6_gram28_left_eq : splitChild? row11156Orientation.signs box11156_6_gram28_run0 0 0 3 4 (30267114108055) false = box11156_6_gram28_left := by decide +kernel

private def box11156_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram28_run0 0 0 3 4 (30267114108055) true).map Grid.toRows)
private def box11156_6_gram28_right : Option (Grid 12) := box11156_6_gram28_rightRows.map Grid.ofRows
private theorem box11156_6_gram28_right_eq : splitChild? row11156Orientation.signs box11156_6_gram28_run0 0 0 3 4 (30267114108055) true = box11156_6_gram28_right := by decide +kernel

private def box11156_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram28_left.bind (run row11156Orientation.signs 32 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463b34265ba86a9b2a5a1647163a643a243a398a2966194a6848493b67372639243b1439143b342a340324086a9a084a674a76493648493746386436543a3414031))).map Grid.toRows)
private def box11156_6_gram29_run0 : Option (Grid 12) := box11156_6_gram29_run0Rows.map Grid.ofRows
private theorem box11156_6_gram29_run0_eq : (box11156_6_gram28_left.bind (run row11156Orientation.signs 32 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463b34265ba86a9b2a5a1647163a643a243a398a2966194a6848493b67372639243b1439143b342a340324086a9a084a674a76493648493746386436543a3414031)) = box11156_6_gram29_run0 := by decide +kernel

private def box11156_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram29_run0.bind (run row11156Orientation.signs 31 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463))).map Grid.toRows)
private def box11156_6_gram29_run32 : Option (Grid 12) := box11156_6_gram29_run32Rows.map Grid.ofRows
private theorem box11156_6_gram29_run32_eq : (box11156_6_gram29_run0.bind (run row11156Orientation.signs 31 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463)) = box11156_6_gram29_run32 := by decide +kernel

private theorem box11156_6_gram29_run : box11156_6_gram28_left.bind (run row11156Orientation.signs 63 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463b34265ba86a9b2a5a1647163a643a243a398a2966194a6848493b67372639243b1439143b342a340324086a9a084a674a76493648493746386436543a3414031) = box11156_6_gram29_run32 :=
  run_from_eq row11156Orientation.signs 32 31 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463b34265ba86a9b2a5a1647163a643a243a398a2966194a6848493b67372639243b1439143b342a340324086a9a084a674a76493648493746386436543a3414031 box11156_6_gram29_run0_eq (box11156_6_gram29_run32_eq)

def box11156_6_gram29 : Tree 12 := .close 63 0xb17671b2b172b162b632b132213032b6b1a6b376b2a5b685a254b67354636543b362536265bab8a6b2a5a254b6735463b34265bab4a5b2a5a254b6735463b34265ba86a9b2a5a1647163a643a243a398a2966194a6848493b67372639243b1439143b342a340324086a9a084a674a76493648493746386436543a3414031
private theorem box11156_6_gram29_checked : box11156_6_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram29_run (by decide +kernel)

private def box11156_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram28_right.bind (run row11156Orientation.signs 6 0xb2737263b342324032644031))).map Grid.toRows)
private def box11156_6_gram30_run0 : Option (Grid 12) := box11156_6_gram30_run0Rows.map Grid.ofRows
private theorem box11156_6_gram30_run0_eq : (box11156_6_gram28_right.bind (run row11156Orientation.signs 6 0xb2737263b342324032644031)) = box11156_6_gram30_run0 := by decide +kernel

private theorem box11156_6_gram30_run : box11156_6_gram28_right.bind (run row11156Orientation.signs 6 0xb2737263b342324032644031) = box11156_6_gram30_run0 :=
  box11156_6_gram30_run0_eq

def box11156_6_gram30 : Tree 12 := .close 6 0xb2737263b342324032644031
private theorem box11156_6_gram30_checked : box11156_6_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram30_run (by decide +kernel)

def box11156_6_gram28 : Tree 12 := .split 4 0x8493b4a593645463 3 4 (30267114108055) box11156_6_gram29 box11156_6_gram30
private theorem box11156_6_gram28_checked : box11156_6_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram28_run box11156_6_gram28_left_eq box11156_6_gram28_right_eq box11156_6_gram29_checked box11156_6_gram30_checked

def box11156_6_gram24 : Tree 12 := .split 8 0x7432a098726390439041324093644031 3 6 (101574657136443) box11156_6_gram25 box11156_6_gram28
private theorem box11156_6_gram24_checked : box11156_6_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram24_run box11156_6_gram24_left_eq box11156_6_gram24_right_eq box11156_6_gram25_checked box11156_6_gram28_checked

private def box11156_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram23_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_6_gram31_run0 : Option (Grid 12) := box11156_6_gram31_run0Rows.map Grid.ofRows
private theorem box11156_6_gram31_run0_eq : (box11156_6_gram23_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_6_gram31_run0 := by decide +kernel

private theorem box11156_6_gram31_run : box11156_6_gram23_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_6_gram31_run0 :=
  box11156_6_gram31_run0_eq

def box11156_6_gram31 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_6_gram31_checked : box11156_6_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram31_run (by decide +kernel)

def box11156_6_gram23 : Tree 12 := .split 0 0x0 3 4 (40470120130132) box11156_6_gram24 box11156_6_gram31
private theorem box11156_6_gram23_checked : box11156_6_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram23_run box11156_6_gram23_left_eq box11156_6_gram23_right_eq box11156_6_gram24_checked box11156_6_gram31_checked

def box11156_6_gram17 : Tree 12 := .split 0 0x0 3 6 (89930292986377) box11156_6_gram18 box11156_6_gram23
private theorem box11156_6_gram17_checked : box11156_6_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram17_run box11156_6_gram17_left_eq box11156_6_gram17_right_eq box11156_6_gram18_checked box11156_6_gram23_checked

private def box11156_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram16_right.bind (run row11156Orientation.signs 30 0x54bab4a5b34254bab4a554bab4a554bab4a554bab4a5b4327261324054bab4a542632143b432324054ba42639243b4323240b4a593645463a0414031))).map Grid.toRows)
private def box11156_6_gram32_run0 : Option (Grid 12) := box11156_6_gram32_run0Rows.map Grid.ofRows
private theorem box11156_6_gram32_run0_eq : (box11156_6_gram16_right.bind (run row11156Orientation.signs 30 0x54bab4a5b34254bab4a554bab4a554bab4a554bab4a5b4327261324054bab4a542632143b432324054ba42639243b4323240b4a593645463a0414031)) = box11156_6_gram32_run0 := by decide +kernel

private theorem box11156_6_gram32_run : box11156_6_gram16_right.bind (run row11156Orientation.signs 30 0x54bab4a5b34254bab4a554bab4a554bab4a554bab4a5b4327261324054bab4a542632143b432324054ba42639243b4323240b4a593645463a0414031) = box11156_6_gram32_run0 :=
  box11156_6_gram32_run0_eq

private def box11156_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram32_run0 0 0 3 6 (89922613692432) false).map Grid.toRows)
private def box11156_6_gram32_left : Option (Grid 12) := box11156_6_gram32_leftRows.map Grid.ofRows
private theorem box11156_6_gram32_left_eq : splitChild? row11156Orientation.signs box11156_6_gram32_run0 0 0 3 6 (89922613692432) false = box11156_6_gram32_left := by decide +kernel

private def box11156_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram32_run0 0 0 3 6 (89922613692432) true).map Grid.toRows)
private def box11156_6_gram32_right : Option (Grid 12) := box11156_6_gram32_rightRows.map Grid.ofRows
private theorem box11156_6_gram32_right_eq : splitChild? row11156Orientation.signs box11156_6_gram32_run0 0 0 3 6 (89922613692432) true = box11156_6_gram32_right := by decide +kernel

private def box11156_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram32_left.bind (run row11156Orientation.signs 32 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b4327432b132a132a3413240a1402130a098a3b5b4a5a25472b3b273b1737263426343b2b3729062b342534260426032324054bab376b4a59264b67372634263b632))).map Grid.toRows)
private def box11156_6_gram33_run0 : Option (Grid 12) := box11156_6_gram33_run0Rows.map Grid.ofRows
private theorem box11156_6_gram33_run0_eq : (box11156_6_gram32_left.bind (run row11156Orientation.signs 32 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b4327432b132a132a3413240a1402130a098a3b5b4a5a25472b3b273b1737263426343b2b3729062b342534260426032324054bab376b4a59264b67372634263b632)) = box11156_6_gram33_run0 := by decide +kernel

private def box11156_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram33_run0.bind (run row11156Orientation.signs 10 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b432))).map Grid.toRows)
private def box11156_6_gram33_run32 : Option (Grid 12) := box11156_6_gram33_run32Rows.map Grid.ofRows
private theorem box11156_6_gram33_run32_eq : (box11156_6_gram33_run0.bind (run row11156Orientation.signs 10 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b432)) = box11156_6_gram33_run32 := by decide +kernel

private theorem box11156_6_gram33_run : box11156_6_gram32_left.bind (run row11156Orientation.signs 42 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b4327432b132a132a3413240a1402130a098a3b5b4a5a25472b3b273b1737263426343b2b3729062b342534260426032324054bab376b4a59264b67372634263b632) = box11156_6_gram33_run32 :=
  run_from_eq row11156Orientation.signs 32 10 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b4327432b132a132a3413240a1402130a098a3b5b4a5a25472b3b273b1737263426343b2b3729062b342534260426032324054bab376b4a59264b67372634263b632 box11156_6_gram33_run0_eq (box11156_6_gram33_run32_eq)

def box11156_6_gram33 : Tree 12 := .close 42 0xb1a4b174b4a374b2a3b2a1b2b3727462b142b4327432b132a132a3413240a1402130a098a3b5b4a5a25472b3b273b1737263426343b2b3729062b342534260426032324054bab376b4a59264b67372634263b632
private theorem box11156_6_gram33_checked : box11156_6_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram33_run (by decide +kernel)

private def box11156_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram32_right.bind (run row11156Orientation.signs 3 0x32b732647263))).map Grid.toRows)
private def box11156_6_gram34_run0 : Option (Grid 12) := box11156_6_gram34_run0Rows.map Grid.ofRows
private theorem box11156_6_gram34_run0_eq : (box11156_6_gram32_right.bind (run row11156Orientation.signs 3 0x32b732647263)) = box11156_6_gram34_run0 := by decide +kernel

private theorem box11156_6_gram34_run : box11156_6_gram32_right.bind (run row11156Orientation.signs 3 0x32b732647263) = box11156_6_gram34_run0 :=
  box11156_6_gram34_run0_eq

def box11156_6_gram34 : Tree 12 := .close 3 0x32b732647263
private theorem box11156_6_gram34_checked : box11156_6_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram34_run (by decide +kernel)

def box11156_6_gram32 : Tree 12 := .split 30 0x54bab4a5b34254bab4a554bab4a554bab4a554bab4a5b4327261324054bab4a542632143b432324054ba42639243b4323240b4a593645463a0414031 3 6 (89922613692432) box11156_6_gram33 box11156_6_gram34
private theorem box11156_6_gram32_checked : box11156_6_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram32_run box11156_6_gram32_left_eq box11156_6_gram32_right_eq box11156_6_gram33_checked box11156_6_gram34_checked

def box11156_6_gram16 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11156_6_gram17 box11156_6_gram32
private theorem box11156_6_gram16_checked : box11156_6_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram16_run box11156_6_gram16_left_eq box11156_6_gram16_right_eq box11156_6_gram17_checked box11156_6_gram32_checked

def box11156_6_gram2 : Tree 12 := .split 1 0x3210 3 6 (66641564686244) box11156_6_gram3 box11156_6_gram16
private theorem box11156_6_gram2_checked : box11156_6_gram2.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram2_run box11156_6_gram2_left_eq box11156_6_gram2_right_eq box11156_6_gram3_checked box11156_6_gram16_checked

private def box11156_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram1_right.bind (run row11156Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11156_6_gram35_run0 : Option (Grid 12) := box11156_6_gram35_run0Rows.map Grid.ofRows
private theorem box11156_6_gram35_run0_eq : (box11156_6_gram1_right.bind (run row11156Orientation.signs 1 0x3041)) = box11156_6_gram35_run0 := by decide +kernel

private theorem box11156_6_gram35_run : box11156_6_gram1_right.bind (run row11156Orientation.signs 1 0x3041) = box11156_6_gram35_run0 :=
  box11156_6_gram35_run0_eq

def box11156_6_gram35 : Tree 12 := .close 1 0x3041
private theorem box11156_6_gram35_checked : box11156_6_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram35_run (by decide +kernel)

def box11156_6_gram1 : Tree 12 := .split 0 0x0 3 4 (101688156262597) box11156_6_gram2 box11156_6_gram35
private theorem box11156_6_gram1_checked : box11156_6_gram1.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram1_run box11156_6_gram1_left_eq box11156_6_gram1_right_eq box11156_6_gram2_checked box11156_6_gram35_checked

private theorem box11156_6_gram36_run : box11156_6_gram0_right.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram0_right :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram0_right

private def box11156_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram0_right 0 0 3 4 (66945418549439) false).map Grid.toRows)
private def box11156_6_gram36_left : Option (Grid 12) := box11156_6_gram36_leftRows.map Grid.ofRows
private theorem box11156_6_gram36_left_eq : splitChild? row11156Orientation.signs box11156_6_gram0_right 0 0 3 4 (66945418549439) false = box11156_6_gram36_left := by decide +kernel

private def box11156_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram0_right 0 0 3 4 (66945418549439) true).map Grid.toRows)
private def box11156_6_gram36_right : Option (Grid 12) := box11156_6_gram36_rightRows.map Grid.ofRows
private theorem box11156_6_gram36_right_eq : splitChild? row11156Orientation.signs box11156_6_gram0_right 0 0 3 4 (66945418549439) true = box11156_6_gram36_right := by decide +kernel

private def box11156_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram36_left.bind (run row11156Orientation.signs 6 0x321072612130321063943264))).map Grid.toRows)
private def box11156_6_gram37_run0 : Option (Grid 12) := box11156_6_gram37_run0Rows.map Grid.ofRows
private theorem box11156_6_gram37_run0_eq : (box11156_6_gram36_left.bind (run row11156Orientation.signs 6 0x321072612130321063943264)) = box11156_6_gram37_run0 := by decide +kernel

private theorem box11156_6_gram37_run : box11156_6_gram36_left.bind (run row11156Orientation.signs 6 0x321072612130321063943264) = box11156_6_gram37_run0 :=
  box11156_6_gram37_run0_eq

private def box11156_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram37_run0 0 0 3 6 (142709181863046) false).map Grid.toRows)
private def box11156_6_gram37_left : Option (Grid 12) := box11156_6_gram37_leftRows.map Grid.ofRows
private theorem box11156_6_gram37_left_eq : splitChild? row11156Orientation.signs box11156_6_gram37_run0 0 0 3 6 (142709181863046) false = box11156_6_gram37_left := by decide +kernel

private def box11156_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram37_run0 0 0 3 6 (142709181863046) true).map Grid.toRows)
private def box11156_6_gram37_right : Option (Grid 12) := box11156_6_gram37_rightRows.map Grid.ofRows
private theorem box11156_6_gram37_right_eq : splitChild? row11156Orientation.signs box11156_6_gram37_run0 0 0 3 6 (142709181863046) true = box11156_6_gram37_right := by decide +kernel

private theorem box11156_6_gram38_run : box11156_6_gram37_left.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram37_left :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram37_left

private def box11156_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram37_left 0 0 3 4 (43504763317708) false).map Grid.toRows)
private def box11156_6_gram38_left : Option (Grid 12) := box11156_6_gram38_leftRows.map Grid.ofRows
private theorem box11156_6_gram38_left_eq : splitChild? row11156Orientation.signs box11156_6_gram37_left 0 0 3 4 (43504763317708) false = box11156_6_gram38_left := by decide +kernel

private def box11156_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram37_left 0 0 3 4 (43504763317708) true).map Grid.toRows)
private def box11156_6_gram38_right : Option (Grid 12) := box11156_6_gram38_rightRows.map Grid.ofRows
private theorem box11156_6_gram38_right_eq : splitChild? row11156Orientation.signs box11156_6_gram37_left 0 0 3 4 (43504763317708) true = box11156_6_gram38_right := by decide +kernel

private def box11156_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram38_left.bind (run row11156Orientation.signs 4 0x7432726332404031))).map Grid.toRows)
private def box11156_6_gram39_run0 : Option (Grid 12) := box11156_6_gram39_run0Rows.map Grid.ofRows
private theorem box11156_6_gram39_run0_eq : (box11156_6_gram38_left.bind (run row11156Orientation.signs 4 0x7432726332404031)) = box11156_6_gram39_run0 := by decide +kernel

private theorem box11156_6_gram39_run : box11156_6_gram38_left.bind (run row11156Orientation.signs 4 0x7432726332404031) = box11156_6_gram39_run0 :=
  box11156_6_gram39_run0_eq

private def box11156_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram39_run0 0 0 3 6 (127964101574778) false).map Grid.toRows)
private def box11156_6_gram39_left : Option (Grid 12) := box11156_6_gram39_leftRows.map Grid.ofRows
private theorem box11156_6_gram39_left_eq : splitChild? row11156Orientation.signs box11156_6_gram39_run0 0 0 3 6 (127964101574778) false = box11156_6_gram39_left := by decide +kernel

private def box11156_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram39_run0 0 0 3 6 (127964101574778) true).map Grid.toRows)
private def box11156_6_gram39_right : Option (Grid 12) := box11156_6_gram39_rightRows.map Grid.ofRows
private theorem box11156_6_gram39_right_eq : splitChild? row11156Orientation.signs box11156_6_gram39_run0 0 0 3 6 (127964101574778) true = box11156_6_gram39_right := by decide +kernel

private theorem box11156_6_gram40_run : box11156_6_gram39_left.bind (run row11156Orientation.signs 0 0x0) = box11156_6_gram39_left :=
  run_from_zero row11156Orientation.signs 0 box11156_6_gram39_left

private def box11156_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram39_left 0 0 3 4 (31784435701843) false).map Grid.toRows)
private def box11156_6_gram40_left : Option (Grid 12) := box11156_6_gram40_leftRows.map Grid.ofRows
private theorem box11156_6_gram40_left_eq : splitChild? row11156Orientation.signs box11156_6_gram39_left 0 0 3 4 (31784435701843) false = box11156_6_gram40_left := by decide +kernel

private def box11156_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram39_left 0 0 3 4 (31784435701843) true).map Grid.toRows)
private def box11156_6_gram40_right : Option (Grid 12) := box11156_6_gram40_rightRows.map Grid.ofRows
private theorem box11156_6_gram40_right_eq : splitChild? row11156Orientation.signs box11156_6_gram39_left 0 0 3 4 (31784435701843) true = box11156_6_gram40_right := by decide +kernel

private def box11156_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram40_left.bind (run row11156Orientation.signs 6 0x324032646543a34184314031))).map Grid.toRows)
private def box11156_6_gram41_run0 : Option (Grid 12) := box11156_6_gram41_run0Rows.map Grid.ofRows
private theorem box11156_6_gram41_run0_eq : (box11156_6_gram40_left.bind (run row11156Orientation.signs 6 0x324032646543a34184314031)) = box11156_6_gram41_run0 := by decide +kernel

private theorem box11156_6_gram41_run : box11156_6_gram40_left.bind (run row11156Orientation.signs 6 0x324032646543a34184314031) = box11156_6_gram41_run0 :=
  box11156_6_gram41_run0_eq

private def box11156_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram41_run0 0 0 3 6 (120591561430644) false).map Grid.toRows)
private def box11156_6_gram41_left : Option (Grid 12) := box11156_6_gram41_leftRows.map Grid.ofRows
private theorem box11156_6_gram41_left_eq : splitChild? row11156Orientation.signs box11156_6_gram41_run0 0 0 3 6 (120591561430644) false = box11156_6_gram41_left := by decide +kernel

private def box11156_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_6_gram41_run0 0 0 3 6 (120591561430644) true).map Grid.toRows)
private def box11156_6_gram41_right : Option (Grid 12) := box11156_6_gram41_rightRows.map Grid.ofRows
private theorem box11156_6_gram41_right_eq : splitChild? row11156Orientation.signs box11156_6_gram41_run0 0 0 3 6 (120591561430644) true = box11156_6_gram41_right := by decide +kernel

private def box11156_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram41_left.bind (run row11156Orientation.signs 30 0xb172b162b132213032b7b1a6b376b685a164b673a643b36286a9a398b8a6a684a3648493b673b34286a9b4a5a674a764936474635463726342638643))).map Grid.toRows)
private def box11156_6_gram42_run0 : Option (Grid 12) := box11156_6_gram42_run0Rows.map Grid.ofRows
private theorem box11156_6_gram42_run0_eq : (box11156_6_gram41_left.bind (run row11156Orientation.signs 30 0xb172b162b132213032b7b1a6b376b685a164b673a643b36286a9a398b8a6a684a3648493b673b34286a9b4a5a674a764936474635463726342638643)) = box11156_6_gram42_run0 := by decide +kernel

private theorem box11156_6_gram42_run : box11156_6_gram41_left.bind (run row11156Orientation.signs 30 0xb172b162b132213032b7b1a6b376b685a164b673a643b36286a9a398b8a6a684a3648493b673b34286a9b4a5a674a764936474635463726342638643) = box11156_6_gram42_run0 :=
  box11156_6_gram42_run0_eq

def box11156_6_gram42 : Tree 12 := .close 30 0xb172b162b132213032b7b1a6b376b685a164b673a643b36286a9a398b8a6a684a3648493b673b34286a9b4a5a674a764936474635463726342638643
private theorem box11156_6_gram42_checked : box11156_6_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box11156_6_gram42_run (by decide +kernel)

private def box11156_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram41_right.bind (run row11156Orientation.signs 15 0xb183b8738163b372b172b362b162b6737263b143b3422130b4a532645463))).map Grid.toRows)
private def box11156_6_gram43_run0 : Option (Grid 12) := box11156_6_gram43_run0Rows.map Grid.ofRows
private theorem box11156_6_gram43_run0_eq : (box11156_6_gram41_right.bind (run row11156Orientation.signs 15 0xb183b8738163b372b172b362b162b6737263b143b3422130b4a532645463)) = box11156_6_gram43_run0 := by decide +kernel

private theorem box11156_6_gram43_run : box11156_6_gram41_right.bind (run row11156Orientation.signs 15 0xb183b8738163b372b172b362b162b6737263b143b3422130b4a532645463) = box11156_6_gram43_run0 :=
  box11156_6_gram43_run0_eq

def box11156_6_gram43 : Tree 12 := .close 15 0xb183b8738163b372b172b362b162b6737263b143b3422130b4a532645463
private theorem box11156_6_gram43_checked : box11156_6_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram43_run (by decide +kernel)

def box11156_6_gram41 : Tree 12 := .split 6 0x324032646543a34184314031 3 6 (120591561430644) box11156_6_gram42 box11156_6_gram43
private theorem box11156_6_gram41_checked : box11156_6_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram41_run box11156_6_gram41_left_eq box11156_6_gram41_right_eq box11156_6_gram42_checked box11156_6_gram43_checked

private def box11156_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram40_right.bind (run row11156Orientation.signs 14 0x704374b2b472b4327432324042304320b4a532645463726340313240))).map Grid.toRows)
private def box11156_6_gram44_run0 : Option (Grid 12) := box11156_6_gram44_run0Rows.map Grid.ofRows
private theorem box11156_6_gram44_run0_eq : (box11156_6_gram40_right.bind (run row11156Orientation.signs 14 0x704374b2b472b4327432324042304320b4a532645463726340313240)) = box11156_6_gram44_run0 := by decide +kernel

private theorem box11156_6_gram44_run : box11156_6_gram40_right.bind (run row11156Orientation.signs 14 0x704374b2b472b4327432324042304320b4a532645463726340313240) = box11156_6_gram44_run0 :=
  box11156_6_gram44_run0_eq

def box11156_6_gram44 : Tree 12 := .close 14 0x704374b2b472b4327432324042304320b4a532645463726340313240
private theorem box11156_6_gram44_checked : box11156_6_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram44_run (by decide +kernel)

def box11156_6_gram40 : Tree 12 := .split 0 0x0 3 4 (31784435701843) box11156_6_gram41 box11156_6_gram44
private theorem box11156_6_gram40_checked : box11156_6_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram40_run box11156_6_gram40_left_eq box11156_6_gram40_right_eq box11156_6_gram41_checked box11156_6_gram44_checked

private def box11156_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram39_right.bind (run row11156Orientation.signs 19 0xb183b873b372b172b362b142b132213032b7b673b2737263b34232102130b4a5326454638163))).map Grid.toRows)
private def box11156_6_gram45_run0 : Option (Grid 12) := box11156_6_gram45_run0Rows.map Grid.ofRows
private theorem box11156_6_gram45_run0_eq : (box11156_6_gram39_right.bind (run row11156Orientation.signs 19 0xb183b873b372b172b362b142b132213032b7b673b2737263b34232102130b4a5326454638163)) = box11156_6_gram45_run0 := by decide +kernel

private theorem box11156_6_gram45_run : box11156_6_gram39_right.bind (run row11156Orientation.signs 19 0xb183b873b372b172b362b142b132213032b7b673b2737263b34232102130b4a5326454638163) = box11156_6_gram45_run0 :=
  box11156_6_gram45_run0_eq

def box11156_6_gram45 : Tree 12 := .close 19 0xb183b873b372b172b362b142b132213032b7b673b2737263b34232102130b4a5326454638163
private theorem box11156_6_gram45_checked : box11156_6_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram45_run (by decide +kernel)

def box11156_6_gram39 : Tree 12 := .split 4 0x7432726332404031 3 6 (127964101574778) box11156_6_gram40 box11156_6_gram45
private theorem box11156_6_gram39_checked : box11156_6_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram39_run box11156_6_gram39_left_eq box11156_6_gram39_right_eq box11156_6_gram40_checked box11156_6_gram45_checked

private def box11156_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram38_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_6_gram46_run0 : Option (Grid 12) := box11156_6_gram46_run0Rows.map Grid.ofRows
private theorem box11156_6_gram46_run0_eq : (box11156_6_gram38_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_6_gram46_run0 := by decide +kernel

private theorem box11156_6_gram46_run : box11156_6_gram38_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_6_gram46_run0 :=
  box11156_6_gram46_run0_eq

def box11156_6_gram46 : Tree 12 := .close 3 0x432032644031
private theorem box11156_6_gram46_checked : box11156_6_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram46_run (by decide +kernel)

def box11156_6_gram38 : Tree 12 := .split 0 0x0 3 4 (43504763317708) box11156_6_gram39 box11156_6_gram46
private theorem box11156_6_gram38_checked : box11156_6_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram38_run box11156_6_gram38_left_eq box11156_6_gram38_right_eq box11156_6_gram39_checked box11156_6_gram46_checked

private def box11156_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram37_right.bind (run row11156Orientation.signs 18 0xb2737263b372b342634272614321423021303210326440312130b4a54365326454636543))).map Grid.toRows)
private def box11156_6_gram47_run0 : Option (Grid 12) := box11156_6_gram47_run0Rows.map Grid.ofRows
private theorem box11156_6_gram47_run0_eq : (box11156_6_gram37_right.bind (run row11156Orientation.signs 18 0xb2737263b372b342634272614321423021303210326440312130b4a54365326454636543)) = box11156_6_gram47_run0 := by decide +kernel

private theorem box11156_6_gram47_run : box11156_6_gram37_right.bind (run row11156Orientation.signs 18 0xb2737263b372b342634272614321423021303210326440312130b4a54365326454636543) = box11156_6_gram47_run0 :=
  box11156_6_gram47_run0_eq

def box11156_6_gram47 : Tree 12 := .close 18 0xb2737263b372b342634272614321423021303210326440312130b4a54365326454636543
private theorem box11156_6_gram47_checked : box11156_6_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram47_run (by decide +kernel)

def box11156_6_gram37 : Tree 12 := .split 6 0x321072612130321063943264 3 6 (142709181863046) box11156_6_gram38 box11156_6_gram47
private theorem box11156_6_gram37_checked : box11156_6_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box11156_6_gram37_run box11156_6_gram37_left_eq box11156_6_gram37_right_eq box11156_6_gram38_checked box11156_6_gram47_checked

private def box11156_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_6_gram36_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_6_gram48_run0 : Option (Grid 12) := box11156_6_gram48_run0Rows.map Grid.ofRows
private theorem box11156_6_gram48_run0_eq : (box11156_6_gram36_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_6_gram48_run0 := by decide +kernel

private theorem box11156_6_gram48_run : box11156_6_gram36_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_6_gram48_run0 :=
  box11156_6_gram48_run0_eq

def box11156_6_gram48 : Tree 12 := .close 3 0x432032644031
private theorem box11156_6_gram48_checked : box11156_6_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box11156_6_gram48_run (by decide +kernel)

def box11156_6_gram36 : Tree 12 := .split 0 0x0 3 4 (66945418549439) box11156_6_gram37 box11156_6_gram48
private theorem box11156_6_gram36_checked : box11156_6_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_6_gram36_run box11156_6_gram36_left_eq box11156_6_gram36_right_eq box11156_6_gram37_checked box11156_6_gram48_checked

def box11156_6_gram0 : Tree 12 := .split 2 0x87a9a042 3 6 (113219021286510) box11156_6_gram1 box11156_6_gram36
private theorem box11156_6_gram0_checked : box11156_6_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_6_start = true :=
  Tree.checkToFrom_split_eq box11156_6_gram0_run box11156_6_gram0_left_eq box11156_6_gram0_right_eq box11156_6_gram1_checked box11156_6_gram36_checked

def box11156_6 : CoherenceTree 12 := .box box11156_6_gram0

theorem box11156_6_checked : box11156_6.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11156_6_gram0)
    box11156_6_start_eq box11156_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
