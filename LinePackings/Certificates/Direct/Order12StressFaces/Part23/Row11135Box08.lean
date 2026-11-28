module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11135_8_start : Option (Grid 12) := box11135_8_startRows.map Grid.ofRows
private theorem box11135_8_start_eq : (some (angleStart row11135Pattern row11135Cuts (206743370393976, 207112806300908))) = box11135_8_start := by decide +kernel

private def box11135_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_start.bind (run row11135Orientation.signs 4 0x74a985b6b26565b2))).map Grid.toRows)
private def box11135_8_gram0_run0 : Option (Grid 12) := box11135_8_gram0_run0Rows.map Grid.ofRows
private theorem box11135_8_gram0_run0_eq : (box11135_8_start.bind (run row11135Orientation.signs 4 0x74a985b6b26565b2)) = box11135_8_gram0_run0 := by decide +kernel

private theorem box11135_8_gram0_run : box11135_8_start.bind (run row11135Orientation.signs 4 0x74a985b6b26565b2) = box11135_8_gram0_run0 :=
  box11135_8_gram0_run0_eq

private def box11135_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram0_run0 0 0 3 6 (115996728852706) false).map Grid.toRows)
private def box11135_8_gram0_left : Option (Grid 12) := box11135_8_gram0_leftRows.map Grid.ofRows
private theorem box11135_8_gram0_left_eq : splitChild? row11135Orientation.signs box11135_8_gram0_run0 0 0 3 6 (115996728852706) false = box11135_8_gram0_left := by decide +kernel

private def box11135_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram0_run0 0 0 3 6 (115996728852706) true).map Grid.toRows)
private def box11135_8_gram0_right : Option (Grid 12) := box11135_8_gram0_rightRows.map Grid.ofRows
private theorem box11135_8_gram0_right_eq : splitChild? row11135Orientation.signs box11135_8_gram0_run0 0 0 3 6 (115996728852706) true = box11135_8_gram0_right := by decide +kernel

private def box11135_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram0_left.bind (run row11135Orientation.signs 1 0xb376))).map Grid.toRows)
private def box11135_8_gram1_run0 : Option (Grid 12) := box11135_8_gram1_run0Rows.map Grid.ofRows
private theorem box11135_8_gram1_run0_eq : (box11135_8_gram0_left.bind (run row11135Orientation.signs 1 0xb376)) = box11135_8_gram1_run0 := by decide +kernel

private theorem box11135_8_gram1_run : box11135_8_gram0_left.bind (run row11135Orientation.signs 1 0xb376) = box11135_8_gram1_run0 :=
  box11135_8_gram1_run0_eq

private def box11135_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram1_run0 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11135_8_gram1_left : Option (Grid 12) := box11135_8_gram1_leftRows.map Grid.ofRows
private theorem box11135_8_gram1_left_eq : splitChild? row11135Orientation.signs box11135_8_gram1_run0 0 0 3 4 (102681399283098) false = box11135_8_gram1_left := by decide +kernel

private def box11135_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram1_run0 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11135_8_gram1_right : Option (Grid 12) := box11135_8_gram1_rightRows.map Grid.ofRows
private theorem box11135_8_gram1_right_eq : splitChild? row11135Orientation.signs box11135_8_gram1_run0 0 0 3 4 (102681399283098) true = box11135_8_gram1_right := by decide +kernel

private theorem box11135_8_gram2_run : box11135_8_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_8_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_8_gram1_left

private def box11135_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram1_left 0 0 3 6 (71275484225314) false).map Grid.toRows)
private def box11135_8_gram2_left : Option (Grid 12) := box11135_8_gram2_leftRows.map Grid.ofRows
private theorem box11135_8_gram2_left_eq : splitChild? row11135Orientation.signs box11135_8_gram1_left 0 0 3 6 (71275484225314) false = box11135_8_gram2_left := by decide +kernel

private def box11135_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram1_left 0 0 3 6 (71275484225314) true).map Grid.toRows)
private def box11135_8_gram2_right : Option (Grid 12) := box11135_8_gram2_rightRows.map Grid.ofRows
private theorem box11135_8_gram2_right_eq : splitChild? row11135Orientation.signs box11135_8_gram1_left 0 0 3 6 (71275484225314) true = box11135_8_gram2_right := by decide +kernel

private def box11135_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram2_left.bind (run row11135Orientation.signs 7 0x946393b8b398b9a7b3769364ba63))).map Grid.toRows)
private def box11135_8_gram3_run0 : Option (Grid 12) := box11135_8_gram3_run0Rows.map Grid.ofRows
private theorem box11135_8_gram3_run0_eq : (box11135_8_gram2_left.bind (run row11135Orientation.signs 7 0x946393b8b398b9a7b3769364ba63)) = box11135_8_gram3_run0 := by decide +kernel

private theorem box11135_8_gram3_run : box11135_8_gram2_left.bind (run row11135Orientation.signs 7 0x946393b8b398b9a7b3769364ba63) = box11135_8_gram3_run0 :=
  box11135_8_gram3_run0_eq

def box11135_8_gram3 : Tree 12 := .close 7 0x946393b8b398b9a7b3769364ba63
private theorem box11135_8_gram3_checked : box11135_8_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_8_gram3_run (by decide +kernel)

private theorem box11135_8_gram4_run : box11135_8_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_8_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_8_gram2_right

private def box11135_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram2_right 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11135_8_gram4_left : Option (Grid 12) := box11135_8_gram4_leftRows.map Grid.ofRows
private theorem box11135_8_gram4_left_eq : splitChild? row11135Orientation.signs box11135_8_gram2_right 0 0 3 4 (62456216840595) false = box11135_8_gram4_left := by decide +kernel

private def box11135_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram2_right 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11135_8_gram4_right : Option (Grid 12) := box11135_8_gram4_rightRows.map Grid.ofRows
private theorem box11135_8_gram4_right_eq : splitChild? row11135Orientation.signs box11135_8_gram2_right 0 0 3 4 (62456216840595) true = box11135_8_gram4_right := by decide +kernel

private def box11135_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram4_left.bind (run row11135Orientation.signs 5 0xb398b9a79364ba63a643))).map Grid.toRows)
private def box11135_8_gram5_run0 : Option (Grid 12) := box11135_8_gram5_run0Rows.map Grid.ofRows
private theorem box11135_8_gram5_run0_eq : (box11135_8_gram4_left.bind (run row11135Orientation.signs 5 0xb398b9a79364ba63a643)) = box11135_8_gram5_run0 := by decide +kernel

private theorem box11135_8_gram5_run : box11135_8_gram4_left.bind (run row11135Orientation.signs 5 0xb398b9a79364ba63a643) = box11135_8_gram5_run0 :=
  box11135_8_gram5_run0_eq

private def box11135_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram5_run0 0 0 3 6 (93636106539010) false).map Grid.toRows)
private def box11135_8_gram5_left : Option (Grid 12) := box11135_8_gram5_leftRows.map Grid.ofRows
private theorem box11135_8_gram5_left_eq : splitChild? row11135Orientation.signs box11135_8_gram5_run0 0 0 3 6 (93636106539010) false = box11135_8_gram5_left := by decide +kernel

private def box11135_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram5_run0 0 0 3 6 (93636106539010) true).map Grid.toRows)
private def box11135_8_gram5_right : Option (Grid 12) := box11135_8_gram5_rightRows.map Grid.ofRows
private theorem box11135_8_gram5_right_eq : splitChild? row11135Orientation.signs box11135_8_gram5_run0 0 0 3 6 (93636106539010) true = box11135_8_gram5_right := by decide +kernel

private def box11135_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram5_left.bind (run row11135Orientation.signs 8 0xb398b9a7b3a6a9649364a673ba63a643))).map Grid.toRows)
private def box11135_8_gram6_run0 : Option (Grid 12) := box11135_8_gram6_run0Rows.map Grid.ofRows
private theorem box11135_8_gram6_run0_eq : (box11135_8_gram5_left.bind (run row11135Orientation.signs 8 0xb398b9a7b3a6a9649364a673ba63a643)) = box11135_8_gram6_run0 := by decide +kernel

private theorem box11135_8_gram6_run : box11135_8_gram5_left.bind (run row11135Orientation.signs 8 0xb398b9a7b3a6a9649364a673ba63a643) = box11135_8_gram6_run0 :=
  box11135_8_gram6_run0_eq

def box11135_8_gram6 : Tree 12 := .close 8 0xb398b9a7b3a6a9649364a673ba63a643
private theorem box11135_8_gram6_checked : box11135_8_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_8_gram6_run (by decide +kernel)

private def box11135_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram5_right.bind (run row11135Orientation.signs 1 0xba63))).map Grid.toRows)
private def box11135_8_gram7_run0 : Option (Grid 12) := box11135_8_gram7_run0Rows.map Grid.ofRows
private theorem box11135_8_gram7_run0_eq : (box11135_8_gram5_right.bind (run row11135Orientation.signs 1 0xba63)) = box11135_8_gram7_run0 := by decide +kernel

private theorem box11135_8_gram7_run : box11135_8_gram5_right.bind (run row11135Orientation.signs 1 0xba63) = box11135_8_gram7_run0 :=
  box11135_8_gram7_run0_eq

private def box11135_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram7_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11135_8_gram7_left : Option (Grid 12) := box11135_8_gram7_leftRows.map Grid.ofRows
private theorem box11135_8_gram7_left_eq : splitChild? row11135Orientation.signs box11135_8_gram7_run0 0 0 3 4 (42343625619343) false = box11135_8_gram7_left := by decide +kernel

private def box11135_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram7_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11135_8_gram7_right : Option (Grid 12) := box11135_8_gram7_rightRows.map Grid.ofRows
private theorem box11135_8_gram7_right_eq : splitChild? row11135Orientation.signs box11135_8_gram7_run0 0 0 3 4 (42343625619343) true = box11135_8_gram7_right := by decide +kernel

private def box11135_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram7_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6a964a643))).map Grid.toRows)
private def box11135_8_gram8_run0 : Option (Grid 12) := box11135_8_gram8_run0Rows.map Grid.ofRows
private theorem box11135_8_gram8_run0_eq : (box11135_8_gram7_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6a964a643)) = box11135_8_gram8_run0 := by decide +kernel

private theorem box11135_8_gram8_run : box11135_8_gram7_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6a964a643) = box11135_8_gram8_run0 :=
  box11135_8_gram8_run0_eq

def box11135_8_gram8 : Tree 12 := .close 6 0x946393b8b9a7b3a6a964a643
private theorem box11135_8_gram8_checked : box11135_8_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_8_gram8_run (by decide +kernel)

private def box11135_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram7_right.bind (run row11135Orientation.signs 20 0x32a553b4b3a4ba64a2b354a35463a2435362b432324053b8b398b9a7b4a7a96493647463a6434031))).map Grid.toRows)
private def box11135_8_gram9_run0 : Option (Grid 12) := box11135_8_gram9_run0Rows.map Grid.ofRows
private theorem box11135_8_gram9_run0_eq : (box11135_8_gram7_right.bind (run row11135Orientation.signs 20 0x32a553b4b3a4ba64a2b354a35463a2435362b432324053b8b398b9a7b4a7a96493647463a6434031)) = box11135_8_gram9_run0 := by decide +kernel

private theorem box11135_8_gram9_run : box11135_8_gram7_right.bind (run row11135Orientation.signs 20 0x32a553b4b3a4ba64a2b354a35463a2435362b432324053b8b398b9a7b4a7a96493647463a6434031) = box11135_8_gram9_run0 :=
  box11135_8_gram9_run0_eq

def box11135_8_gram9 : Tree 12 := .close 20 0x32a553b4b3a4ba64a2b354a35463a2435362b432324053b8b398b9a7b4a7a96493647463a6434031
private theorem box11135_8_gram9_checked : box11135_8_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram9_run (by decide +kernel)

def box11135_8_gram7 : Tree 12 := .split 1 0xba63 3 4 (42343625619343) box11135_8_gram8 box11135_8_gram9
private theorem box11135_8_gram7_checked : box11135_8_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_8_gram7_run box11135_8_gram7_left_eq box11135_8_gram7_right_eq box11135_8_gram8_checked box11135_8_gram9_checked

def box11135_8_gram5 : Tree 12 := .split 5 0xb398b9a79364ba63a643 3 6 (93636106539010) box11135_8_gram6 box11135_8_gram7
private theorem box11135_8_gram5_checked : box11135_8_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram5_run box11135_8_gram5_left_eq box11135_8_gram5_right_eq box11135_8_gram6_checked box11135_8_gram7_checked

private def box11135_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram4_right.bind (run row11135Orientation.signs 32 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63b263b398b9a79340ba639043936253629062634260427432b3769264a273726342636342703260327261324042632143634232404263924332409364a6434031))).map Grid.toRows)
private def box11135_8_gram10_run0 : Option (Grid 12) := box11135_8_gram10_run0Rows.map Grid.ofRows
private theorem box11135_8_gram10_run0_eq : (box11135_8_gram4_right.bind (run row11135Orientation.signs 32 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63b263b398b9a79340ba639043936253629062634260427432b3769264a273726342636342703260327261324042632143634232404263924332409364a6434031)) = box11135_8_gram10_run0 := by decide +kernel

private def box11135_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram10_run0.bind (run row11135Orientation.signs 31 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63))).map Grid.toRows)
private def box11135_8_gram10_run32 : Option (Grid 12) := box11135_8_gram10_run32Rows.map Grid.ofRows
private theorem box11135_8_gram10_run32_eq : (box11135_8_gram10_run0.bind (run row11135Orientation.signs 31 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63)) = box11135_8_gram10_run32 := by decide +kernel

private theorem box11135_8_gram10_run : box11135_8_gram4_right.bind (run row11135Orientation.signs 63 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63b263b398b9a79340ba639043936253629062634260427432b3769264a273726342636342703260327261324042632143634232404263924332409364a6434031) = box11135_8_gram10_run32 :=
  run_from_eq row11135Orientation.signs 32 31 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63b263b398b9a79340ba639043936253629062634260427432b3769264a273726342636342703260327261324042632143634232404263924332409364a6434031 box11135_8_gram10_run0_eq (box11135_8_gram10_run32_eq)

def box11135_8_gram10 : Tree 12 := .close 63 0x32a553b4b4a354a3a293a3b2b4a2ba32b43293b8b398a3b7b9a7b4a7a2b5b3a5b265b2a35463b2635362ba326532743053b8b398b9a7ba32b398b9a7ba63b263b398b9a79340ba639043936253629062634260427432b3769264a273726342636342703260327261324042632143634232404263924332409364a6434031
private theorem box11135_8_gram10_checked : box11135_8_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram10_run (by decide +kernel)

def box11135_8_gram4 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11135_8_gram5 box11135_8_gram10
private theorem box11135_8_gram4_checked : box11135_8_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_8_gram4_run box11135_8_gram4_left_eq box11135_8_gram4_right_eq box11135_8_gram5_checked box11135_8_gram10_checked

def box11135_8_gram2 : Tree 12 := .split 0 0x0 3 6 (71275484225314) box11135_8_gram3 box11135_8_gram4
private theorem box11135_8_gram2_checked : box11135_8_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram2_run box11135_8_gram2_left_eq box11135_8_gram2_right_eq box11135_8_gram3_checked box11135_8_gram4_checked

private def box11135_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_8_gram11_run0 : Option (Grid 12) := box11135_8_gram11_run0Rows.map Grid.ofRows
private theorem box11135_8_gram11_run0_eq : (box11135_8_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_8_gram11_run0 := by decide +kernel

private theorem box11135_8_gram11_run : box11135_8_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_8_gram11_run0 :=
  box11135_8_gram11_run0_eq

def box11135_8_gram11 : Tree 12 := .close 1 0x3041
private theorem box11135_8_gram11_checked : box11135_8_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram11_run (by decide +kernel)

def box11135_8_gram1 : Tree 12 := .split 1 0xb376 3 4 (102681399283098) box11135_8_gram2 box11135_8_gram11
private theorem box11135_8_gram1_checked : box11135_8_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram1_run box11135_8_gram1_left_eq box11135_8_gram1_right_eq box11135_8_gram2_checked box11135_8_gram11_checked

private def box11135_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram0_right.bind (run row11135Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11135_8_gram12_run0 : Option (Grid 12) := box11135_8_gram12_run0Rows.map Grid.ofRows
private theorem box11135_8_gram12_run0_eq : (box11135_8_gram0_right.bind (run row11135Orientation.signs 1 0x4362)) = box11135_8_gram12_run0 := by decide +kernel

private theorem box11135_8_gram12_run : box11135_8_gram0_right.bind (run row11135Orientation.signs 1 0x4362) = box11135_8_gram12_run0 :=
  box11135_8_gram12_run0_eq

private def box11135_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram12_run0 0 0 3 4 (72855627398745) false).map Grid.toRows)
private def box11135_8_gram12_left : Option (Grid 12) := box11135_8_gram12_leftRows.map Grid.ofRows
private theorem box11135_8_gram12_left_eq : splitChild? row11135Orientation.signs box11135_8_gram12_run0 0 0 3 4 (72855627398745) false = box11135_8_gram12_left := by decide +kernel

private def box11135_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram12_run0 0 0 3 4 (72855627398745) true).map Grid.toRows)
private def box11135_8_gram12_right : Option (Grid 12) := box11135_8_gram12_rightRows.map Grid.ofRows
private theorem box11135_8_gram12_right_eq : splitChild? row11135Orientation.signs box11135_8_gram12_run0 0 0 3 4 (72855627398745) true = box11135_8_gram12_right := by decide +kernel

private def box11135_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram12_left.bind (run row11135Orientation.signs 9 0x321021303210726121303210213063943264))).map Grid.toRows)
private def box11135_8_gram13_run0 : Option (Grid 12) := box11135_8_gram13_run0Rows.map Grid.ofRows
private theorem box11135_8_gram13_run0_eq : (box11135_8_gram12_left.bind (run row11135Orientation.signs 9 0x321021303210726121303210213063943264)) = box11135_8_gram13_run0 := by decide +kernel

private theorem box11135_8_gram13_run : box11135_8_gram12_left.bind (run row11135Orientation.signs 9 0x321021303210726121303210213063943264) = box11135_8_gram13_run0 :=
  box11135_8_gram13_run0_eq

private def box11135_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram13_run0 0 0 3 6 (143349039870966) false).map Grid.toRows)
private def box11135_8_gram13_left : Option (Grid 12) := box11135_8_gram13_leftRows.map Grid.ofRows
private theorem box11135_8_gram13_left_eq : splitChild? row11135Orientation.signs box11135_8_gram13_run0 0 0 3 6 (143349039870966) false = box11135_8_gram13_left := by decide +kernel

private def box11135_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram13_run0 0 0 3 6 (143349039870966) true).map Grid.toRows)
private def box11135_8_gram13_right : Option (Grid 12) := box11135_8_gram13_rightRows.map Grid.ofRows
private theorem box11135_8_gram13_right_eq : splitChild? row11135Orientation.signs box11135_8_gram13_run0 0 0 3 6 (143349039870966) true = box11135_8_gram13_right := by decide +kernel

private theorem box11135_8_gram14_run : box11135_8_gram13_left.bind (run row11135Orientation.signs 0 0x0) = box11135_8_gram13_left :=
  run_from_zero row11135Orientation.signs 0 box11135_8_gram13_left

private def box11135_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram13_left 0 0 3 4 (47543330898418) false).map Grid.toRows)
private def box11135_8_gram14_left : Option (Grid 12) := box11135_8_gram14_leftRows.map Grid.ofRows
private theorem box11135_8_gram14_left_eq : splitChild? row11135Orientation.signs box11135_8_gram13_left 0 0 3 4 (47543330898418) false = box11135_8_gram14_left := by decide +kernel

private def box11135_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram13_left 0 0 3 4 (47543330898418) true).map Grid.toRows)
private def box11135_8_gram14_right : Option (Grid 12) := box11135_8_gram14_rightRows.map Grid.ofRows
private theorem box11135_8_gram14_right_eq : splitChild? row11135Orientation.signs box11135_8_gram13_left 0 0 3 4 (47543330898418) true = box11135_8_gram14_right := by decide +kernel

private def box11135_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram14_left.bind (run row11135Orientation.signs 6 0x743232107263213032644031))).map Grid.toRows)
private def box11135_8_gram15_run0 : Option (Grid 12) := box11135_8_gram15_run0Rows.map Grid.ofRows
private theorem box11135_8_gram15_run0_eq : (box11135_8_gram14_left.bind (run row11135Orientation.signs 6 0x743232107263213032644031)) = box11135_8_gram15_run0 := by decide +kernel

private theorem box11135_8_gram15_run : box11135_8_gram14_left.bind (run row11135Orientation.signs 6 0x743232107263213032644031) = box11135_8_gram15_run0 :=
  box11135_8_gram15_run0_eq

private def box11135_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram15_run0 0 0 3 6 (129672884361836) false).map Grid.toRows)
private def box11135_8_gram15_left : Option (Grid 12) := box11135_8_gram15_leftRows.map Grid.ofRows
private theorem box11135_8_gram15_left_eq : splitChild? row11135Orientation.signs box11135_8_gram15_run0 0 0 3 6 (129672884361836) false = box11135_8_gram15_left := by decide +kernel

private def box11135_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram15_run0 0 0 3 6 (129672884361836) true).map Grid.toRows)
private def box11135_8_gram15_right : Option (Grid 12) := box11135_8_gram15_rightRows.map Grid.ofRows
private theorem box11135_8_gram15_right_eq : splitChild? row11135Orientation.signs box11135_8_gram15_run0 0 0 3 6 (129672884361836) true = box11135_8_gram15_right := by decide +kernel

private def box11135_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram15_left.bind (run row11135Orientation.signs 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643))).map Grid.toRows)
private def box11135_8_gram16_run0 : Option (Grid 12) := box11135_8_gram16_run0Rows.map Grid.ofRows
private theorem box11135_8_gram16_run0_eq : (box11135_8_gram15_left.bind (run row11135Orientation.signs 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643)) = box11135_8_gram16_run0 := by decide +kernel

private theorem box11135_8_gram16_run : box11135_8_gram15_left.bind (run row11135Orientation.signs 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643) = box11135_8_gram16_run0 :=
  box11135_8_gram16_run0_eq

private def box11135_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram16_run0 0 0 3 4 (34887182648255) false).map Grid.toRows)
private def box11135_8_gram16_left : Option (Grid 12) := box11135_8_gram16_leftRows.map Grid.ofRows
private theorem box11135_8_gram16_left_eq : splitChild? row11135Orientation.signs box11135_8_gram16_run0 0 0 3 4 (34887182648255) false = box11135_8_gram16_left := by decide +kernel

private def box11135_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_8_gram16_run0 0 0 3 4 (34887182648255) true).map Grid.toRows)
private def box11135_8_gram16_right : Option (Grid 12) := box11135_8_gram16_rightRows.map Grid.ofRows
private theorem box11135_8_gram16_right_eq : splitChild? row11135Orientation.signs box11135_8_gram16_run0 0 0 3 4 (34887182648255) true = box11135_8_gram16_right := by decide +kernel

private def box11135_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram16_left.bind (run row11135Orientation.signs 14 0xb2433240b398b9a7b4a7b2a5a9649364ba637463a643a243b3424031))).map Grid.toRows)
private def box11135_8_gram17_run0 : Option (Grid 12) := box11135_8_gram17_run0Rows.map Grid.ofRows
private theorem box11135_8_gram17_run0_eq : (box11135_8_gram16_left.bind (run row11135Orientation.signs 14 0xb2433240b398b9a7b4a7b2a5a9649364ba637463a643a243b3424031)) = box11135_8_gram17_run0 := by decide +kernel

private theorem box11135_8_gram17_run : box11135_8_gram16_left.bind (run row11135Orientation.signs 14 0xb2433240b398b9a7b4a7b2a5a9649364ba637463a643a243b3424031) = box11135_8_gram17_run0 :=
  box11135_8_gram17_run0_eq

def box11135_8_gram17 : Tree 12 := .close 14 0xb2433240b398b9a7b4a7b2a5a9649364ba637463a643a243b3424031
private theorem box11135_8_gram17_checked : box11135_8_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11135_8_gram17_run (by decide +kernel)

private def box11135_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_8_gram18_run0 : Option (Grid 12) := box11135_8_gram18_run0Rows.map Grid.ofRows
private theorem box11135_8_gram18_run0_eq : (box11135_8_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_8_gram18_run0 := by decide +kernel

private theorem box11135_8_gram18_run : box11135_8_gram16_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_8_gram18_run0 :=
  box11135_8_gram18_run0_eq

def box11135_8_gram18 : Tree 12 := .close 3 0x432032644031
private theorem box11135_8_gram18_checked : box11135_8_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram18_run (by decide +kernel)

def box11135_8_gram16 : Tree 12 := .split 11 0xb398b9a7b4a7ba63b398b9a7a9649364ba637463a643 3 4 (34887182648255) box11135_8_gram17 box11135_8_gram18
private theorem box11135_8_gram16_checked : box11135_8_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram16_run box11135_8_gram16_left_eq box11135_8_gram16_right_eq box11135_8_gram17_checked box11135_8_gram18_checked

private def box11135_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram15_right.bind (run row11135Orientation.signs 32 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342514271323210849654a35463726342635362213032108694b1837463a9439243914365b221308496b986b386936453643264b073846381637063a64386316031))).map Grid.toRows)
private def box11135_8_gram19_run0 : Option (Grid 12) := box11135_8_gram19_run0Rows.map Grid.ofRows
private theorem box11135_8_gram19_run0_eq : (box11135_8_gram15_right.bind (run row11135Orientation.signs 32 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342514271323210849654a35463726342635362213032108694b1837463a9439243914365b221308496b986b386936453643264b073846381637063a64386316031)) = box11135_8_gram19_run0 := by decide +kernel

private def box11135_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram19_run0.bind (run row11135Orientation.signs 32 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342))).map Grid.toRows)
private def box11135_8_gram19_run32 : Option (Grid 12) := box11135_8_gram19_run32Rows.map Grid.ofRows
private theorem box11135_8_gram19_run32_eq : (box11135_8_gram19_run0.bind (run row11135Orientation.signs 32 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342)) = box11135_8_gram19_run32 := by decide +kernel

private def box11135_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram19_run32.bind (run row11135Orientation.signs 32 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3))).map Grid.toRows)
private def box11135_8_gram19_run64 : Option (Grid 12) := box11135_8_gram19_run64Rows.map Grid.ofRows
private theorem box11135_8_gram19_run64_eq : (box11135_8_gram19_run32.bind (run row11135Orientation.signs 32 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3)) = box11135_8_gram19_run64 := by decide +kernel

private def box11135_8_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram19_run64.bind (run row11135Orientation.signs 11 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a142))).map Grid.toRows)
private def box11135_8_gram19_run96 : Option (Grid 12) := box11135_8_gram19_run96Rows.map Grid.ofRows
private theorem box11135_8_gram19_run96_eq : (box11135_8_gram19_run64.bind (run row11135Orientation.signs 11 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a142)) = box11135_8_gram19_run96 := by decide +kernel

private theorem box11135_8_gram19_run : box11135_8_gram15_right.bind (run row11135Orientation.signs 107 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342514271323210849654a35463726342635362213032108694b1837463a9439243914365b221308496b986b386936453643264b073846381637063a64386316031) = box11135_8_gram19_run96 :=
  run_from_eq row11135Orientation.signs 32 75 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342514271323210849654a35463726342635362213032108694b1837463a9439243914365b221308496b986b386936453643264b073846381637063a64386316031 box11135_8_gram19_run0_eq (run_from_eq row11135Orientation.signs 32 43 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342 box11135_8_gram19_run32_eq (run_from_eq row11135Orientation.signs 32 11 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3 box11135_8_gram19_run64_eq (box11135_8_gram19_run96_eq)))

def box11135_8_gram19 : Tree 12 := .close 107 0x921091b890b8b9a7b1a5ba64a94351b2ba52b052a1425142b271b42193b8b198b9a751b6b986a2b550b4ba64b25454a3a2439162b452b152b0525342514250427132b271b42121303210b198b098b9a7b265ba6454a3726342635342b1426521b42121303210b4a7b26554a3b483b063ba7291629062b1525342514271326032b2716521742121308496869454a372634263a2435342514271323210849654a35463726342635362213032108694b1837463a9439243914365b221308496b986b386936453643264b073846381637063a64386316031
private theorem box11135_8_gram19_checked : box11135_8_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram19_run (by decide +kernel)

def box11135_8_gram15 : Tree 12 := .split 6 0x743232107263213032644031 3 6 (129672884361836) box11135_8_gram16 box11135_8_gram19
private theorem box11135_8_gram15_checked : box11135_8_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram15_run box11135_8_gram15_left_eq box11135_8_gram15_right_eq box11135_8_gram16_checked box11135_8_gram19_checked

private def box11135_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_8_gram20_run0 : Option (Grid 12) := box11135_8_gram20_run0Rows.map Grid.ofRows
private theorem box11135_8_gram20_run0_eq : (box11135_8_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_8_gram20_run0 := by decide +kernel

private theorem box11135_8_gram20_run : box11135_8_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_8_gram20_run0 :=
  box11135_8_gram20_run0_eq

def box11135_8_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11135_8_gram20_checked : box11135_8_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram20_run (by decide +kernel)

def box11135_8_gram14 : Tree 12 := .split 0 0x0 3 4 (47543330898418) box11135_8_gram15 box11135_8_gram20
private theorem box11135_8_gram14_checked : box11135_8_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram14_run box11135_8_gram14_left_eq box11135_8_gram14_right_eq box11135_8_gram15_checked box11135_8_gram20_checked

private def box11135_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram13_right.bind (run row11135Orientation.signs 32 0xb2a5ba64a2434362b261b4214230613021303210b4a7b186a69486943264ba93b1837463a943603240317421432161302130b4968496b986b38663949364326460838463726342638163a6434362326186316031))).map Grid.toRows)
private def box11135_8_gram21_run0 : Option (Grid 12) := box11135_8_gram21_run0Rows.map Grid.ofRows
private theorem box11135_8_gram21_run0_eq : (box11135_8_gram13_right.bind (run row11135Orientation.signs 32 0xb2a5ba64a2434362b261b4214230613021303210b4a7b186a69486943264ba93b1837463a943603240317421432161302130b4968496b986b38663949364326460838463726342638163a6434362326186316031)) = box11135_8_gram21_run0 := by decide +kernel

private def box11135_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram21_run0.bind (run row11135Orientation.signs 10 0xb2a5ba64a2434362b261b4214230613021303210))).map Grid.toRows)
private def box11135_8_gram21_run32 : Option (Grid 12) := box11135_8_gram21_run32Rows.map Grid.ofRows
private theorem box11135_8_gram21_run32_eq : (box11135_8_gram21_run0.bind (run row11135Orientation.signs 10 0xb2a5ba64a2434362b261b4214230613021303210)) = box11135_8_gram21_run32 := by decide +kernel

private theorem box11135_8_gram21_run : box11135_8_gram13_right.bind (run row11135Orientation.signs 42 0xb2a5ba64a2434362b261b4214230613021303210b4a7b186a69486943264ba93b1837463a943603240317421432161302130b4968496b986b38663949364326460838463726342638163a6434362326186316031) = box11135_8_gram21_run32 :=
  run_from_eq row11135Orientation.signs 32 10 0xb2a5ba64a2434362b261b4214230613021303210b4a7b186a69486943264ba93b1837463a943603240317421432161302130b4968496b986b38663949364326460838463726342638163a6434362326186316031 box11135_8_gram21_run0_eq (box11135_8_gram21_run32_eq)

def box11135_8_gram21 : Tree 12 := .close 42 0xb2a5ba64a2434362b261b4214230613021303210b4a7b186a69486943264ba93b1837463a943603240317421432161302130b4968496b986b38663949364326460838463726342638163a6434362326186316031
private theorem box11135_8_gram21_checked : box11135_8_gram21.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram21_run (by decide +kernel)

def box11135_8_gram13 : Tree 12 := .split 9 0x321021303210726121303210213063943264 3 6 (143349039870966) box11135_8_gram14 box11135_8_gram21
private theorem box11135_8_gram13_checked : box11135_8_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11135_8_gram13_run box11135_8_gram13_left_eq box11135_8_gram13_right_eq box11135_8_gram14_checked box11135_8_gram21_checked

private def box11135_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_8_gram12_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_8_gram22_run0 : Option (Grid 12) := box11135_8_gram22_run0Rows.map Grid.ofRows
private theorem box11135_8_gram22_run0_eq : (box11135_8_gram12_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_8_gram22_run0 := by decide +kernel

private theorem box11135_8_gram22_run : box11135_8_gram12_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_8_gram22_run0 :=
  box11135_8_gram22_run0_eq

def box11135_8_gram22 : Tree 12 := .close 2 0x31203264
private theorem box11135_8_gram22_checked : box11135_8_gram22.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box11135_8_gram22_run (by decide +kernel)

def box11135_8_gram12 : Tree 12 := .split 1 0x4362 3 4 (72855627398745) box11135_8_gram13 box11135_8_gram22
private theorem box11135_8_gram12_checked : box11135_8_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_8_gram12_run box11135_8_gram12_left_eq box11135_8_gram12_right_eq box11135_8_gram13_checked box11135_8_gram22_checked

def box11135_8_gram0 : Tree 12 := .split 4 0x74a985b6b26565b2 3 6 (115996728852706) box11135_8_gram1 box11135_8_gram12
private theorem box11135_8_gram0_checked : box11135_8_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_8_start = true :=
  Tree.checkToFrom_split_eq box11135_8_gram0_run box11135_8_gram0_left_eq box11135_8_gram0_right_eq box11135_8_gram1_checked box11135_8_gram12_checked

def box11135_8 : CoherenceTree 12 := .box box11135_8_gram0

theorem box11135_8_checked : box11135_8.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11135_8_gram0)
    box11135_8_start_eq box11135_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
