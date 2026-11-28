module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11391_0_start : Option (Grid 12) := box11391_0_startRows.map Grid.ofRows
private theorem box11391_0_start_eq : (some (angleStart row11391Pattern row11391Cuts (203787883138514, 204157319045446))) = box11391_0_start := by decide +kernel

private def box11391_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_start.bind (run row11391Orientation.signs 9 0x40312130a2b6b276a3848143b37243813270))).map Grid.toRows)
private def box11391_0_gram0_run0 : Option (Grid 12) := box11391_0_gram0_run0Rows.map Grid.ofRows
private theorem box11391_0_gram0_run0_eq : (box11391_0_start.bind (run row11391Orientation.signs 9 0x40312130a2b6b276a3848143b37243813270)) = box11391_0_gram0_run0 := by decide +kernel

private theorem box11391_0_gram0_run : box11391_0_start.bind (run row11391Orientation.signs 9 0x40312130a2b6b276a3848143b37243813270) = box11391_0_gram0_run0 :=
  box11391_0_gram0_run0_eq

private def box11391_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram0_run0 0 0 5 10 (108883598559678) false).map Grid.toRows)
private def box11391_0_gram0_left : Option (Grid 12) := box11391_0_gram0_leftRows.map Grid.ofRows
private theorem box11391_0_gram0_left_eq : splitChild? row11391Orientation.signs box11391_0_gram0_run0 0 0 5 10 (108883598559678) false = box11391_0_gram0_left := by decide +kernel

private def box11391_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram0_run0 0 0 5 10 (108883598559678) true).map Grid.toRows)
private def box11391_0_gram0_right : Option (Grid 12) := box11391_0_gram0_rightRows.map Grid.ofRows
private theorem box11391_0_gram0_right_eq : splitChild? row11391Orientation.signs box11391_0_gram0_run0 0 0 5 10 (108883598559678) true = box11391_0_gram0_right := by decide +kernel

private theorem box11391_0_gram1_run : box11391_0_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram0_left

private def box11391_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram0_left 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box11391_0_gram1_left : Option (Grid 12) := box11391_0_gram1_leftRows.map Grid.ofRows
private theorem box11391_0_gram1_left_eq : splitChild? row11391Orientation.signs box11391_0_gram0_left 0 0 5 11 (-108883598559678) false = box11391_0_gram1_left := by decide +kernel

private def box11391_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram0_left 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box11391_0_gram1_right : Option (Grid 12) := box11391_0_gram1_rightRows.map Grid.ofRows
private theorem box11391_0_gram1_right_eq : splitChild? row11391Orientation.signs box11391_0_gram0_left 0 0 5 11 (-108883598559678) true = box11391_0_gram1_right := by decide +kernel

private def box11391_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram1_left.bind (run row11391Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11391_0_gram2_run0 : Option (Grid 12) := box11391_0_gram2_run0Rows.map Grid.ofRows
private theorem box11391_0_gram2_run0_eq : (box11391_0_gram1_left.bind (run row11391Orientation.signs 1 0x65ba)) = box11391_0_gram2_run0 := by decide +kernel

private theorem box11391_0_gram2_run : box11391_0_gram1_left.bind (run row11391Orientation.signs 1 0x65ba) = box11391_0_gram2_run0 :=
  box11391_0_gram2_run0_eq

private def box11391_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram2_run0 0 0 5 10 (61246738316794) false).map Grid.toRows)
private def box11391_0_gram2_left : Option (Grid 12) := box11391_0_gram2_leftRows.map Grid.ofRows
private theorem box11391_0_gram2_left_eq : splitChild? row11391Orientation.signs box11391_0_gram2_run0 0 0 5 10 (61246738316794) false = box11391_0_gram2_left := by decide +kernel

private def box11391_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram2_run0 0 0 5 10 (61246738316794) true).map Grid.toRows)
private def box11391_0_gram2_right : Option (Grid 12) := box11391_0_gram2_rightRows.map Grid.ofRows
private theorem box11391_0_gram2_right_eq : splitChild? row11391Orientation.signs box11391_0_gram2_run0 0 0 5 10 (61246738316794) true = box11391_0_gram2_right := by decide +kernel

private def box11391_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram2_left.bind (run row11391Orientation.signs 32 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6b87587b486b4b86486a998a6b87587b486b4b87587b4b86486a998a686a998a674b586a9b4a998a6b4a6b8a586a5b875a465875365ba86a953b798a6b5a686a5))).map Grid.toRows)
private def box11391_0_gram3_run0 : Option (Grid 12) := box11391_0_gram3_run0Rows.map Grid.ofRows
private theorem box11391_0_gram3_run0_eq : (box11391_0_gram2_left.bind (run row11391Orientation.signs 32 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6b87587b486b4b86486a998a6b87587b486b4b87587b4b86486a998a686a998a674b586a9b4a998a6b4a6b8a586a5b875a465875365ba86a953b798a6b5a686a5)) = box11391_0_gram3_run0 := by decide +kernel

private def box11391_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram3_run0.bind (run row11391Orientation.signs 19 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6))).map Grid.toRows)
private def box11391_0_gram3_run32 : Option (Grid 12) := box11391_0_gram3_run32Rows.map Grid.ofRows
private theorem box11391_0_gram3_run32_eq : (box11391_0_gram3_run0.bind (run row11391Orientation.signs 19 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6)) = box11391_0_gram3_run32 := by decide +kernel

private theorem box11391_0_gram3_run : box11391_0_gram2_left.bind (run row11391Orientation.signs 51 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6b87587b486b4b86486a998a6b87587b486b4b87587b4b86486a998a686a998a674b586a9b4a998a6b4a6b8a586a5b875a465875365ba86a953b798a6b5a686a5) = box11391_0_gram3_run32 :=
  run_from_eq row11391Orientation.signs 32 19 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6b87587b486b4b86486a998a6b87587b486b4b87587b4b86486a998a686a998a674b586a9b4a998a6b4a6b8a586a5b875a465875365ba86a953b798a6b5a686a5 box11391_0_gram3_run0_eq (box11391_0_gram3_run32_eq)

def box11391_0_gram3 : Tree 12 := .close 51 0x84b7b8a674b586ba86a9b4a9a4b8a498b8a6b87587b486b4b86498ba86a9b4a9a4b8a49898a6b87587b486b4b86486a998a6b87587b486b4b87587b4b86486a998a686a998a674b586a9b4a998a6b4a6b8a586a5b875a465875365ba86a953b798a6b5a686a5
private theorem box11391_0_gram3_checked : box11391_0_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram3_run (by decide +kernel)

private theorem box11391_0_gram4_run : box11391_0_gram2_right.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram2_right :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram2_right

private def box11391_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram2_right 0 0 5 11 (-154995365013263) false).map Grid.toRows)
private def box11391_0_gram4_left : Option (Grid 12) := box11391_0_gram4_leftRows.map Grid.ofRows
private theorem box11391_0_gram4_left_eq : splitChild? row11391Orientation.signs box11391_0_gram2_right 0 0 5 11 (-154995365013263) false = box11391_0_gram4_left := by decide +kernel

private def box11391_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram2_right 0 0 5 11 (-154995365013263) true).map Grid.toRows)
private def box11391_0_gram4_right : Option (Grid 12) := box11391_0_gram4_rightRows.map Grid.ofRows
private theorem box11391_0_gram4_right_eq : splitChild? row11391Orientation.signs box11391_0_gram2_right 0 0 5 11 (-154995365013263) true = box11391_0_gram4_right := by decide +kernel

private def box11391_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram4_left.bind (run row11391Orientation.signs 13 0xb2a7a297a796a7858764a7b976b974b586a597b265bab275b465))).map Grid.toRows)
private def box11391_0_gram5_run0 : Option (Grid 12) := box11391_0_gram5_run0Rows.map Grid.ofRows
private theorem box11391_0_gram5_run0_eq : (box11391_0_gram4_left.bind (run row11391Orientation.signs 13 0xb2a7a297a796a7858764a7b976b974b586a597b265bab275b465)) = box11391_0_gram5_run0 := by decide +kernel

private theorem box11391_0_gram5_run : box11391_0_gram4_left.bind (run row11391Orientation.signs 13 0xb2a7a297a796a7858764a7b976b974b586a597b265bab275b465) = box11391_0_gram5_run0 :=
  box11391_0_gram5_run0_eq

def box11391_0_gram5 : Tree 12 := .close 13 0xb2a7a297a796a7858764a7b976b974b586a597b265bab275b465
private theorem box11391_0_gram5_checked : box11391_0_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram5_run (by decide +kernel)

private def box11391_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram4_right.bind (run row11391Orientation.signs 5 0xa7b997b5875395ba53b7))).map Grid.toRows)
private def box11391_0_gram6_run0 : Option (Grid 12) := box11391_0_gram6_run0Rows.map Grid.ofRows
private theorem box11391_0_gram6_run0_eq : (box11391_0_gram4_right.bind (run row11391Orientation.signs 5 0xa7b997b5875395ba53b7)) = box11391_0_gram6_run0 := by decide +kernel

private theorem box11391_0_gram6_run : box11391_0_gram4_right.bind (run row11391Orientation.signs 5 0xa7b997b5875395ba53b7) = box11391_0_gram6_run0 :=
  box11391_0_gram6_run0_eq

private def box11391_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram6_run0 0 0 5 10 (85065168438236) false).map Grid.toRows)
private def box11391_0_gram6_left : Option (Grid 12) := box11391_0_gram6_leftRows.map Grid.ofRows
private theorem box11391_0_gram6_left_eq : splitChild? row11391Orientation.signs box11391_0_gram6_run0 0 0 5 10 (85065168438236) false = box11391_0_gram6_left := by decide +kernel

private def box11391_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram6_run0 0 0 5 10 (85065168438236) true).map Grid.toRows)
private def box11391_0_gram6_right : Option (Grid 12) := box11391_0_gram6_rightRows.map Grid.ofRows
private theorem box11391_0_gram6_right_eq : splitChild? row11391Orientation.signs box11391_0_gram6_run0 0 0 5 10 (85065168438236) true = box11391_0_gram6_right := by decide +kernel

private def box11391_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram6_left.bind (run row11391Orientation.signs 20 0x74bab4a9a4b7b4a7a7b5a785876474b5b4a9a475a7b976b997b574b586a5b495a46595ba65baa785))).map Grid.toRows)
private def box11391_0_gram7_run0 : Option (Grid 12) := box11391_0_gram7_run0Rows.map Grid.ofRows
private theorem box11391_0_gram7_run0_eq : (box11391_0_gram6_left.bind (run row11391Orientation.signs 20 0x74bab4a9a4b7b4a7a7b5a785876474b5b4a9a475a7b976b997b574b586a5b495a46595ba65baa785)) = box11391_0_gram7_run0 := by decide +kernel

private theorem box11391_0_gram7_run : box11391_0_gram6_left.bind (run row11391Orientation.signs 20 0x74bab4a9a4b7b4a7a7b5a785876474b5b4a9a475a7b976b997b574b586a5b495a46595ba65baa785) = box11391_0_gram7_run0 :=
  box11391_0_gram7_run0_eq

def box11391_0_gram7 : Tree 12 := .close 20 0x74bab4a9a4b7b4a7a7b5a785876474b5b4a9a475a7b976b997b574b586a5b495a46595ba65baa785
private theorem box11391_0_gram7_checked : box11391_0_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram7_run (by decide +kernel)

private def box11391_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram6_right.bind (run row11391Orientation.signs 7 0x76b976a997b697ba76baa7b5a785))).map Grid.toRows)
private def box11391_0_gram8_run0 : Option (Grid 12) := box11391_0_gram8_run0Rows.map Grid.ofRows
private theorem box11391_0_gram8_run0_eq : (box11391_0_gram6_right.bind (run row11391Orientation.signs 7 0x76b976a997b697ba76baa7b5a785)) = box11391_0_gram8_run0 := by decide +kernel

private theorem box11391_0_gram8_run : box11391_0_gram6_right.bind (run row11391Orientation.signs 7 0x76b976a997b697ba76baa7b5a785) = box11391_0_gram8_run0 :=
  box11391_0_gram8_run0_eq

def box11391_0_gram8 : Tree 12 := .close 7 0x76b976a997b697ba76baa7b5a785
private theorem box11391_0_gram8_checked : box11391_0_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram8_run (by decide +kernel)

def box11391_0_gram6 : Tree 12 := .split 5 0xa7b997b5875395ba53b7 5 10 (85065168438236) box11391_0_gram7 box11391_0_gram8
private theorem box11391_0_gram6_checked : box11391_0_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram6_run box11391_0_gram6_left_eq box11391_0_gram6_right_eq box11391_0_gram7_checked box11391_0_gram8_checked

def box11391_0_gram4 : Tree 12 := .split 0 0x0 5 11 (-154995365013263) box11391_0_gram5 box11391_0_gram6
private theorem box11391_0_gram4_checked : box11391_0_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram4_run box11391_0_gram4_left_eq box11391_0_gram4_right_eq box11391_0_gram5_checked box11391_0_gram6_checked

def box11391_0_gram2 : Tree 12 := .split 1 0x65ba 5 10 (61246738316794) box11391_0_gram3 box11391_0_gram4
private theorem box11391_0_gram2_checked : box11391_0_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram2_run box11391_0_gram2_left_eq box11391_0_gram2_right_eq box11391_0_gram3_checked box11391_0_gram4_checked

private theorem box11391_0_gram9_run : box11391_0_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram1_right

private def box11391_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram1_right 0 0 5 10 (61246738316794) false).map Grid.toRows)
private def box11391_0_gram9_left : Option (Grid 12) := box11391_0_gram9_leftRows.map Grid.ofRows
private theorem box11391_0_gram9_left_eq : splitChild? row11391Orientation.signs box11391_0_gram1_right 0 0 5 10 (61246738316794) false = box11391_0_gram9_left := by decide +kernel

private def box11391_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram1_right 0 0 5 10 (61246738316794) true).map Grid.toRows)
private def box11391_0_gram9_right : Option (Grid 12) := box11391_0_gram9_rightRows.map Grid.ofRows
private theorem box11391_0_gram9_right_eq : splitChild? row11391Orientation.signs box11391_0_gram1_right 0 0 5 10 (61246738316794) true = box11391_0_gram9_right := by decide +kernel

private def box11391_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram9_left.bind (run row11391Orientation.signs 7 0x86a998a686a998a686a595ba65ba))).map Grid.toRows)
private def box11391_0_gram10_run0 : Option (Grid 12) := box11391_0_gram10_run0Rows.map Grid.ofRows
private theorem box11391_0_gram10_run0_eq : (box11391_0_gram9_left.bind (run row11391Orientation.signs 7 0x86a998a686a998a686a595ba65ba)) = box11391_0_gram10_run0 := by decide +kernel

private theorem box11391_0_gram10_run : box11391_0_gram9_left.bind (run row11391Orientation.signs 7 0x86a998a686a998a686a595ba65ba) = box11391_0_gram10_run0 :=
  box11391_0_gram10_run0_eq

private def box11391_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram10_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11391_0_gram10_left : Option (Grid 12) := box11391_0_gram10_leftRows.map Grid.ofRows
private theorem box11391_0_gram10_left_eq : splitChild? row11391Orientation.signs box11391_0_gram10_run0 0 0 5 11 (-61246738316794) false = box11391_0_gram10_left := by decide +kernel

private def box11391_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram10_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11391_0_gram10_right : Option (Grid 12) := box11391_0_gram10_rightRows.map Grid.ofRows
private theorem box11391_0_gram10_right_eq : splitChild? row11391Orientation.signs box11391_0_gram10_run0 0 0 5 11 (-61246738316794) true = box11391_0_gram10_right := by decide +kernel

private def box11391_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram10_left.bind (run row11391Orientation.signs 32 0x86ba86b986a9b87587b498ba74b5b87587b4b8648732b8a9b4a9a49898a6a4b574b582a586a9b4a998a6a4b586a9b4a9a49898a6a4b586a5b49595ba65ba86a998a6b875))).map Grid.toRows)
private def box11391_0_gram11_run0 : Option (Grid 12) := box11391_0_gram11_run0Rows.map Grid.ofRows
private theorem box11391_0_gram11_run0_eq : (box11391_0_gram10_left.bind (run row11391Orientation.signs 32 0x86ba86b986a9b87587b498ba74b5b87587b4b8648732b8a9b4a9a49898a6a4b574b582a586a9b4a998a6a4b586a9b4a9a49898a6a4b586a5b49595ba65ba86a998a6b875)) = box11391_0_gram11_run0 := by decide +kernel

private def box11391_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram11_run0.bind (run row11391Orientation.signs 2 0x86ba86b9))).map Grid.toRows)
private def box11391_0_gram11_run32 : Option (Grid 12) := box11391_0_gram11_run32Rows.map Grid.ofRows
private theorem box11391_0_gram11_run32_eq : (box11391_0_gram11_run0.bind (run row11391Orientation.signs 2 0x86ba86b9)) = box11391_0_gram11_run32 := by decide +kernel

private theorem box11391_0_gram11_run : box11391_0_gram10_left.bind (run row11391Orientation.signs 34 0x86ba86b986a9b87587b498ba74b5b87587b4b8648732b8a9b4a9a49898a6a4b574b582a586a9b4a998a6a4b586a9b4a9a49898a6a4b586a5b49595ba65ba86a998a6b875) = box11391_0_gram11_run32 :=
  run_from_eq row11391Orientation.signs 32 2 0x86ba86b986a9b87587b498ba74b5b87587b4b8648732b8a9b4a9a49898a6a4b574b582a586a9b4a998a6a4b586a9b4a9a49898a6a4b586a5b49595ba65ba86a998a6b875 box11391_0_gram11_run0_eq (box11391_0_gram11_run32_eq)

def box11391_0_gram11 : Tree 12 := .close 34 0x86ba86b986a9b87587b498ba74b5b87587b4b8648732b8a9b4a9a49898a6a4b574b582a586a9b4a998a6a4b586a9b4a9a49898a6a4b586a5b49595ba65ba86a998a6b875
private theorem box11391_0_gram11_checked : box11391_0_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram11_run (by decide +kernel)

private def box11391_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram10_right.bind (run row11391Orientation.signs 23 0xba85b875a5b2b5a2a2b6b896b276b2a5879276b9b8a986a997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5))).map Grid.toRows)
private def box11391_0_gram12_run0 : Option (Grid 12) := box11391_0_gram12_run0Rows.map Grid.ofRows
private theorem box11391_0_gram12_run0_eq : (box11391_0_gram10_right.bind (run row11391Orientation.signs 23 0xba85b875a5b2b5a2a2b6b896b276b2a5879276b9b8a986a997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5)) = box11391_0_gram12_run0 := by decide +kernel

private theorem box11391_0_gram12_run : box11391_0_gram10_right.bind (run row11391Orientation.signs 23 0xba85b875a5b2b5a2a2b6b896b276b2a5879276b9b8a986a997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5) = box11391_0_gram12_run0 :=
  box11391_0_gram12_run0_eq

def box11391_0_gram12 : Tree 12 := .close 23 0xba85b875a5b2b5a2a2b6b896b276b2a5879276b9b8a986a997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5
private theorem box11391_0_gram12_checked : box11391_0_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram12_run (by decide +kernel)

def box11391_0_gram10 : Tree 12 := .split 7 0x86a998a686a998a686a595ba65ba 5 11 (-61246738316794) box11391_0_gram11 box11391_0_gram12
private theorem box11391_0_gram10_checked : box11391_0_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram10_run box11391_0_gram10_left_eq box11391_0_gram10_right_eq box11391_0_gram11_checked box11391_0_gram12_checked

private def box11391_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram9_right.bind (run row11391Orientation.signs 1 0xa785))).map Grid.toRows)
private def box11391_0_gram13_run0 : Option (Grid 12) := box11391_0_gram13_run0Rows.map Grid.ofRows
private theorem box11391_0_gram13_run0_eq : (box11391_0_gram9_right.bind (run row11391Orientation.signs 1 0xa785)) = box11391_0_gram13_run0 := by decide +kernel

private theorem box11391_0_gram13_run : box11391_0_gram9_right.bind (run row11391Orientation.signs 1 0xa785) = box11391_0_gram13_run0 :=
  box11391_0_gram13_run0_eq

private def box11391_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram13_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11391_0_gram13_left : Option (Grid 12) := box11391_0_gram13_leftRows.map Grid.ofRows
private theorem box11391_0_gram13_left_eq : splitChild? row11391Orientation.signs box11391_0_gram13_run0 0 0 5 11 (-61246738316794) false = box11391_0_gram13_left := by decide +kernel

private def box11391_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram13_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11391_0_gram13_right : Option (Grid 12) := box11391_0_gram13_rightRows.map Grid.ofRows
private theorem box11391_0_gram13_right_eq : splitChild? row11391Orientation.signs box11391_0_gram13_run0 0 0 5 11 (-61246738316794) true = box11391_0_gram13_right := by decide +kernel

private theorem box11391_0_gram14_run : box11391_0_gram13_left.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram13_left :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram13_left

private def box11391_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram13_left 0 0 5 10 (85065168438236) false).map Grid.toRows)
private def box11391_0_gram14_left : Option (Grid 12) := box11391_0_gram14_leftRows.map Grid.ofRows
private theorem box11391_0_gram14_left_eq : splitChild? row11391Orientation.signs box11391_0_gram13_left 0 0 5 10 (85065168438236) false = box11391_0_gram14_left := by decide +kernel

private def box11391_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram13_left 0 0 5 10 (85065168438236) true).map Grid.toRows)
private def box11391_0_gram14_right : Option (Grid 12) := box11391_0_gram14_rightRows.map Grid.ofRows
private theorem box11391_0_gram14_right_eq : splitChild? row11391Orientation.signs box11391_0_gram13_left 0 0 5 10 (85065168438236) true = box11391_0_gram14_right := by decide +kernel

private def box11391_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram14_left.bind (run row11391Orientation.signs 12 0xb896b8a5b8758792b8a998a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_0_gram15_run0 : Option (Grid 12) := box11391_0_gram15_run0Rows.map Grid.ofRows
private theorem box11391_0_gram15_run0_eq : (box11391_0_gram14_left.bind (run row11391Orientation.signs 12 0xb896b8a5b8758792b8a998a697b586a582a5a26595ba65ba)) = box11391_0_gram15_run0 := by decide +kernel

private theorem box11391_0_gram15_run : box11391_0_gram14_left.bind (run row11391Orientation.signs 12 0xb896b8a5b8758792b8a998a697b586a582a5a26595ba65ba) = box11391_0_gram15_run0 :=
  box11391_0_gram15_run0_eq

def box11391_0_gram15 : Tree 12 := .close 12 0xb896b8a5b8758792b8a998a697b586a582a5a26595ba65ba
private theorem box11391_0_gram15_checked : box11391_0_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram15_run (by decide +kernel)

private def box11391_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram14_right.bind (run row11391Orientation.signs 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_0_gram16_run0 : Option (Grid 12) := box11391_0_gram16_run0Rows.map Grid.ofRows
private theorem box11391_0_gram16_run0_eq : (box11391_0_gram14_right.bind (run row11391Orientation.signs 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba)) = box11391_0_gram16_run0 := by decide +kernel

private theorem box11391_0_gram16_run : box11391_0_gram14_right.bind (run row11391Orientation.signs 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba) = box11391_0_gram16_run0 :=
  box11391_0_gram16_run0_eq

def box11391_0_gram16 : Tree 12 := .close 13 0x98b6b896b8a5b8758792b8a698a697b586a582a5a26595ba65ba
private theorem box11391_0_gram16_checked : box11391_0_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram16_run (by decide +kernel)

def box11391_0_gram14 : Tree 12 := .split 0 0x0 5 10 (85065168438236) box11391_0_gram15 box11391_0_gram16
private theorem box11391_0_gram14_checked : box11391_0_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram14_run box11391_0_gram14_left_eq box11391_0_gram14_right_eq box11391_0_gram15_checked box11391_0_gram16_checked

private def box11391_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram13_right.bind (run row11391Orientation.signs 28 0xb5a8b8a7b5a787a5a785b875a7b287a2b5a2a79297b6a2b6b276a7b5b2a582a576b997b6a2b692b6b2a576b9a2b697b5b2a5a26595ba65ba))).map Grid.toRows)
private def box11391_0_gram17_run0 : Option (Grid 12) := box11391_0_gram17_run0Rows.map Grid.ofRows
private theorem box11391_0_gram17_run0_eq : (box11391_0_gram13_right.bind (run row11391Orientation.signs 28 0xb5a8b8a7b5a787a5a785b875a7b287a2b5a2a79297b6a2b6b276a7b5b2a582a576b997b6a2b692b6b2a576b9a2b697b5b2a5a26595ba65ba)) = box11391_0_gram17_run0 := by decide +kernel

private theorem box11391_0_gram17_run : box11391_0_gram13_right.bind (run row11391Orientation.signs 28 0xb5a8b8a7b5a787a5a785b875a7b287a2b5a2a79297b6a2b6b276a7b5b2a582a576b997b6a2b692b6b2a576b9a2b697b5b2a5a26595ba65ba) = box11391_0_gram17_run0 :=
  box11391_0_gram17_run0_eq

def box11391_0_gram17 : Tree 12 := .close 28 0xb5a8b8a7b5a787a5a785b875a7b287a2b5a2a79297b6a2b6b276a7b5b2a582a576b997b6a2b692b6b2a576b9a2b697b5b2a5a26595ba65ba
private theorem box11391_0_gram17_checked : box11391_0_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram17_run (by decide +kernel)

def box11391_0_gram13 : Tree 12 := .split 1 0xa785 5 11 (-61246738316794) box11391_0_gram14 box11391_0_gram17
private theorem box11391_0_gram13_checked : box11391_0_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram13_run box11391_0_gram13_left_eq box11391_0_gram13_right_eq box11391_0_gram14_checked box11391_0_gram17_checked

def box11391_0_gram9 : Tree 12 := .split 0 0x0 5 10 (61246738316794) box11391_0_gram10 box11391_0_gram13
private theorem box11391_0_gram9_checked : box11391_0_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram9_run box11391_0_gram9_left_eq box11391_0_gram9_right_eq box11391_0_gram10_checked box11391_0_gram13_checked

def box11391_0_gram1 : Tree 12 := .split 0 0x0 5 11 (-108883598559678) box11391_0_gram2 box11391_0_gram9
private theorem box11391_0_gram1_checked : box11391_0_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram1_run box11391_0_gram1_left_eq box11391_0_gram1_right_eq box11391_0_gram2_checked box11391_0_gram9_checked

private def box11391_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8))).map Grid.toRows)
private def box11391_0_gram18_run0 : Option (Grid 12) := box11391_0_gram18_run0Rows.map Grid.ofRows
private theorem box11391_0_gram18_run0_eq : (box11391_0_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8)) = box11391_0_gram18_run0 := by decide +kernel

private theorem box11391_0_gram18_run : box11391_0_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8) = box11391_0_gram18_run0 :=
  box11391_0_gram18_run0_eq

private def box11391_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram18_run0 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box11391_0_gram18_left : Option (Grid 12) := box11391_0_gram18_leftRows.map Grid.ofRows
private theorem box11391_0_gram18_left_eq : splitChild? row11391Orientation.signs box11391_0_gram18_run0 0 0 5 11 (-108883598559678) false = box11391_0_gram18_left := by decide +kernel

private def box11391_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram18_run0 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box11391_0_gram18_right : Option (Grid 12) := box11391_0_gram18_rightRows.map Grid.ofRows
private theorem box11391_0_gram18_right_eq : splitChild? row11391Orientation.signs box11391_0_gram18_run0 0 0 5 11 (-108883598559678) true = box11391_0_gram18_right := by decide +kernel

private theorem box11391_0_gram19_run : box11391_0_gram18_left.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram18_left :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram18_left

private def box11391_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram18_left 0 0 5 10 (156520458802562) false).map Grid.toRows)
private def box11391_0_gram19_left : Option (Grid 12) := box11391_0_gram19_leftRows.map Grid.ofRows
private theorem box11391_0_gram19_left_eq : splitChild? row11391Orientation.signs box11391_0_gram18_left 0 0 5 10 (156520458802562) false = box11391_0_gram19_left := by decide +kernel

private def box11391_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram18_left 0 0 5 10 (156520458802562) true).map Grid.toRows)
private def box11391_0_gram19_right : Option (Grid 12) := box11391_0_gram19_rightRows.map Grid.ofRows
private theorem box11391_0_gram19_right_eq : splitChild? row11391Orientation.signs box11391_0_gram18_left 0 0 5 10 (156520458802562) true = box11391_0_gram19_right := by decide +kernel

private theorem box11391_0_gram20_run : box11391_0_gram19_left.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram19_left :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram19_left

private def box11391_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram19_left 0 0 5 11 (-156520458802562) false).map Grid.toRows)
private def box11391_0_gram20_left : Option (Grid 12) := box11391_0_gram20_leftRows.map Grid.ofRows
private theorem box11391_0_gram20_left_eq : splitChild? row11391Orientation.signs box11391_0_gram19_left 0 0 5 11 (-156520458802562) false = box11391_0_gram20_left := by decide +kernel

private def box11391_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram19_left 0 0 5 11 (-156520458802562) true).map Grid.toRows)
private def box11391_0_gram20_right : Option (Grid 12) := box11391_0_gram20_rightRows.map Grid.ofRows
private theorem box11391_0_gram20_right_eq : splitChild? row11391Orientation.signs box11391_0_gram19_left 0 0 5 11 (-156520458802562) true = box11391_0_gram20_right := by decide +kernel

private def box11391_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram20_left.bind (run row11391Orientation.signs 16 0x97b697a6a796a785876476b976a974b586a5a785875397b265ba53b7b475b275))).map Grid.toRows)
private def box11391_0_gram21_run0 : Option (Grid 12) := box11391_0_gram21_run0Rows.map Grid.ofRows
private theorem box11391_0_gram21_run0_eq : (box11391_0_gram20_left.bind (run row11391Orientation.signs 16 0x97b697a6a796a785876476b976a974b586a5a785875397b265ba53b7b475b275)) = box11391_0_gram21_run0 := by decide +kernel

private theorem box11391_0_gram21_run : box11391_0_gram20_left.bind (run row11391Orientation.signs 16 0x97b697a6a796a785876476b976a974b586a5a785875397b265ba53b7b475b275) = box11391_0_gram21_run0 :=
  box11391_0_gram21_run0_eq

def box11391_0_gram21 : Tree 12 := .close 16 0x97b697a6a796a785876476b976a974b586a5a785875397b265ba53b7b475b275
private theorem box11391_0_gram21_checked : box11391_0_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram21_run (by decide +kernel)

private def box11391_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram20_right.bind (run row11391Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11391_0_gram22_run0 : Option (Grid 12) := box11391_0_gram22_run0Rows.map Grid.ofRows
private theorem box11391_0_gram22_run0_eq : (box11391_0_gram20_right.bind (run row11391Orientation.signs 1 0x74b5)) = box11391_0_gram22_run0 := by decide +kernel

private theorem box11391_0_gram22_run : box11391_0_gram20_right.bind (run row11391Orientation.signs 1 0x74b5) = box11391_0_gram22_run0 :=
  box11391_0_gram22_run0_eq

private def box11391_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram22_run0 0 0 5 10 (132702028681120) false).map Grid.toRows)
private def box11391_0_gram22_left : Option (Grid 12) := box11391_0_gram22_leftRows.map Grid.ofRows
private theorem box11391_0_gram22_left_eq : splitChild? row11391Orientation.signs box11391_0_gram22_run0 0 0 5 10 (132702028681120) false = box11391_0_gram22_left := by decide +kernel

private def box11391_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram22_run0 0 0 5 10 (132702028681120) true).map Grid.toRows)
private def box11391_0_gram22_right : Option (Grid 12) := box11391_0_gram22_rightRows.map Grid.ofRows
private theorem box11391_0_gram22_right_eq : splitChild? row11391Orientation.signs box11391_0_gram22_run0 0 0 5 10 (132702028681120) true = box11391_0_gram22_right := by decide +kernel

private def box11391_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram22_left.bind (run row11391Orientation.signs 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5))).map Grid.toRows)
private def box11391_0_gram23_run0 : Option (Grid 12) := box11391_0_gram23_run0Rows.map Grid.ofRows
private theorem box11391_0_gram23_run0_eq : (box11391_0_gram22_left.bind (run row11391Orientation.signs 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5)) = box11391_0_gram23_run0 := by decide +kernel

private theorem box11391_0_gram23_run : box11391_0_gram22_left.bind (run row11391Orientation.signs 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5) = box11391_0_gram23_run0 :=
  box11391_0_gram23_run0_eq

def box11391_0_gram23 : Tree 12 := .close 13 0xba9898b6b896b8a5b8758792b8a698a697b586a595ba65ba82a5
private theorem box11391_0_gram23_checked : box11391_0_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram23_run (by decide +kernel)

private def box11391_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram22_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485))).map Grid.toRows)
private def box11391_0_gram24_run0 : Option (Grid 12) := box11391_0_gram24_run0Rows.map Grid.ofRows
private theorem box11391_0_gram24_run0_eq : (box11391_0_gram22_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485)) = box11391_0_gram24_run0 := by decide +kernel

private theorem box11391_0_gram24_run : box11391_0_gram22_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485) = box11391_0_gram24_run0 :=
  box11391_0_gram24_run0_eq

def box11391_0_gram24 : Tree 12 := .close 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485
private theorem box11391_0_gram24_checked : box11391_0_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram24_run (by decide +kernel)

def box11391_0_gram22 : Tree 12 := .split 1 0x74b5 5 10 (132702028681120) box11391_0_gram23 box11391_0_gram24
private theorem box11391_0_gram22_checked : box11391_0_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram22_run box11391_0_gram22_left_eq box11391_0_gram22_right_eq box11391_0_gram23_checked box11391_0_gram24_checked

def box11391_0_gram20 : Tree 12 := .split 0 0x0 5 11 (-156520458802562) box11391_0_gram21 box11391_0_gram22
private theorem box11391_0_gram20_checked : box11391_0_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram20_run box11391_0_gram20_left_eq box11391_0_gram20_right_eq box11391_0_gram21_checked box11391_0_gram22_checked

private def box11391_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram19_right.bind (run row11391Orientation.signs 20 0xa85484baa4b9b4a8b875b8a48753b89253a8b8a698a686a4a3844320b4a9b2a642a682a5a485a285))).map Grid.toRows)
private def box11391_0_gram25_run0 : Option (Grid 12) := box11391_0_gram25_run0Rows.map Grid.ofRows
private theorem box11391_0_gram25_run0_eq : (box11391_0_gram19_right.bind (run row11391Orientation.signs 20 0xa85484baa4b9b4a8b875b8a48753b89253a8b8a698a686a4a3844320b4a9b2a642a682a5a485a285)) = box11391_0_gram25_run0 := by decide +kernel

private theorem box11391_0_gram25_run : box11391_0_gram19_right.bind (run row11391Orientation.signs 20 0xa85484baa4b9b4a8b875b8a48753b89253a8b8a698a686a4a3844320b4a9b2a642a682a5a485a285) = box11391_0_gram25_run0 :=
  box11391_0_gram25_run0_eq

def box11391_0_gram25 : Tree 12 := .close 20 0xa85484baa4b9b4a8b875b8a48753b89253a8b8a698a686a4a3844320b4a9b2a642a682a5a485a285
private theorem box11391_0_gram25_checked : box11391_0_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram25_run (by decide +kernel)

def box11391_0_gram19 : Tree 12 := .split 0 0x0 5 10 (156520458802562) box11391_0_gram20 box11391_0_gram25
private theorem box11391_0_gram19_checked : box11391_0_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram19_run box11391_0_gram19_left_eq box11391_0_gram19_right_eq box11391_0_gram20_checked box11391_0_gram25_checked

private theorem box11391_0_gram26_run : box11391_0_gram18_right.bind (run row11391Orientation.signs 0 0x0) = box11391_0_gram18_right :=
  run_from_zero row11391Orientation.signs 0 box11391_0_gram18_right

private def box11391_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram18_right 0 0 5 10 (156520458802562) false).map Grid.toRows)
private def box11391_0_gram26_left : Option (Grid 12) := box11391_0_gram26_leftRows.map Grid.ofRows
private theorem box11391_0_gram26_left_eq : splitChild? row11391Orientation.signs box11391_0_gram18_right 0 0 5 10 (156520458802562) false = box11391_0_gram26_left := by decide +kernel

private def box11391_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram18_right 0 0 5 10 (156520458802562) true).map Grid.toRows)
private def box11391_0_gram26_right : Option (Grid 12) := box11391_0_gram26_rightRows.map Grid.ofRows
private theorem box11391_0_gram26_right_eq : splitChild? row11391Orientation.signs box11391_0_gram18_right 0 0 5 10 (156520458802562) true = box11391_0_gram26_right := by decide +kernel

private def box11391_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram26_left.bind (run row11391Orientation.signs 3 0x875395ba53a8))).map Grid.toRows)
private def box11391_0_gram27_run0 : Option (Grid 12) := box11391_0_gram27_run0Rows.map Grid.ofRows
private theorem box11391_0_gram27_run0_eq : (box11391_0_gram26_left.bind (run row11391Orientation.signs 3 0x875395ba53a8)) = box11391_0_gram27_run0 := by decide +kernel

private theorem box11391_0_gram27_run : box11391_0_gram26_left.bind (run row11391Orientation.signs 3 0x875395ba53a8) = box11391_0_gram27_run0 :=
  box11391_0_gram27_run0_eq

private def box11391_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram27_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box11391_0_gram27_left : Option (Grid 12) := box11391_0_gram27_leftRows.map Grid.ofRows
private theorem box11391_0_gram27_left_eq : splitChild? row11391Orientation.signs box11391_0_gram27_run0 0 0 5 11 (-61246738316794) false = box11391_0_gram27_left := by decide +kernel

private def box11391_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram27_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box11391_0_gram27_right : Option (Grid 12) := box11391_0_gram27_rightRows.map Grid.ofRows
private theorem box11391_0_gram27_right_eq : splitChild? row11391Orientation.signs box11391_0_gram27_run0 0 0 5 11 (-61246738316794) true = box11391_0_gram27_right := by decide +kernel

private def box11391_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram27_left.bind (run row11391Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11391_0_gram28_run0 : Option (Grid 12) := box11391_0_gram28_run0Rows.map Grid.ofRows
private theorem box11391_0_gram28_run0_eq : (box11391_0_gram27_left.bind (run row11391Orientation.signs 1 0x65ba)) = box11391_0_gram28_run0 := by decide +kernel

private theorem box11391_0_gram28_run : box11391_0_gram27_left.bind (run row11391Orientation.signs 1 0x65ba) = box11391_0_gram28_run0 :=
  box11391_0_gram28_run0_eq

private def box11391_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram28_run0 0 0 5 10 (132702028681120) false).map Grid.toRows)
private def box11391_0_gram28_left : Option (Grid 12) := box11391_0_gram28_leftRows.map Grid.ofRows
private theorem box11391_0_gram28_left_eq : splitChild? row11391Orientation.signs box11391_0_gram28_run0 0 0 5 10 (132702028681120) false = box11391_0_gram28_left := by decide +kernel

private def box11391_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_0_gram28_run0 0 0 5 10 (132702028681120) true).map Grid.toRows)
private def box11391_0_gram28_right : Option (Grid 12) := box11391_0_gram28_rightRows.map Grid.ofRows
private theorem box11391_0_gram28_right_eq : splitChild? row11391Orientation.signs box11391_0_gram28_run0 0 0 5 10 (132702028681120) true = box11391_0_gram28_right := by decide +kernel

private def box11391_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram28_left.bind (run row11391Orientation.signs 14 0x98b698a686b5b8a5b8758792b8a698a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_0_gram29_run0 : Option (Grid 12) := box11391_0_gram29_run0Rows.map Grid.ofRows
private theorem box11391_0_gram29_run0_eq : (box11391_0_gram28_left.bind (run row11391Orientation.signs 14 0x98b698a686b5b8a5b8758792b8a698a697b586a582a5a26595ba65ba)) = box11391_0_gram29_run0 := by decide +kernel

private theorem box11391_0_gram29_run : box11391_0_gram28_left.bind (run row11391Orientation.signs 14 0x98b698a686b5b8a5b8758792b8a698a697b586a582a5a26595ba65ba) = box11391_0_gram29_run0 :=
  box11391_0_gram29_run0_eq

def box11391_0_gram29 : Tree 12 := .close 14 0x98b698a686b5b8a5b8758792b8a698a697b586a582a5a26595ba65ba
private theorem box11391_0_gram29_checked : box11391_0_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box11391_0_gram29_run (by decide +kernel)

private def box11391_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram28_right.bind (run row11391Orientation.signs 11 0xb89686b5b8a586a5b875875365ba53a8b8a698a686a5))).map Grid.toRows)
private def box11391_0_gram30_run0 : Option (Grid 12) := box11391_0_gram30_run0Rows.map Grid.ofRows
private theorem box11391_0_gram30_run0_eq : (box11391_0_gram28_right.bind (run row11391Orientation.signs 11 0xb89686b5b8a586a5b875875365ba53a8b8a698a686a5)) = box11391_0_gram30_run0 := by decide +kernel

private theorem box11391_0_gram30_run : box11391_0_gram28_right.bind (run row11391Orientation.signs 11 0xb89686b5b8a586a5b875875365ba53a8b8a698a686a5) = box11391_0_gram30_run0 :=
  box11391_0_gram30_run0_eq

def box11391_0_gram30 : Tree 12 := .close 11 0xb89686b5b8a586a5b875875365ba53a8b8a698a686a5
private theorem box11391_0_gram30_checked : box11391_0_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram30_run (by decide +kernel)

def box11391_0_gram28 : Tree 12 := .split 1 0x65ba 5 10 (132702028681120) box11391_0_gram29 box11391_0_gram30
private theorem box11391_0_gram28_checked : box11391_0_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram28_run box11391_0_gram28_left_eq box11391_0_gram28_right_eq box11391_0_gram29_checked box11391_0_gram30_checked

private def box11391_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram27_right.bind (run row11391Orientation.signs 32 0x728121802130321072bab2a7a2b6b2a682a5b295a785a285a79281728271872121303210218797b6a2b692b682a5b29576b997b6a2b692b6b27697b5b29595ba76b9a7b597b5))).map Grid.toRows)
private def box11391_0_gram31_run0 : Option (Grid 12) := box11391_0_gram31_run0Rows.map Grid.ofRows
private theorem box11391_0_gram31_run0_eq : (box11391_0_gram27_right.bind (run row11391Orientation.signs 32 0x728121802130321072bab2a7a2b6b2a682a5b295a785a285a79281728271872121303210218797b6a2b692b682a5b29576b997b6a2b692b6b27697b5b29595ba76b9a7b597b5)) = box11391_0_gram31_run0 := by decide +kernel

private def box11391_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram31_run0.bind (run row11391Orientation.signs 3 0x728121802130))).map Grid.toRows)
private def box11391_0_gram31_run32 : Option (Grid 12) := box11391_0_gram31_run32Rows.map Grid.ofRows
private theorem box11391_0_gram31_run32_eq : (box11391_0_gram31_run0.bind (run row11391Orientation.signs 3 0x728121802130)) = box11391_0_gram31_run32 := by decide +kernel

private theorem box11391_0_gram31_run : box11391_0_gram27_right.bind (run row11391Orientation.signs 35 0x728121802130321072bab2a7a2b6b2a682a5b295a785a285a79281728271872121303210218797b6a2b692b682a5b29576b997b6a2b692b6b27697b5b29595ba76b9a7b597b5) = box11391_0_gram31_run32 :=
  run_from_eq row11391Orientation.signs 32 3 0x728121802130321072bab2a7a2b6b2a682a5b295a785a285a79281728271872121303210218797b6a2b692b682a5b29576b997b6a2b692b6b27697b5b29595ba76b9a7b597b5 box11391_0_gram31_run0_eq (box11391_0_gram31_run32_eq)

def box11391_0_gram31 : Tree 12 := .close 35 0x728121802130321072bab2a7a2b6b2a682a5b295a785a285a79281728271872121303210218797b6a2b692b682a5b29576b997b6a2b692b6b27697b5b29595ba76b9a7b597b5
private theorem box11391_0_gram31_checked : box11391_0_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram31_run (by decide +kernel)

def box11391_0_gram27 : Tree 12 := .split 3 0x875395ba53a8 5 11 (-61246738316794) box11391_0_gram28 box11391_0_gram31
private theorem box11391_0_gram27_checked : box11391_0_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box11391_0_gram27_run box11391_0_gram27_left_eq box11391_0_gram27_right_eq box11391_0_gram28_checked box11391_0_gram31_checked

private def box11391_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_0_gram26_right.bind (run row11391Orientation.signs 25 0xb2a8a2b782b7a2b6b28682a5a785b87587b4b8a486a484baa4b9b4a8b8a67495b295a285b87586a4875395bab5a953a8a485))).map Grid.toRows)
private def box11391_0_gram32_run0 : Option (Grid 12) := box11391_0_gram32_run0Rows.map Grid.ofRows
private theorem box11391_0_gram32_run0_eq : (box11391_0_gram26_right.bind (run row11391Orientation.signs 25 0xb2a8a2b782b7a2b6b28682a5a785b87587b4b8a486a484baa4b9b4a8b8a67495b295a285b87586a4875395bab5a953a8a485)) = box11391_0_gram32_run0 := by decide +kernel

private theorem box11391_0_gram32_run : box11391_0_gram26_right.bind (run row11391Orientation.signs 25 0xb2a8a2b782b7a2b6b28682a5a785b87587b4b8a486a484baa4b9b4a8b8a67495b295a285b87586a4875395bab5a953a8a485) = box11391_0_gram32_run0 :=
  box11391_0_gram32_run0_eq

def box11391_0_gram32 : Tree 12 := .close 25 0xb2a8a2b782b7a2b6b28682a5a785b87587b4b8a486a484baa4b9b4a8b8a67495b295a285b87586a4875395bab5a953a8a485
private theorem box11391_0_gram32_checked : box11391_0_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box11391_0_gram32_run (by decide +kernel)

def box11391_0_gram26 : Tree 12 := .split 0 0x0 5 10 (156520458802562) box11391_0_gram27 box11391_0_gram32
private theorem box11391_0_gram26_checked : box11391_0_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram26_run box11391_0_gram26_left_eq box11391_0_gram26_right_eq box11391_0_gram27_checked box11391_0_gram32_checked

def box11391_0_gram18 : Tree 12 := .split 3 0x8271875353a8 5 11 (-108883598559678) box11391_0_gram19 box11391_0_gram26
private theorem box11391_0_gram18_checked : box11391_0_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_0_gram18_run box11391_0_gram18_left_eq box11391_0_gram18_right_eq box11391_0_gram19_checked box11391_0_gram26_checked

def box11391_0_gram0 : Tree 12 := .split 9 0x40312130a2b6b276a3848143b37243813270 5 10 (108883598559678) box11391_0_gram1 box11391_0_gram18
private theorem box11391_0_gram0_checked : box11391_0_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_0_start = true :=
  Tree.checkToFrom_split_eq box11391_0_gram0_run box11391_0_gram0_left_eq box11391_0_gram0_right_eq box11391_0_gram1_checked box11391_0_gram18_checked

def box11391_0 : CoherenceTree 12 := .box box11391_0_gram0

theorem box11391_0_checked : box11391_0.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11391_0_gram0)
    box11391_0_start_eq box11391_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
