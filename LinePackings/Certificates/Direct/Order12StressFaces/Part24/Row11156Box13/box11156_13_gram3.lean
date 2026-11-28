module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13.Bounds

/-! # Gram checks for row 11156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_13_gram3_run : box11156_13_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram2_left

private def box11156_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram2_left 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11156_13_gram3_left : Option (Grid 12) := box11156_13_gram3_leftRows.map Grid.ofRows
private theorem box11156_13_gram3_left_eq : splitChild? row11156Orientation.signs box11156_13_gram2_left 0 0 3 4 (66389853808917) false = box11156_13_gram3_left := by decide +kernel

private def box11156_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram2_left 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11156_13_gram3_right : Option (Grid 12) := box11156_13_gram3_rightRows.map Grid.ofRows
private theorem box11156_13_gram3_right_eq : splitChild? row11156Orientation.signs box11156_13_gram2_left 0 0 3 4 (66389853808917) true = box11156_13_gram3_right := by decide +kernel

private theorem box11156_13_gram4_run : box11156_13_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram3_left

private def box11156_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram3_left 0 0 3 6 (48871594131190) false).map Grid.toRows)
private def box11156_13_gram4_left : Option (Grid 12) := box11156_13_gram4_leftRows.map Grid.ofRows
private theorem box11156_13_gram4_left_eq : splitChild? row11156Orientation.signs box11156_13_gram3_left 0 0 3 6 (48871594131190) false = box11156_13_gram4_left := by decide +kernel

private def box11156_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram3_left 0 0 3 6 (48871594131190) true).map Grid.toRows)
private def box11156_13_gram4_right : Option (Grid 12) := box11156_13_gram4_rightRows.map Grid.ofRows
private theorem box11156_13_gram4_right_eq : splitChild? row11156Orientation.signs box11156_13_gram3_left 0 0 3 6 (48871594131190) true = box11156_13_gram4_right := by decide +kernel

private def box11156_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram4_left.bind (run row11156Orientation.signs 3 0xb4a593645463))).map Grid.toRows)
private def box11156_13_gram5_run0 : Option (Grid 12) := box11156_13_gram5_run0Rows.map Grid.ofRows
private theorem box11156_13_gram5_run0_eq : (box11156_13_gram4_left.bind (run row11156Orientation.signs 3 0xb4a593645463)) = box11156_13_gram5_run0 := by decide +kernel

private theorem box11156_13_gram5_run : box11156_13_gram4_left.bind (run row11156Orientation.signs 3 0xb4a593645463) = box11156_13_gram5_run0 :=
  box11156_13_gram5_run0_eq

private def box11156_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram5_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11156_13_gram5_left : Option (Grid 12) := box11156_13_gram5_leftRows.map Grid.ofRows
private theorem box11156_13_gram5_left_eq : splitChild? row11156Orientation.signs box11156_13_gram5_run0 0 0 3 4 (47036072955622) false = box11156_13_gram5_left := by decide +kernel

private def box11156_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram5_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11156_13_gram5_right : Option (Grid 12) := box11156_13_gram5_rightRows.map Grid.ofRows
private theorem box11156_13_gram5_right_eq : splitChild? row11156Orientation.signs box11156_13_gram5_run0 0 0 3 4 (47036072955622) true = box11156_13_gram5_right := by decide +kernel

private def box11156_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram5_left.bind (run row11156Orientation.signs 32 0x42b8b8a5b4a5b2a582a542a5b8a4a254a8638463a263a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a098849340639043934190316031a39493649143614360434031))).map Grid.toRows)
private def box11156_13_gram6_run0 : Option (Grid 12) := box11156_13_gram6_run0Rows.map Grid.ofRows
private theorem box11156_13_gram6_run0_eq : (box11156_13_gram5_left.bind (run row11156Orientation.signs 32 0x42b8b8a5b4a5b2a582a542a5b8a4a254a8638463a263a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a098849340639043934190316031a39493649143614360434031)) = box11156_13_gram6_run0 := by decide +kernel

private def box11156_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram6_run0.bind (run row11156Orientation.signs 4 0x42b8b8a5b4a5b2a5))).map Grid.toRows)
private def box11156_13_gram6_run32 : Option (Grid 12) := box11156_13_gram6_run32Rows.map Grid.ofRows
private theorem box11156_13_gram6_run32_eq : (box11156_13_gram6_run0.bind (run row11156Orientation.signs 4 0x42b8b8a5b4a5b2a5)) = box11156_13_gram6_run32 := by decide +kernel

private theorem box11156_13_gram6_run : box11156_13_gram5_left.bind (run row11156Orientation.signs 36 0x42b8b8a5b4a5b2a582a542a5b8a4a254a8638463a263a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a098849340639043934190316031a39493649143614360434031) = box11156_13_gram6_run32 :=
  run_from_eq row11156Orientation.signs 32 4 0x42b8b8a5b4a5b2a582a542a5b8a4a254a8638463a263a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a098849340639043934190316031a39493649143614360434031 box11156_13_gram6_run0_eq (box11156_13_gram6_run32_eq)

def box11156_13_gram6 : Tree 12 := .close 36 0x42b8b8a5b4a5b2a582a542a5b8a4a254a8638463a263a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a098849340639043934190316031a39493649143614360434031
private theorem box11156_13_gram6_checked : box11156_13_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram6_run (by decide +kernel)

private def box11156_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram5_right.bind (run row11156Orientation.signs 18 0x42a5a263a643a3413240a140a398a098904380438490a340a09893648493904390414031))).map Grid.toRows)
private def box11156_13_gram7_run0 : Option (Grid 12) := box11156_13_gram7_run0Rows.map Grid.ofRows
private theorem box11156_13_gram7_run0_eq : (box11156_13_gram5_right.bind (run row11156Orientation.signs 18 0x42a5a263a643a3413240a140a398a098904380438490a340a09893648493904390414031)) = box11156_13_gram7_run0 := by decide +kernel

private theorem box11156_13_gram7_run : box11156_13_gram5_right.bind (run row11156Orientation.signs 18 0x42a5a263a643a3413240a140a398a098904380438490a340a09893648493904390414031) = box11156_13_gram7_run0 :=
  box11156_13_gram7_run0_eq

def box11156_13_gram7 : Tree 12 := .close 18 0x42a5a263a643a3413240a140a398a098904380438490a340a09893648493904390414031
private theorem box11156_13_gram7_checked : box11156_13_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram7_run (by decide +kernel)

def box11156_13_gram5 : Tree 12 := .split 3 0xb4a593645463 3 4 (47036072955622) box11156_13_gram6 box11156_13_gram7
private theorem box11156_13_gram5_checked : box11156_13_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram5_run box11156_13_gram5_left_eq box11156_13_gram5_right_eq box11156_13_gram6_checked box11156_13_gram7_checked

private theorem box11156_13_gram8_run : box11156_13_gram4_right.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram4_right :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram4_right

private def box11156_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram4_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11156_13_gram8_left : Option (Grid 12) := box11156_13_gram8_leftRows.map Grid.ofRows
private theorem box11156_13_gram8_left_eq : splitChild? row11156Orientation.signs box11156_13_gram4_right 0 0 3 4 (47036072955622) false = box11156_13_gram8_left := by decide +kernel

private def box11156_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram4_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11156_13_gram8_right : Option (Grid 12) := box11156_13_gram8_rightRows.map Grid.ofRows
private theorem box11156_13_gram8_right_eq : splitChild? row11156Orientation.signs box11156_13_gram4_right 0 0 3 4 (47036072955622) true = box11156_13_gram8_right := by decide +kernel

private def box11156_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram8_left.bind (run row11156Orientation.signs 6 0xa09890439364a04290414031))).map Grid.toRows)
private def box11156_13_gram9_run0 : Option (Grid 12) := box11156_13_gram9_run0Rows.map Grid.ofRows
private theorem box11156_13_gram9_run0_eq : (box11156_13_gram8_left.bind (run row11156Orientation.signs 6 0xa09890439364a04290414031)) = box11156_13_gram9_run0 := by decide +kernel

private theorem box11156_13_gram9_run : box11156_13_gram8_left.bind (run row11156Orientation.signs 6 0xa09890439364a04290414031) = box11156_13_gram9_run0 :=
  box11156_13_gram9_run0_eq

private def box11156_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram9_run0 0 0 3 6 (59466245145621) false).map Grid.toRows)
private def box11156_13_gram9_left : Option (Grid 12) := box11156_13_gram9_leftRows.map Grid.ofRows
private theorem box11156_13_gram9_left_eq : splitChild? row11156Orientation.signs box11156_13_gram9_run0 0 0 3 6 (59466245145621) false = box11156_13_gram9_left := by decide +kernel

private def box11156_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram9_run0 0 0 3 6 (59466245145621) true).map Grid.toRows)
private def box11156_13_gram9_right : Option (Grid 12) := box11156_13_gram9_rightRows.map Grid.ofRows
private theorem box11156_13_gram9_right_eq : splitChild? row11156Orientation.signs box11156_13_gram9_run0 0 0 3 6 (59466245145621) true = box11156_13_gram9_right := by decide +kernel

private def box11156_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram9_left.bind (run row11156Orientation.signs 25 0x32a4a254324054bab4a6b4a542a5a263a643a36154bab4a6a643a143a3983260a340a084849340636031a394936461436043))).map Grid.toRows)
private def box11156_13_gram10_run0 : Option (Grid 12) := box11156_13_gram10_run0Rows.map Grid.ofRows
private theorem box11156_13_gram10_run0_eq : (box11156_13_gram9_left.bind (run row11156Orientation.signs 25 0x32a4a254324054bab4a6b4a542a5a263a643a36154bab4a6a643a143a3983260a340a084849340636031a394936461436043)) = box11156_13_gram10_run0 := by decide +kernel

private theorem box11156_13_gram10_run : box11156_13_gram9_left.bind (run row11156Orientation.signs 25 0x32a4a254324054bab4a6b4a542a5a263a643a36154bab4a6a643a143a3983260a340a084849340636031a394936461436043) = box11156_13_gram10_run0 :=
  box11156_13_gram10_run0_eq

def box11156_13_gram10 : Tree 12 := .close 25 0x32a4a254324054bab4a6b4a542a5a263a643a36154bab4a6a643a143a3983260a340a084849340636031a394936461436043
private theorem box11156_13_gram10_checked : box11156_13_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram10_run (by decide +kernel)

private def box11156_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram9_right.bind (run row11156Orientation.signs 9 0xa340a08484933260b4a59364546360436031))).map Grid.toRows)
private def box11156_13_gram11_run0 : Option (Grid 12) := box11156_13_gram11_run0Rows.map Grid.ofRows
private theorem box11156_13_gram11_run0_eq : (box11156_13_gram9_right.bind (run row11156Orientation.signs 9 0xa340a08484933260b4a59364546360436031)) = box11156_13_gram11_run0 := by decide +kernel

private theorem box11156_13_gram11_run : box11156_13_gram9_right.bind (run row11156Orientation.signs 9 0xa340a08484933260b4a59364546360436031) = box11156_13_gram11_run0 :=
  box11156_13_gram11_run0_eq

private def box11156_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram11_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11156_13_gram11_left : Option (Grid 12) := box11156_13_gram11_leftRows.map Grid.ofRows
private theorem box11156_13_gram11_left_eq : splitChild? row11156Orientation.signs box11156_13_gram11_run0 0 0 3 4 (37359182528975) false = box11156_13_gram11_left := by decide +kernel

private def box11156_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram11_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11156_13_gram11_right : Option (Grid 12) := box11156_13_gram11_rightRows.map Grid.ofRows
private theorem box11156_13_gram11_right_eq : splitChild? row11156Orientation.signs box11156_13_gram11_run0 0 0 3 4 (37359182528975) true = box11156_13_gram11_right := by decide +kernel

private def box11156_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram11_left.bind (run row11156Orientation.signs 32 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a542a5b3a451a4a254a263a163a943a6438243b4328761a361326054ba86a9b4a6b6a4b3a4849381934263a1634063a6436031a398a39493648143614360434031))).map Grid.toRows)
private def box11156_13_gram12_run0 : Option (Grid 12) := box11156_13_gram12_run0Rows.map Grid.ofRows
private theorem box11156_13_gram12_run0_eq : (box11156_13_gram11_left.bind (run row11156Orientation.signs 32 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a542a5b3a451a4a254a263a163a943a6438243b4328761a361326054ba86a9b4a6b6a4b3a4849381934263a1634063a6436031a398a39493648143614360434031)) = box11156_13_gram12_run0 := by decide +kernel

private def box11156_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram12_run0.bind (run row11156Orientation.signs 13 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a5))).map Grid.toRows)
private def box11156_13_gram12_run32 : Option (Grid 12) := box11156_13_gram12_run32Rows.map Grid.ofRows
private theorem box11156_13_gram12_run32_eq : (box11156_13_gram12_run0.bind (run row11156Orientation.signs 13 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a5)) = box11156_13_gram12_run32 := by decide +kernel

private theorem box11156_13_gram12_run : box11156_13_gram11_left.bind (run row11156Orientation.signs 45 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a542a5b3a451a4a254a263a163a943a6438243b4328761a361326054ba86a9b4a6b6a4b3a4849381934263a1634063a6436031a398a39493648143614360434031) = box11156_13_gram12_run32 :=
  run_from_eq row11156Orientation.signs 32 13 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a542a5b3a451a4a254a263a163a943a6438243b4328761a361326054ba86a9b4a6b6a4b3a4849381934263a1634063a6436031a398a39493648143614360434031 box11156_13_gram12_run0_eq (box11156_13_gram12_run32_eq)

def box11156_13_gram12 : Tree 12 := .close 45 0xb8738763b85386438452b34253425341324054ba86a9b4a5b2a542a5b3a451a4a254a263a163a943a6438243b4328761a361326054ba86a9b4a6b6a4b3a4849381934263a1634063a6436031a398a39493648143614360434031
private theorem box11156_13_gram12_checked : box11156_13_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram12_run (by decide +kernel)

private def box11156_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram11_right.bind (run row11156Orientation.signs 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031))).map Grid.toRows)
private def box11156_13_gram13_run0 : Option (Grid 12) := box11156_13_gram13_run0Rows.map Grid.ofRows
private theorem box11156_13_gram13_run0_eq : (box11156_13_gram11_right.bind (run row11156Orientation.signs 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031)) = box11156_13_gram13_run0 := by decide +kernel

private theorem box11156_13_gram13_run : box11156_13_gram11_right.bind (run row11156Orientation.signs 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031) = box11156_13_gram13_run0 :=
  box11156_13_gram13_run0_eq

def box11156_13_gram13 : Tree 12 := .close 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031
private theorem box11156_13_gram13_checked : box11156_13_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram13_run (by decide +kernel)

def box11156_13_gram11 : Tree 12 := .split 9 0xa340a08484933260b4a59364546360436031 3 4 (37359182528975) box11156_13_gram12 box11156_13_gram13
private theorem box11156_13_gram11_checked : box11156_13_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram11_run box11156_13_gram11_left_eq box11156_13_gram11_right_eq box11156_13_gram12_checked box11156_13_gram13_checked

def box11156_13_gram9 : Tree 12 := .split 6 0xa09890439364a04290414031 3 6 (59466245145621) box11156_13_gram10 box11156_13_gram11
private theorem box11156_13_gram9_checked : box11156_13_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram9_run box11156_13_gram9_left_eq box11156_13_gram9_right_eq box11156_13_gram10_checked box11156_13_gram11_checked

private def box11156_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram8_right.bind (run row11156Orientation.signs 20 0x42a5a243324042a5a24342a5a243a3413240a140a398a08480438490a340a0989043936490414031))).map Grid.toRows)
private def box11156_13_gram14_run0 : Option (Grid 12) := box11156_13_gram14_run0Rows.map Grid.ofRows
private theorem box11156_13_gram14_run0_eq : (box11156_13_gram8_right.bind (run row11156Orientation.signs 20 0x42a5a243324042a5a24342a5a243a3413240a140a398a08480438490a340a0989043936490414031)) = box11156_13_gram14_run0 := by decide +kernel

private theorem box11156_13_gram14_run : box11156_13_gram8_right.bind (run row11156Orientation.signs 20 0x42a5a243324042a5a24342a5a243a3413240a140a398a08480438490a340a0989043936490414031) = box11156_13_gram14_run0 :=
  box11156_13_gram14_run0_eq

def box11156_13_gram14 : Tree 12 := .close 20 0x42a5a243324042a5a24342a5a243a3413240a140a398a08480438490a340a0989043936490414031
private theorem box11156_13_gram14_checked : box11156_13_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram14_run (by decide +kernel)

def box11156_13_gram8 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11156_13_gram9 box11156_13_gram14
private theorem box11156_13_gram8_checked : box11156_13_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram8_run box11156_13_gram8_left_eq box11156_13_gram8_right_eq box11156_13_gram9_checked box11156_13_gram14_checked

def box11156_13_gram4 : Tree 12 := .split 0 0x0 3 6 (48871594131190) box11156_13_gram5 box11156_13_gram8
private theorem box11156_13_gram4_checked : box11156_13_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram4_run box11156_13_gram4_left_eq box11156_13_gram4_right_eq box11156_13_gram5_checked box11156_13_gram8_checked

private def box11156_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram3_right.bind (run row11156Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11156_13_gram15_run0 : Option (Grid 12) := box11156_13_gram15_run0Rows.map Grid.ofRows
private theorem box11156_13_gram15_run0_eq : (box11156_13_gram3_right.bind (run row11156Orientation.signs 1 0x4031)) = box11156_13_gram15_run0 := by decide +kernel

private theorem box11156_13_gram15_run : box11156_13_gram3_right.bind (run row11156Orientation.signs 1 0x4031) = box11156_13_gram15_run0 :=
  box11156_13_gram15_run0_eq

private def box11156_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram15_run0 0 0 3 6 (48871594131190) false).map Grid.toRows)
private def box11156_13_gram15_left : Option (Grid 12) := box11156_13_gram15_leftRows.map Grid.ofRows
private theorem box11156_13_gram15_left_eq : splitChild? row11156Orientation.signs box11156_13_gram15_run0 0 0 3 6 (48871594131190) false = box11156_13_gram15_left := by decide +kernel

private def box11156_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram15_run0 0 0 3 6 (48871594131190) true).map Grid.toRows)
private def box11156_13_gram15_right : Option (Grid 12) := box11156_13_gram15_rightRows.map Grid.ofRows
private theorem box11156_13_gram15_right_eq : splitChild? row11156Orientation.signs box11156_13_gram15_run0 0 0 3 6 (48871594131190) true = box11156_13_gram15_right := by decide +kernel

private theorem box11156_13_gram16_run : box11156_13_gram15_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram15_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram15_left

private def box11156_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram15_left 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11156_13_gram16_left : Option (Grid 12) := box11156_13_gram16_leftRows.map Grid.ofRows
private theorem box11156_13_gram16_left_eq : splitChild? row11156Orientation.signs box11156_13_gram15_left 0 0 3 4 (85743634662212) false = box11156_13_gram16_left := by decide +kernel

private def box11156_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram15_left 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11156_13_gram16_right : Option (Grid 12) := box11156_13_gram16_rightRows.map Grid.ofRows
private theorem box11156_13_gram16_right_eq : splitChild? row11156Orientation.signs box11156_13_gram15_left 0 0 3 4 (85743634662212) true = box11156_13_gram16_right := by decide +kernel

private def box11156_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram16_left.bind (run row11156Orientation.signs 17 0xa983a943a341a13093a8a398a084a043a3418490a340a140a0989043936490414031))).map Grid.toRows)
private def box11156_13_gram17_run0 : Option (Grid 12) := box11156_13_gram17_run0Rows.map Grid.ofRows
private theorem box11156_13_gram17_run0_eq : (box11156_13_gram16_left.bind (run row11156Orientation.signs 17 0xa983a943a341a13093a8a398a084a043a3418490a340a140a0989043936490414031)) = box11156_13_gram17_run0 := by decide +kernel

private theorem box11156_13_gram17_run : box11156_13_gram16_left.bind (run row11156Orientation.signs 17 0xa983a943a341a13093a8a398a084a043a3418490a340a140a0989043936490414031) = box11156_13_gram17_run0 :=
  box11156_13_gram17_run0_eq

def box11156_13_gram17 : Tree 12 := .close 17 0xa983a943a341a13093a8a398a084a043a3418490a340a140a0989043936490414031
private theorem box11156_13_gram17_checked : box11156_13_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram17_run (by decide +kernel)

private def box11156_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram16_right.bind (run row11156Orientation.signs 24 0xa094908484a3a983a043804390626032a34184a384939243a132213093a8a3989364a2545463a342a341904140313240))).map Grid.toRows)
private def box11156_13_gram18_run0 : Option (Grid 12) := box11156_13_gram18_run0Rows.map Grid.ofRows
private theorem box11156_13_gram18_run0_eq : (box11156_13_gram16_right.bind (run row11156Orientation.signs 24 0xa094908484a3a983a043804390626032a34184a384939243a132213093a8a3989364a2545463a342a341904140313240)) = box11156_13_gram18_run0 := by decide +kernel

private theorem box11156_13_gram18_run : box11156_13_gram16_right.bind (run row11156Orientation.signs 24 0xa094908484a3a983a043804390626032a34184a384939243a132213093a8a3989364a2545463a342a341904140313240) = box11156_13_gram18_run0 :=
  box11156_13_gram18_run0_eq

def box11156_13_gram18 : Tree 12 := .close 24 0xa094908484a3a983a043804390626032a34184a384939243a132213093a8a3989364a2545463a342a341904140313240
private theorem box11156_13_gram18_checked : box11156_13_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram18_run (by decide +kernel)

def box11156_13_gram16 : Tree 12 := .split 0 0x0 3 4 (85743634662212) box11156_13_gram17 box11156_13_gram18
private theorem box11156_13_gram16_checked : box11156_13_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram16_run box11156_13_gram16_left_eq box11156_13_gram16_right_eq box11156_13_gram17_checked box11156_13_gram18_checked

private def box11156_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram15_right.bind (run row11156Orientation.signs 2 0xb4a55463))).map Grid.toRows)
private def box11156_13_gram19_run0 : Option (Grid 12) := box11156_13_gram19_run0Rows.map Grid.ofRows
private theorem box11156_13_gram19_run0_eq : (box11156_13_gram15_right.bind (run row11156Orientation.signs 2 0xb4a55463)) = box11156_13_gram19_run0 := by decide +kernel

private theorem box11156_13_gram19_run : box11156_13_gram15_right.bind (run row11156Orientation.signs 2 0xb4a55463) = box11156_13_gram19_run0 :=
  box11156_13_gram19_run0_eq

private def box11156_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram19_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11156_13_gram19_left : Option (Grid 12) := box11156_13_gram19_leftRows.map Grid.ofRows
private theorem box11156_13_gram19_left_eq : splitChild? row11156Orientation.signs box11156_13_gram19_run0 0 0 3 4 (85743634662212) false = box11156_13_gram19_left := by decide +kernel

private def box11156_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram19_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11156_13_gram19_right : Option (Grid 12) := box11156_13_gram19_rightRows.map Grid.ofRows
private theorem box11156_13_gram19_right_eq : splitChild? row11156Orientation.signs box11156_13_gram19_run0 0 0 3 4 (85743634662212) true = box11156_13_gram19_right := by decide +kernel

private def box11156_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram19_left.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a384a3a643a243a3418490a140a043804390626032a3418490a398a0989264b07380439062b342a342534284934263924332409364426370636543604340313240))).map Grid.toRows)
private def box11156_13_gram20_run0 : Option (Grid 12) := box11156_13_gram20_run0Rows.map Grid.ofRows
private theorem box11156_13_gram20_run0_eq : (box11156_13_gram19_left.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a384a3a643a243a3418490a140a043804390626032a3418490a398a0989264b07380439062b342a342534284934263924332409364426370636543604340313240)) = box11156_13_gram20_run0 := by decide +kernel

private def box11156_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram20_run0.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a3))).map Grid.toRows)
private def box11156_13_gram20_run32 : Option (Grid 12) := box11156_13_gram20_run32Rows.map Grid.ofRows
private theorem box11156_13_gram20_run32_eq : (box11156_13_gram20_run0.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a3)) = box11156_13_gram20_run32 := by decide +kernel

private def box11156_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram20_run32.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493))).map Grid.toRows)
private def box11156_13_gram20_run64 : Option (Grid 12) := box11156_13_gram20_run64Rows.map Grid.ofRows
private theorem box11156_13_gram20_run64_eq : (box11156_13_gram20_run32.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493)) = box11156_13_gram20_run64 := by decide +kernel

private theorem box11156_13_gram20_run : box11156_13_gram19_left.bind (run row11156Orientation.signs 96 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a384a3a643a243a3418490a140a043804390626032a3418490a398a0989264b07380439062b342a342534284934263924332409364426370636543604340313240) = box11156_13_gram20_run64 :=
  run_from_eq row11156Orientation.signs 32 64 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a384a3a643a243a3418490a140a043804390626032a3418490a398a0989264b07380439062b342a342534284934263924332409364426370636543604340313240 box11156_13_gram20_run0_eq (run_from_eq row11156Orientation.signs 32 32 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a3 box11156_13_gram20_run32_eq (box11156_13_gram20_run64_eq))

def box11156_13_gram20 : Tree 12 := .close 96 0x32b6b376b2a5b68586946394b86486a384a3b673a253a643a243b3426532324093a8a398849642965386b376b4a5b2a5b6858694639486a384a354a3a8938493b6739263a253a943a643a2439243b3426532b84093a8a39842965386b4a5b2a58694a25454a38493b073a9439243b342b0426532324093a85386b2a5869486a384a3a643a243a3418490a140a043804390626032a3418490a398a0989264b07380439062b342a342534284934263924332409364426370636543604340313240
private theorem box11156_13_gram20_checked : box11156_13_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram20_run (by decide +kernel)

private def box11156_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram19_right.bind (run row11156Orientation.signs 32 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a04380439362906253426042a34184903240a3989264426393629062a132603232402130a39893649264a2545463426365439243214360439362a3426032a34140313240))).map Grid.toRows)
private def box11156_13_gram21_run0 : Option (Grid 12) := box11156_13_gram21_run0Rows.map Grid.ofRows
private theorem box11156_13_gram21_run0_eq : (box11156_13_gram19_right.bind (run row11156Orientation.signs 32 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a04380439362906253426042a34184903240a3989264426393629062a132603232402130a39893649264a2545463426365439243214360439362a3426032a34140313240)) = box11156_13_gram21_run0 := by decide +kernel

private def box11156_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram21_run0.bind (run row11156Orientation.signs 32 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a0438043))).map Grid.toRows)
private def box11156_13_gram21_run32 : Option (Grid 12) := box11156_13_gram21_run32Rows.map Grid.ofRows
private theorem box11156_13_gram21_run32_eq : (box11156_13_gram21_run0.bind (run row11156Orientation.signs 32 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a0438043)) = box11156_13_gram21_run32 := by decide +kernel

private def box11156_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram21_run32.bind (run row11156Orientation.signs 10 0x50a4a08484a354a3a043804350425432a3414031))).map Grid.toRows)
private def box11156_13_gram21_run64 : Option (Grid 12) := box11156_13_gram21_run64Rows.map Grid.ofRows
private theorem box11156_13_gram21_run64_eq : (box11156_13_gram21_run32.bind (run row11156Orientation.signs 10 0x50a4a08484a354a3a043804350425432a3414031)) = box11156_13_gram21_run64 := by decide +kernel

private theorem box11156_13_gram21_run : box11156_13_gram19_right.bind (run row11156Orientation.signs 74 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a04380439362906253426042a34184903240a3989264426393629062a132603232402130a39893649264a2545463426365439243214360439362a3426032a34140313240) = box11156_13_gram21_run64 :=
  run_from_eq row11156Orientation.signs 32 42 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a04380439362906253426042a34184903240a3989264426393629062a132603232402130a39893649264a2545463426365439243214360439362a3426032a34140313240 box11156_13_gram21_run0_eq (run_from_eq row11156Orientation.signs 32 10 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a0438043 box11156_13_gram21_run32_eq (box11156_13_gram21_run64_eq))

def box11156_13_gram21 : Tree 12 := .close 74 0x50a4a08484a354a3a043804350425432a34140318490324043a853868694a38484a354a3426380436532849053868694a38484a38043906265326032a34184903240a140a39853868694926484a34263a04380439362906253426042a34184903240a3989264426393629062a132603232402130a39893649264a2545463426365439243214360439362a3426032a34140313240
private theorem box11156_13_gram21_checked : box11156_13_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram21_run (by decide +kernel)

def box11156_13_gram19 : Tree 12 := .split 2 0xb4a55463 3 4 (85743634662212) box11156_13_gram20 box11156_13_gram21
private theorem box11156_13_gram19_checked : box11156_13_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram19_run box11156_13_gram19_left_eq box11156_13_gram19_right_eq box11156_13_gram20_checked box11156_13_gram21_checked

def box11156_13_gram15 : Tree 12 := .split 1 0x4031 3 6 (48871594131190) box11156_13_gram16 box11156_13_gram19
private theorem box11156_13_gram15_checked : box11156_13_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram15_run box11156_13_gram15_left_eq box11156_13_gram15_right_eq box11156_13_gram16_checked box11156_13_gram19_checked

def box11156_13_gram3 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11156_13_gram4 box11156_13_gram15
theorem box11156_13_gram3_checked : box11156_13_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram3_run box11156_13_gram3_left_eq box11156_13_gram3_right_eq box11156_13_gram4_checked box11156_13_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
