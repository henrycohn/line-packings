module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_12_gram3_run : box11156_12_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram2_left

private def box11156_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram2_left 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11156_12_gram3_left : Option (Grid 12) := box11156_12_gram3_leftRows.map Grid.ofRows
private theorem box11156_12_gram3_left_eq : splitChild? row11156Orientation.signs box11156_12_gram2_left 0 0 3 4 (65605301636824) false = box11156_12_gram3_left := by decide +kernel

private def box11156_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram2_left 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11156_12_gram3_right : Option (Grid 12) := box11156_12_gram3_rightRows.map Grid.ofRows
private theorem box11156_12_gram3_right_eq : splitChild? row11156Orientation.signs box11156_12_gram2_left 0 0 3 4 (65605301636824) true = box11156_12_gram3_right := by decide +kernel

private theorem box11156_12_gram4_run : box11156_12_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram3_left

private def box11156_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram3_left 0 0 3 6 (48123567332846) false).map Grid.toRows)
private def box11156_12_gram4_left : Option (Grid 12) := box11156_12_gram4_leftRows.map Grid.ofRows
private theorem box11156_12_gram4_left_eq : splitChild? row11156Orientation.signs box11156_12_gram3_left 0 0 3 6 (48123567332846) false = box11156_12_gram4_left := by decide +kernel

private def box11156_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram3_left 0 0 3 6 (48123567332846) true).map Grid.toRows)
private def box11156_12_gram4_right : Option (Grid 12) := box11156_12_gram4_rightRows.map Grid.ofRows
private theorem box11156_12_gram4_right_eq : splitChild? row11156Orientation.signs box11156_12_gram3_left 0 0 3 6 (48123567332846) true = box11156_12_gram4_right := by decide +kernel

private def box11156_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram4_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_12_gram5_run0 : Option (Grid 12) := box11156_12_gram5_run0Rows.map Grid.ofRows
private theorem box11156_12_gram5_run0_eq : (box11156_12_gram4_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_12_gram5_run0 := by decide +kernel

private theorem box11156_12_gram5_run : box11156_12_gram4_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_12_gram5_run0 :=
  box11156_12_gram5_run0_eq

private def box11156_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram5_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11156_12_gram5_left : Option (Grid 12) := box11156_12_gram5_leftRows.map Grid.ofRows
private theorem box11156_12_gram5_left_eq : splitChild? row11156Orientation.signs box11156_12_gram5_run0 0 0 3 4 (46096731560641) false = box11156_12_gram5_left := by decide +kernel

private def box11156_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram5_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11156_12_gram5_right : Option (Grid 12) := box11156_12_gram5_rightRows.map Grid.ofRows
private theorem box11156_12_gram5_right_eq : splitChild? row11156Orientation.signs box11156_12_gram5_run0 0 0 3 4 (46096731560641) true = box11156_12_gram5_right := by decide +kernel

private def box11156_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram5_left.bind (run row11156Orientation.signs 32 0xa1545483846351435342324054ba86a9b4a6518642a5a263a1638163a943a6435142a36186a9a398a643a6903260a340a198a09886948493819340639043863190316031a394936491646543914381436143604393414031))).map Grid.toRows)
private def box11156_12_gram6_run0 : Option (Grid 12) := box11156_12_gram6_run0Rows.map Grid.ofRows
private theorem box11156_12_gram6_run0_eq : (box11156_12_gram5_left.bind (run row11156Orientation.signs 32 0xa1545483846351435342324054ba86a9b4a6518642a5a263a1638163a943a6435142a36186a9a398a643a6903260a340a198a09886948493819340639043863190316031a394936491646543914381436143604393414031)) = box11156_12_gram6_run0 := by decide +kernel

private def box11156_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram6_run0.bind (run row11156Orientation.signs 12 0xa1545483846351435342324054ba86a9b4a6518642a5a263))).map Grid.toRows)
private def box11156_12_gram6_run32 : Option (Grid 12) := box11156_12_gram6_run32Rows.map Grid.ofRows
private theorem box11156_12_gram6_run32_eq : (box11156_12_gram6_run0.bind (run row11156Orientation.signs 12 0xa1545483846351435342324054ba86a9b4a6518642a5a263)) = box11156_12_gram6_run32 := by decide +kernel

private theorem box11156_12_gram6_run : box11156_12_gram5_left.bind (run row11156Orientation.signs 44 0xa1545483846351435342324054ba86a9b4a6518642a5a263a1638163a943a6435142a36186a9a398a643a6903260a340a198a09886948493819340639043863190316031a394936491646543914381436143604393414031) = box11156_12_gram6_run32 :=
  run_from_eq row11156Orientation.signs 32 12 0xa1545483846351435342324054ba86a9b4a6518642a5a263a1638163a943a6435142a36186a9a398a643a6903260a340a198a09886948493819340639043863190316031a394936491646543914381436143604393414031 box11156_12_gram6_run0_eq (box11156_12_gram6_run32_eq)

def box11156_12_gram6 : Tree 12 := .close 44 0xa1545483846351435342324054ba86a9b4a6518642a5a263a1638163a943a6435142a36186a9a398a643a6903260a340a198a09886948493819340639043863190316031a394936491646543914381436143604393414031
private theorem box11156_12_gram6_checked : box11156_12_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram6_run (by decide +kernel)

private def box11156_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram5_right.bind (run row11156Orientation.signs 23 0x869486a384a38493a643a341a14093a8a398a09890438043a3418490a340a140a098936484939043a04190414031))).map Grid.toRows)
private def box11156_12_gram7_run0 : Option (Grid 12) := box11156_12_gram7_run0Rows.map Grid.ofRows
private theorem box11156_12_gram7_run0_eq : (box11156_12_gram5_right.bind (run row11156Orientation.signs 23 0x869486a384a38493a643a341a14093a8a398a09890438043a3418490a340a140a098936484939043a04190414031)) = box11156_12_gram7_run0 := by decide +kernel

private theorem box11156_12_gram7_run : box11156_12_gram5_right.bind (run row11156Orientation.signs 23 0x869486a384a38493a643a341a14093a8a398a09890438043a3418490a340a140a098936484939043a04190414031) = box11156_12_gram7_run0 :=
  box11156_12_gram7_run0_eq

def box11156_12_gram7 : Tree 12 := .close 23 0x869486a384a38493a643a341a14093a8a398a09890438043a3418490a340a140a098936484939043a04190414031
private theorem box11156_12_gram7_checked : box11156_12_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram7_run (by decide +kernel)

def box11156_12_gram5 : Tree 12 := .split 1 0x9364 3 4 (46096731560641) box11156_12_gram6 box11156_12_gram7
private theorem box11156_12_gram5_checked : box11156_12_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram5_run box11156_12_gram5_left_eq box11156_12_gram5_right_eq box11156_12_gram6_checked box11156_12_gram7_checked

private def box11156_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_12_gram8_run0 : Option (Grid 12) := box11156_12_gram8_run0Rows.map Grid.ofRows
private theorem box11156_12_gram8_run0_eq : (box11156_12_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_12_gram8_run0 := by decide +kernel

private theorem box11156_12_gram8_run : box11156_12_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_12_gram8_run0 :=
  box11156_12_gram8_run0_eq

private def box11156_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram8_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11156_12_gram8_left : Option (Grid 12) := box11156_12_gram8_leftRows.map Grid.ofRows
private theorem box11156_12_gram8_left_eq : splitChild? row11156Orientation.signs box11156_12_gram8_run0 0 0 3 4 (46096731560641) false = box11156_12_gram8_left := by decide +kernel

private def box11156_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram8_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11156_12_gram8_right : Option (Grid 12) := box11156_12_gram8_rightRows.map Grid.ofRows
private theorem box11156_12_gram8_right_eq : splitChild? row11156Orientation.signs box11156_12_gram8_run0 0 0 3 4 (46096731560641) true = box11156_12_gram8_right := by decide +kernel

private def box11156_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram8_left.bind (run row11156Orientation.signs 7 0xa098904390319364a042a3414031))).map Grid.toRows)
private def box11156_12_gram9_run0 : Option (Grid 12) := box11156_12_gram9_run0Rows.map Grid.ofRows
private theorem box11156_12_gram9_run0_eq : (box11156_12_gram8_left.bind (run row11156Orientation.signs 7 0xa098904390319364a042a3414031)) = box11156_12_gram9_run0 := by decide +kernel

private theorem box11156_12_gram9_run : box11156_12_gram8_left.bind (run row11156Orientation.signs 7 0xa098904390319364a042a3414031) = box11156_12_gram9_run0 :=
  box11156_12_gram9_run0_eq

private def box11156_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram9_run0 0 0 3 6 (58891270257040) false).map Grid.toRows)
private def box11156_12_gram9_left : Option (Grid 12) := box11156_12_gram9_leftRows.map Grid.ofRows
private theorem box11156_12_gram9_left_eq : splitChild? row11156Orientation.signs box11156_12_gram9_run0 0 0 3 6 (58891270257040) false = box11156_12_gram9_left := by decide +kernel

private def box11156_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram9_run0 0 0 3 6 (58891270257040) true).map Grid.toRows)
private def box11156_12_gram9_right : Option (Grid 12) := box11156_12_gram9_rightRows.map Grid.ofRows
private theorem box11156_12_gram9_right_eq : splitChild? row11156Orientation.signs box11156_12_gram9_run0 0 0 3 6 (58891270257040) true = box11156_12_gram9_right := by decide +kernel

private def box11156_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram9_left.bind (run row11156Orientation.signs 32 0x3120328682a521a551a4a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a08484936031b4a5a3949364546361436043))).map Grid.toRows)
private def box11156_12_gram10_run0 : Option (Grid 12) := box11156_12_gram10_run0Rows.map Grid.ofRows
private theorem box11156_12_gram10_run0_eq : (box11156_12_gram9_left.bind (run row11156Orientation.signs 32 0x3120328682a521a551a4a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a08484936031b4a5a3949364546361436043)) = box11156_12_gram10_run0 := by decide +kernel

private def box11156_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram10_run0.bind (run row11156Orientation.signs 1 0x3120))).map Grid.toRows)
private def box11156_12_gram10_run32 : Option (Grid 12) := box11156_12_gram10_run32Rows.map Grid.ofRows
private theorem box11156_12_gram10_run32_eq : (box11156_12_gram10_run0.bind (run row11156Orientation.signs 1 0x3120)) = box11156_12_gram10_run32 := by decide +kernel

private theorem box11156_12_gram10_run : box11156_12_gram9_left.bind (run row11156Orientation.signs 33 0x3120328682a521a551a4a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a08484936031b4a5a3949364546361436043) = box11156_12_gram10_run32 :=
  run_from_eq row11156Orientation.signs 32 1 0x3120328682a521a551a4a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a08484936031b4a5a3949364546361436043 box11156_12_gram10_run0_eq (box11156_12_gram10_run32_eq)

def box11156_12_gram10 : Tree 12 := .close 33 0x3120328682a521a551a4a184a25486a3a8638463a2638163a643a36154ba86a9b4a6b6a4a163a943a643a3983260a340a08484936031b4a5a3949364546361436043
private theorem box11156_12_gram10_checked : box11156_12_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram10_run (by decide +kernel)

private def box11156_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram9_right.bind (run row11156Orientation.signs 32 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764a2548463746354ba86a9b4a674a6b4a542a5b6a4b3a4a263a643a36154bab4a6b6a4a163a6433260a39886436031a3406194a08484939143b4a5936454636043))).map Grid.toRows)
private def box11156_12_gram11_run0 : Option (Grid 12) := box11156_12_gram11_run0Rows.map Grid.ofRows
private theorem box11156_12_gram11_run0_eq : (box11156_12_gram9_right.bind (run row11156Orientation.signs 32 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764a2548463746354ba86a9b4a674a6b4a542a5b6a4b3a4a263a643a36154bab4a6b6a4a163a6433260a39886436031a3406194a08484939143b4a5936454636043)) = box11156_12_gram11_run0 := by decide +kernel

private def box11156_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram11_run0.bind (run row11156Orientation.signs 16 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764))).map Grid.toRows)
private def box11156_12_gram11_run32 : Option (Grid 12) := box11156_12_gram11_run32Rows.map Grid.ofRows
private theorem box11156_12_gram11_run32_eq : (box11156_12_gram11_run0.bind (run row11156Orientation.signs 16 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764)) = box11156_12_gram11_run32 := by decide +kernel

private theorem box11156_12_gram11_run : box11156_12_gram9_right.bind (run row11156Orientation.signs 48 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764a2548463746354ba86a9b4a674a6b4a542a5b6a4b3a4a263a643a36154bab4a6b6a4a163a6433260a39886436031a3406194a08484939143b4a5936454636043) = box11156_12_gram11_run32 :=
  run_from_eq row11156Orientation.signs 32 16 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764a2548463746354ba86a9b4a674a6b4a542a5b6a4b3a4a263a643a36154bab4a6b6a4a163a6433260a39886436031a3406194a08484939143b4a5936454636043 box11156_12_gram11_run0_eq (box11156_12_gram11_run32_eq)

def box11156_12_gram11 : Tree 12 := .close 48 0x40858073876370638643506265ba54bab485b873b673b34254bab4a5b2a58764a2548463746354ba86a9b4a674a6b4a542a5b6a4b3a4a263a643a36154bab4a6b6a4a163a6433260a39886436031a3406194a08484939143b4a5936454636043
private theorem box11156_12_gram11_checked : box11156_12_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram11_run (by decide +kernel)

def box11156_12_gram9 : Tree 12 := .split 7 0xa098904390319364a042a3414031 3 6 (58891270257040) box11156_12_gram10 box11156_12_gram11
private theorem box11156_12_gram9_checked : box11156_12_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram9_run box11156_12_gram9_left_eq box11156_12_gram9_right_eq box11156_12_gram10_checked box11156_12_gram11_checked

private def box11156_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram8_right.bind (run row11156Orientation.signs 27 0x42a54263a243a341324042a5a163a643a243a3413240a140a398a0848490a340a0984263904380438490324093648493904390414031))).map Grid.toRows)
private def box11156_12_gram12_run0 : Option (Grid 12) := box11156_12_gram12_run0Rows.map Grid.ofRows
private theorem box11156_12_gram12_run0_eq : (box11156_12_gram8_right.bind (run row11156Orientation.signs 27 0x42a54263a243a341324042a5a163a643a243a3413240a140a398a0848490a340a0984263904380438490324093648493904390414031)) = box11156_12_gram12_run0 := by decide +kernel

private theorem box11156_12_gram12_run : box11156_12_gram8_right.bind (run row11156Orientation.signs 27 0x42a54263a243a341324042a5a163a643a243a3413240a140a398a0848490a340a0984263904380438490324093648493904390414031) = box11156_12_gram12_run0 :=
  box11156_12_gram12_run0_eq

def box11156_12_gram12 : Tree 12 := .close 27 0x42a54263a243a341324042a5a163a643a243a3413240a140a398a0848490a340a0984263904380438490324093648493904390414031
private theorem box11156_12_gram12_checked : box11156_12_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram12_run (by decide +kernel)

def box11156_12_gram8 : Tree 12 := .split 1 0x9364 3 4 (46096731560641) box11156_12_gram9 box11156_12_gram12
private theorem box11156_12_gram8_checked : box11156_12_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram8_run box11156_12_gram8_left_eq box11156_12_gram8_right_eq box11156_12_gram9_checked box11156_12_gram12_checked

def box11156_12_gram4 : Tree 12 := .split 0 0x0 3 6 (48123567332846) box11156_12_gram5 box11156_12_gram8
private theorem box11156_12_gram4_checked : box11156_12_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram4_run box11156_12_gram4_left_eq box11156_12_gram4_right_eq box11156_12_gram5_checked box11156_12_gram8_checked

private def box11156_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram3_right.bind (run row11156Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11156_12_gram13_run0 : Option (Grid 12) := box11156_12_gram13_run0Rows.map Grid.ofRows
private theorem box11156_12_gram13_run0_eq : (box11156_12_gram3_right.bind (run row11156Orientation.signs 1 0x4031)) = box11156_12_gram13_run0 := by decide +kernel

private theorem box11156_12_gram13_run : box11156_12_gram3_right.bind (run row11156Orientation.signs 1 0x4031) = box11156_12_gram13_run0 :=
  box11156_12_gram13_run0_eq

private def box11156_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram13_run0 0 0 3 6 (48123567332846) false).map Grid.toRows)
private def box11156_12_gram13_left : Option (Grid 12) := box11156_12_gram13_leftRows.map Grid.ofRows
private theorem box11156_12_gram13_left_eq : splitChild? row11156Orientation.signs box11156_12_gram13_run0 0 0 3 6 (48123567332846) false = box11156_12_gram13_left := by decide +kernel

private def box11156_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram13_run0 0 0 3 6 (48123567332846) true).map Grid.toRows)
private def box11156_12_gram13_right : Option (Grid 12) := box11156_12_gram13_rightRows.map Grid.ofRows
private theorem box11156_12_gram13_right_eq : splitChild? row11156Orientation.signs box11156_12_gram13_run0 0 0 3 6 (48123567332846) true = box11156_12_gram13_right := by decide +kernel

private def box11156_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram13_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_12_gram14_run0 : Option (Grid 12) := box11156_12_gram14_run0Rows.map Grid.ofRows
private theorem box11156_12_gram14_run0_eq : (box11156_12_gram13_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_12_gram14_run0 := by decide +kernel

private theorem box11156_12_gram14_run : box11156_12_gram13_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_12_gram14_run0 :=
  box11156_12_gram14_run0_eq

private def box11156_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram14_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11156_12_gram14_left : Option (Grid 12) := box11156_12_gram14_leftRows.map Grid.ofRows
private theorem box11156_12_gram14_left_eq : splitChild? row11156Orientation.signs box11156_12_gram14_run0 0 0 3 4 (85113871713007) false = box11156_12_gram14_left := by decide +kernel

private def box11156_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram14_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11156_12_gram14_right : Option (Grid 12) := box11156_12_gram14_rightRows.map Grid.ofRows
private theorem box11156_12_gram14_right_eq : splitChild? row11156Orientation.signs box11156_12_gram14_run0 0 0 3 4 (85113871713007) true = box11156_12_gram14_right := by decide +kernel

private def box11156_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram14_left.bind (run row11156Orientation.signs 15 0xa398a341a340a140a09890438043849090a8a09893649043a04190414031))).map Grid.toRows)
private def box11156_12_gram15_run0 : Option (Grid 12) := box11156_12_gram15_run0Rows.map Grid.ofRows
private theorem box11156_12_gram15_run0_eq : (box11156_12_gram14_left.bind (run row11156Orientation.signs 15 0xa398a341a340a140a09890438043849090a8a09893649043a04190414031)) = box11156_12_gram15_run0 := by decide +kernel

private theorem box11156_12_gram15_run : box11156_12_gram14_left.bind (run row11156Orientation.signs 15 0xa398a341a340a140a09890438043849090a8a09893649043a04190414031) = box11156_12_gram15_run0 :=
  box11156_12_gram15_run0_eq

def box11156_12_gram15 : Tree 12 := .close 15 0xa398a341a340a140a09890438043849090a8a09893649043a04190414031
private theorem box11156_12_gram15_checked : box11156_12_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram15_run (by decide +kernel)

private def box11156_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram14_right.bind (run row11156Orientation.signs 13 0xa983a943a341a132213093a8a3989364a2545463a342a3413240))).map Grid.toRows)
private def box11156_12_gram16_run0 : Option (Grid 12) := box11156_12_gram16_run0Rows.map Grid.ofRows
private theorem box11156_12_gram16_run0_eq : (box11156_12_gram14_right.bind (run row11156Orientation.signs 13 0xa983a943a341a132213093a8a3989364a2545463a342a3413240)) = box11156_12_gram16_run0 := by decide +kernel

private theorem box11156_12_gram16_run : box11156_12_gram14_right.bind (run row11156Orientation.signs 13 0xa983a943a341a132213093a8a3989364a2545463a342a3413240) = box11156_12_gram16_run0 :=
  box11156_12_gram16_run0_eq

def box11156_12_gram16 : Tree 12 := .close 13 0xa983a943a341a132213093a8a3989364a2545463a342a3413240
private theorem box11156_12_gram16_checked : box11156_12_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram16_run (by decide +kernel)

def box11156_12_gram14 : Tree 12 := .split 1 0x9364 3 4 (85113871713007) box11156_12_gram15 box11156_12_gram16
private theorem box11156_12_gram14_checked : box11156_12_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram14_run box11156_12_gram14_left_eq box11156_12_gram14_right_eq box11156_12_gram15_checked box11156_12_gram16_checked

private theorem box11156_12_gram17_run : box11156_12_gram13_right.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram13_right :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram13_right

private def box11156_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram13_right 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11156_12_gram17_left : Option (Grid 12) := box11156_12_gram17_leftRows.map Grid.ofRows
private theorem box11156_12_gram17_left_eq : splitChild? row11156Orientation.signs box11156_12_gram13_right 0 0 3 4 (85113871713007) false = box11156_12_gram17_left := by decide +kernel

private def box11156_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram13_right 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11156_12_gram17_right : Option (Grid 12) := box11156_12_gram17_rightRows.map Grid.ofRows
private theorem box11156_12_gram17_right_eq : splitChild? row11156Orientation.signs box11156_12_gram13_right 0 0 3 4 (85113871713007) true = box11156_12_gram17_right := by decide +kernel

private def box11156_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram17_left.bind (run row11156Orientation.signs 32 0x986486a384a3a643a34143a8a3988496869486a384a38493a943a643a341a14093a8a398a0848043a3418490a340a140a0988043906292648493426392436032324093646043a0414031))).map Grid.toRows)
private def box11156_12_gram18_run0 : Option (Grid 12) := box11156_12_gram18_run0Rows.map Grid.ofRows
private theorem box11156_12_gram18_run0_eq : (box11156_12_gram17_left.bind (run row11156Orientation.signs 32 0x986486a384a3a643a34143a8a3988496869486a384a38493a943a643a341a14093a8a398a0848043a3418490a340a140a0988043906292648493426392436032324093646043a0414031)) = box11156_12_gram18_run0 := by decide +kernel

private def box11156_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram18_run0.bind (run row11156Orientation.signs 5 0x986486a384a3a643a341))).map Grid.toRows)
private def box11156_12_gram18_run32 : Option (Grid 12) := box11156_12_gram18_run32Rows.map Grid.ofRows
private theorem box11156_12_gram18_run32_eq : (box11156_12_gram18_run0.bind (run row11156Orientation.signs 5 0x986486a384a3a643a341)) = box11156_12_gram18_run32 := by decide +kernel

private theorem box11156_12_gram18_run : box11156_12_gram17_left.bind (run row11156Orientation.signs 37 0x986486a384a3a643a34143a8a3988496869486a384a38493a943a643a341a14093a8a398a0848043a3418490a340a140a0988043906292648493426392436032324093646043a0414031) = box11156_12_gram18_run32 :=
  run_from_eq row11156Orientation.signs 32 5 0x986486a384a3a643a34143a8a3988496869486a384a38493a943a643a341a14093a8a398a0848043a3418490a340a140a0988043906292648493426392436032324093646043a0414031 box11156_12_gram18_run0_eq (box11156_12_gram18_run32_eq)

def box11156_12_gram18 : Tree 12 := .close 37 0x986486a384a3a643a34143a8a3988496869486a384a38493a943a643a341a14093a8a398a0848043a3418490a340a140a0988043906292648493426392436032324093646043a0414031
private theorem box11156_12_gram18_checked : box11156_12_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram18_run (by decide +kernel)

private def box11156_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram17_right.bind (run row11156Orientation.signs 32 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a341849093a884a380439062a1326032a341849032409264426390439062a132603232402130a39893649264a254546342639243214360439362a3426032a34140313240))).map Grid.toRows)
private def box11156_12_gram19_run0 : Option (Grid 12) := box11156_12_gram19_run0Rows.map Grid.ofRows
private theorem box11156_12_gram19_run0_eq : (box11156_12_gram17_right.bind (run row11156Orientation.signs 32 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a341849093a884a380439062a1326032a341849032409264426390439062a132603232402130a39893649264a254546342639243214360439362a3426032a34140313240)) = box11156_12_gram19_run0 := by decide +kernel

private def box11156_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram19_run0.bind (run row11156Orientation.signs 17 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a3418490))).map Grid.toRows)
private def box11156_12_gram19_run32 : Option (Grid 12) := box11156_12_gram19_run32Rows.map Grid.ofRows
private theorem box11156_12_gram19_run32_eq : (box11156_12_gram19_run0.bind (run row11156Orientation.signs 17 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a3418490)) = box11156_12_gram19_run32 := by decide +kernel

private theorem box11156_12_gram19_run : box11156_12_gram17_right.bind (run row11156Orientation.signs 49 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a341849093a884a380439062a1326032a341849032409264426390439062a132603232402130a39893649264a254546342639243214360439362a3426032a34140313240) = box11156_12_gram19_run32 :=
  run_from_eq row11156Orientation.signs 32 17 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a341849093a884a380439062a1326032a341849032409264426390439062a132603232402130a39893649264a254546342639243214360439362a3426032a34140313240 box11156_12_gram19_run0_eq (box11156_12_gram19_run32_eq)

def box11156_12_gram19 : Tree 12 := .close 49 0xa394a38484a3a983a94393628490324093a8a38484a39263426380439362a341849093a884a380439062a1326032a341849032409264426390439062a132603232402130a39893649264a254546342639243214360439362a3426032a34140313240
private theorem box11156_12_gram19_checked : box11156_12_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram19_run (by decide +kernel)

def box11156_12_gram17 : Tree 12 := .split 0 0x0 3 4 (85113871713007) box11156_12_gram18 box11156_12_gram19
private theorem box11156_12_gram17_checked : box11156_12_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram17_run box11156_12_gram17_left_eq box11156_12_gram17_right_eq box11156_12_gram18_checked box11156_12_gram19_checked

def box11156_12_gram13 : Tree 12 := .split 1 0x4031 3 6 (48123567332846) box11156_12_gram14 box11156_12_gram17
private theorem box11156_12_gram13_checked : box11156_12_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram13_run box11156_12_gram13_left_eq box11156_12_gram13_right_eq box11156_12_gram14_checked box11156_12_gram17_checked

def box11156_12_gram3 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11156_12_gram4 box11156_12_gram13
theorem box11156_12_gram3_checked : box11156_12_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram3_run box11156_12_gram3_left_eq box11156_12_gram3_right_eq box11156_12_gram4_checked box11156_12_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
