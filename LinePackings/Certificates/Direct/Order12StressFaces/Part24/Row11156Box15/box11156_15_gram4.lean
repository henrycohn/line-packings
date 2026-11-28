module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

/-! # Gram checks for row 11156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_15_gram4_run : box11156_15_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram3_left

private def box11156_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram3_left 0 0 3 6 (50367703864029) false).map Grid.toRows)
private def box11156_15_gram4_left : Option (Grid 12) := box11156_15_gram4_leftRows.map Grid.ofRows
private theorem box11156_15_gram4_left_eq : splitChild? row11156Orientation.signs box11156_15_gram3_left 0 0 3 6 (50367703864029) false = box11156_15_gram4_left := by decide +kernel

private def box11156_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram3_left 0 0 3 6 (50367703864029) true).map Grid.toRows)
private def box11156_15_gram4_right : Option (Grid 12) := box11156_15_gram4_rightRows.map Grid.ofRows
private theorem box11156_15_gram4_right_eq : splitChild? row11156Orientation.signs box11156_15_gram3_left 0 0 3 6 (50367703864029) true = box11156_15_gram4_right := by decide +kernel

private def box11156_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram4_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_15_gram5_run0 : Option (Grid 12) := box11156_15_gram5_run0Rows.map Grid.ofRows
private theorem box11156_15_gram5_run0_eq : (box11156_15_gram4_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_15_gram5_run0 := by decide +kernel

private theorem box11156_15_gram5_run : box11156_15_gram4_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_15_gram5_run0 :=
  box11156_15_gram5_run0_eq

private def box11156_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram5_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11156_15_gram5_left : Option (Grid 12) := box11156_15_gram5_leftRows.map Grid.ofRows
private theorem box11156_15_gram5_left_eq : splitChild? row11156Orientation.signs box11156_15_gram5_run0 0 0 3 4 (48915763228027) false = box11156_15_gram5_left := by decide +kernel

private def box11156_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram5_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11156_15_gram5_right : Option (Grid 12) := box11156_15_gram5_rightRows.map Grid.ofRows
private theorem box11156_15_gram5_right_eq : splitChild? row11156Orientation.signs box11156_15_gram5_run0 0 0 3 4 (48915763228027) true = box11156_15_gram5_right := by decide +kernel

private def box11156_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram5_left.bind (run row11156Orientation.signs 8 0xa09890439031a3949364914361434031))).map Grid.toRows)
private def box11156_15_gram6_run0 : Option (Grid 12) := box11156_15_gram6_run0Rows.map Grid.ofRows
private theorem box11156_15_gram6_run0_eq : (box11156_15_gram5_left.bind (run row11156Orientation.signs 8 0xa09890439031a3949364914361434031)) = box11156_15_gram6_run0 := by decide +kernel

private theorem box11156_15_gram6_run : box11156_15_gram5_left.bind (run row11156Orientation.signs 8 0xa09890439031a3949364914361434031) = box11156_15_gram6_run0 :=
  box11156_15_gram6_run0_eq

private def box11156_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram6_run0 0 0 3 6 (40122037908815) false).map Grid.toRows)
private def box11156_15_gram6_left : Option (Grid 12) := box11156_15_gram6_leftRows.map Grid.ofRows
private theorem box11156_15_gram6_left_eq : splitChild? row11156Orientation.signs box11156_15_gram6_run0 0 0 3 6 (40122037908815) false = box11156_15_gram6_left := by decide +kernel

private def box11156_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram6_run0 0 0 3 6 (40122037908815) true).map Grid.toRows)
private def box11156_15_gram6_right : Option (Grid 12) := box11156_15_gram6_rightRows.map Grid.ofRows
private theorem box11156_15_gram6_right_eq : splitChild? row11156Orientation.signs box11156_15_gram6_run0 0 0 3 6 (40122037908815) true = box11156_15_gram6_right := by decide +kernel

private def box11156_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram6_left.bind (run row11156Orientation.signs 24 0x5432324054ba539895a7b4a797a674a642a575a4a763a263a643a3983260a340b4a5a394936474635463406360436031))).map Grid.toRows)
private def box11156_15_gram7_run0 : Option (Grid 12) := box11156_15_gram7_run0Rows.map Grid.ofRows
private theorem box11156_15_gram7_run0_eq : (box11156_15_gram6_left.bind (run row11156Orientation.signs 24 0x5432324054ba539895a7b4a797a674a642a575a4a763a263a643a3983260a340b4a5a394936474635463406360436031)) = box11156_15_gram7_run0 := by decide +kernel

private theorem box11156_15_gram7_run : box11156_15_gram6_left.bind (run row11156Orientation.signs 24 0x5432324054ba539895a7b4a797a674a642a575a4a763a263a643a3983260a340b4a5a394936474635463406360436031) = box11156_15_gram7_run0 :=
  box11156_15_gram7_run0_eq

def box11156_15_gram7 : Tree 12 := .close 24 0x5432324054ba539895a7b4a797a674a642a575a4a763a263a643a3983260a340b4a5a394936474635463406360436031
private theorem box11156_15_gram7_checked : box11156_15_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram7_run (by decide +kernel)

private def box11156_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram6_right.bind (run row11156Orientation.signs 32 0x854343a25342324054ba539895a797a6b4a6b4a542a5b6a475a4a254b673a7638463a263a643b342a36154ba86a9b4a674a6b6a4b3a44263a163a643a39884933260a340b4a5936474635463406360436031))).map Grid.toRows)
private def box11156_15_gram8_run0 : Option (Grid 12) := box11156_15_gram8_run0Rows.map Grid.ofRows
private theorem box11156_15_gram8_run0_eq : (box11156_15_gram6_right.bind (run row11156Orientation.signs 32 0x854343a25342324054ba539895a797a6b4a6b4a542a5b6a475a4a254b673a7638463a263a643b342a36154ba86a9b4a674a6b6a4b3a44263a163a643a39884933260a340b4a5936474635463406360436031)) = box11156_15_gram8_run0 := by decide +kernel

private def box11156_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram8_run0.bind (run row11156Orientation.signs 9 0x854343a25342324054ba539895a797a6b4a6))).map Grid.toRows)
private def box11156_15_gram8_run32 : Option (Grid 12) := box11156_15_gram8_run32Rows.map Grid.ofRows
private theorem box11156_15_gram8_run32_eq : (box11156_15_gram8_run0.bind (run row11156Orientation.signs 9 0x854343a25342324054ba539895a797a6b4a6)) = box11156_15_gram8_run32 := by decide +kernel

private theorem box11156_15_gram8_run : box11156_15_gram6_right.bind (run row11156Orientation.signs 41 0x854343a25342324054ba539895a797a6b4a6b4a542a5b6a475a4a254b673a7638463a263a643b342a36154ba86a9b4a674a6b6a4b3a44263a163a643a39884933260a340b4a5936474635463406360436031) = box11156_15_gram8_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0x854343a25342324054ba539895a797a6b4a6b4a542a5b6a475a4a254b673a7638463a263a643b342a36154ba86a9b4a674a6b6a4b3a44263a163a643a39884933260a340b4a5936474635463406360436031 box11156_15_gram8_run0_eq (box11156_15_gram8_run32_eq)

def box11156_15_gram8 : Tree 12 := .close 41 0x854343a25342324054ba539895a797a6b4a6b4a542a5b6a475a4a254b673a7638463a263a643b342a36154ba86a9b4a674a6b6a4b3a44263a163a643a39884933260a340b4a5936474635463406360436031
private theorem box11156_15_gram8_checked : box11156_15_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram8_run (by decide +kernel)

def box11156_15_gram6 : Tree 12 := .split 8 0xa09890439031a3949364914361434031 3 6 (40122037908815) box11156_15_gram7 box11156_15_gram8
private theorem box11156_15_gram6_checked : box11156_15_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram6_run box11156_15_gram6_left_eq box11156_15_gram6_right_eq box11156_15_gram7_checked box11156_15_gram8_checked

private def box11156_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram5_right.bind (run row11156Orientation.signs 32 0x32a4a254542054bab4a6b4a542a5b6a450a4a263a643a043a3413240a14054baa398a08442638043b4328490a3403240a09842639043804384903240b4a59364849354639043a04190414031))).map Grid.toRows)
private def box11156_15_gram9_run0 : Option (Grid 12) := box11156_15_gram9_run0Rows.map Grid.ofRows
private theorem box11156_15_gram9_run0_eq : (box11156_15_gram5_right.bind (run row11156Orientation.signs 32 0x32a4a254542054bab4a6b4a542a5b6a450a4a263a643a043a3413240a14054baa398a08442638043b4328490a3403240a09842639043804384903240b4a59364849354639043a04190414031)) = box11156_15_gram9_run0 := by decide +kernel

private def box11156_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram9_run0.bind (run row11156Orientation.signs 6 0x32a4a254542054bab4a6b4a5))).map Grid.toRows)
private def box11156_15_gram9_run32 : Option (Grid 12) := box11156_15_gram9_run32Rows.map Grid.ofRows
private theorem box11156_15_gram9_run32_eq : (box11156_15_gram9_run0.bind (run row11156Orientation.signs 6 0x32a4a254542054bab4a6b4a5)) = box11156_15_gram9_run32 := by decide +kernel

private theorem box11156_15_gram9_run : box11156_15_gram5_right.bind (run row11156Orientation.signs 38 0x32a4a254542054bab4a6b4a542a5b6a450a4a263a643a043a3413240a14054baa398a08442638043b4328490a3403240a09842639043804384903240b4a59364849354639043a04190414031) = box11156_15_gram9_run32 :=
  run_from_eq row11156Orientation.signs 32 6 0x32a4a254542054bab4a6b4a542a5b6a450a4a263a643a043a3413240a14054baa398a08442638043b4328490a3403240a09842639043804384903240b4a59364849354639043a04190414031 box11156_15_gram9_run0_eq (box11156_15_gram9_run32_eq)

def box11156_15_gram9 : Tree 12 := .close 38 0x32a4a254542054bab4a6b4a542a5b6a450a4a263a643a043a3413240a14054baa398a08442638043b4328490a3403240a09842639043804384903240b4a59364849354639043a04190414031
private theorem box11156_15_gram9_checked : box11156_15_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram9_run (by decide +kernel)

def box11156_15_gram5 : Tree 12 := .split 1 0x9364 3 4 (48915763228027) box11156_15_gram6 box11156_15_gram9
private theorem box11156_15_gram5_checked : box11156_15_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram5_run box11156_15_gram5_left_eq box11156_15_gram5_right_eq box11156_15_gram6_checked box11156_15_gram9_checked

private theorem box11156_15_gram10_run : box11156_15_gram4_right.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram4_right :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram4_right

private def box11156_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram4_right 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11156_15_gram10_left : Option (Grid 12) := box11156_15_gram10_leftRows.map Grid.ofRows
private theorem box11156_15_gram10_left_eq : splitChild? row11156Orientation.signs box11156_15_gram4_right 0 0 3 4 (48915763228027) false = box11156_15_gram10_left := by decide +kernel

private def box11156_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram4_right 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11156_15_gram10_right : Option (Grid 12) := box11156_15_gram10_rightRows.map Grid.ofRows
private theorem box11156_15_gram10_right_eq : splitChild? row11156Orientation.signs box11156_15_gram4_right 0 0 3 4 (48915763228027) true = box11156_15_gram10_right := by decide +kernel

private def box11156_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram10_left.bind (run row11156Orientation.signs 6 0xa098904390319364a0424031))).map Grid.toRows)
private def box11156_15_gram11_run0 : Option (Grid 12) := box11156_15_gram11_run0Rows.map Grid.ofRows
private theorem box11156_15_gram11_run0_eq : (box11156_15_gram10_left.bind (run row11156Orientation.signs 6 0xa098904390319364a0424031)) = box11156_15_gram11_run0 := by decide +kernel

private theorem box11156_15_gram11_run : box11156_15_gram10_left.bind (run row11156Orientation.signs 6 0xa098904390319364a0424031) = box11156_15_gram11_run0 :=
  box11156_15_gram11_run0_eq

private def box11156_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram11_run0 0 0 3 6 (60613369819242) false).map Grid.toRows)
private def box11156_15_gram11_left : Option (Grid 12) := box11156_15_gram11_leftRows.map Grid.ofRows
private theorem box11156_15_gram11_left_eq : splitChild? row11156Orientation.signs box11156_15_gram11_run0 0 0 3 6 (60613369819242) false = box11156_15_gram11_left := by decide +kernel

private def box11156_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram11_run0 0 0 3 6 (60613369819242) true).map Grid.toRows)
private def box11156_15_gram11_right : Option (Grid 12) := box11156_15_gram11_rightRows.map Grid.ofRows
private theorem box11156_15_gram11_right_eq : splitChild? row11156Orientation.signs box11156_15_gram11_run0 0 0 3 6 (60613369819242) true = box11156_15_gram11_right := by decide +kernel

private def box11156_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram11_left.bind (run row11156Orientation.signs 6 0x3260a340a084849360319364))).map Grid.toRows)
private def box11156_15_gram12_run0 : Option (Grid 12) := box11156_15_gram12_run0Rows.map Grid.ofRows
private theorem box11156_15_gram12_run0_eq : (box11156_15_gram11_left.bind (run row11156Orientation.signs 6 0x3260a340a084849360319364)) = box11156_15_gram12_run0 := by decide +kernel

private theorem box11156_15_gram12_run : box11156_15_gram11_left.bind (run row11156Orientation.signs 6 0x3260a340a084849360319364) = box11156_15_gram12_run0 :=
  box11156_15_gram12_run0_eq

private def box11156_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram12_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11156_15_gram12_left : Option (Grid 12) := box11156_15_gram12_leftRows.map Grid.ofRows
private theorem box11156_15_gram12_left_eq : splitChild? row11156Orientation.signs box11156_15_gram12_run0 0 0 3 4 (39396067590814) false = box11156_15_gram12_left := by decide +kernel

private def box11156_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram12_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11156_15_gram12_right : Option (Grid 12) := box11156_15_gram12_rightRows.map Grid.ofRows
private theorem box11156_15_gram12_right_eq : splitChild? row11156Orientation.signs box11156_15_gram12_run0 0 0 3 4 (39396067590814) true = box11156_15_gram12_right := by decide +kernel

private def box11156_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram12_left.bind (run row11156Orientation.signs 15 0x42a5a243a361326042a5a263a64360313260a398a3949364614360434031))).map Grid.toRows)
private def box11156_15_gram13_run0 : Option (Grid 12) := box11156_15_gram13_run0Rows.map Grid.ofRows
private theorem box11156_15_gram13_run0_eq : (box11156_15_gram12_left.bind (run row11156Orientation.signs 15 0x42a5a243a361326042a5a263a64360313260a398a3949364614360434031)) = box11156_15_gram13_run0 := by decide +kernel

private theorem box11156_15_gram13_run : box11156_15_gram12_left.bind (run row11156Orientation.signs 15 0x42a5a243a361326042a5a263a64360313260a398a3949364614360434031) = box11156_15_gram13_run0 :=
  box11156_15_gram13_run0_eq

def box11156_15_gram13 : Tree 12 := .close 15 0x42a5a243a361326042a5a263a64360313260a398a3949364614360434031
private theorem box11156_15_gram13_checked : box11156_15_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram13_run (by decide +kernel)

private def box11156_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram12_right.bind (run row11156Orientation.signs 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031))).map Grid.toRows)
private def box11156_15_gram14_run0 : Option (Grid 12) := box11156_15_gram14_run0Rows.map Grid.ofRows
private theorem box11156_15_gram14_run0_eq : (box11156_15_gram12_right.bind (run row11156Orientation.signs 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031)) = box11156_15_gram14_run0 := by decide +kernel

private theorem box11156_15_gram14_run : box11156_15_gram12_right.bind (run row11156Orientation.signs 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031) = box11156_15_gram14_run0 :=
  box11156_15_gram14_run0_eq

def box11156_15_gram14 : Tree 12 := .close 15 0x6342324042a5a263a643a3413240a140a398a08493648493426380434031
private theorem box11156_15_gram14_checked : box11156_15_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram14_run (by decide +kernel)

def box11156_15_gram12 : Tree 12 := .split 6 0x3260a340a084849360319364 3 4 (39396067590814) box11156_15_gram13 box11156_15_gram14
private theorem box11156_15_gram12_checked : box11156_15_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram12_run box11156_15_gram12_left_eq box11156_15_gram12_right_eq box11156_15_gram13_checked box11156_15_gram14_checked

private def box11156_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram11_right.bind (run row11156Orientation.signs 8 0xa0848493b4a593645463706360436031))).map Grid.toRows)
private def box11156_15_gram15_run0 : Option (Grid 12) := box11156_15_gram15_run0Rows.map Grid.ofRows
private theorem box11156_15_gram15_run0_eq : (box11156_15_gram11_right.bind (run row11156Orientation.signs 8 0xa0848493b4a593645463706360436031)) = box11156_15_gram15_run0 := by decide +kernel

private theorem box11156_15_gram15_run : box11156_15_gram11_right.bind (run row11156Orientation.signs 8 0xa0848493b4a593645463706360436031) = box11156_15_gram15_run0 :=
  box11156_15_gram15_run0_eq

private def box11156_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram15_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11156_15_gram15_left : Option (Grid 12) := box11156_15_gram15_leftRows.map Grid.ofRows
private theorem box11156_15_gram15_left_eq : splitChild? row11156Orientation.signs box11156_15_gram15_run0 0 0 3 4 (39396067590814) false = box11156_15_gram15_left := by decide +kernel

private def box11156_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram15_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11156_15_gram15_right : Option (Grid 12) := box11156_15_gram15_rightRows.map Grid.ofRows
private theorem box11156_15_gram15_right_eq : splitChild? row11156Orientation.signs box11156_15_gram15_run0 0 0 3 4 (39396067590814) true = box11156_15_gram15_right := by decide +kernel

private def box11156_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram15_left.bind (run row11156Orientation.signs 32 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4b3a4a254a643a243a36154bab4a6b6a4a1644263a6438043a3613260a398a186a6848493819340636031a34086a9a394a6749364746386436143604340317430))).map Grid.toRows)
private def box11156_15_gram16_run0 : Option (Grid 12) := box11156_15_gram16_run0Rows.map Grid.ofRows
private theorem box11156_15_gram16_run0_eq : (box11156_15_gram15_left.bind (run row11156Orientation.signs 32 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4b3a4a254a643a243a36154bab4a6b6a4a1644263a6438043a3613260a398a186a6848493819340636031a34086a9a394a6749364746386436143604340317430)) = box11156_15_gram16_run0 := by decide +kernel

private def box11156_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram16_run0.bind (run row11156Orientation.signs 27 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4))).map Grid.toRows)
private def box11156_15_gram16_run32 : Option (Grid 12) := box11156_15_gram16_run32Rows.map Grid.ofRows
private theorem box11156_15_gram16_run32_eq : (box11156_15_gram16_run0.bind (run row11156Orientation.signs 27 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4)) = box11156_15_gram16_run32 := by decide +kernel

private theorem box11156_15_gram16_run : box11156_15_gram15_left.bind (run row11156Orientation.signs 59 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4b3a4a254a643a243a36154bab4a6b6a4a1644263a6438043a3613260a398a186a6848493819340636031a34086a9a394a6749364746386436143604340317430) = box11156_15_gram16_run32 :=
  run_from_eq row11156Orientation.signs 32 27 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4b3a4a254a643a243a36154bab4a6b6a4a1644263a6438043a3613260a398a186a6848493819340636031a34086a9a394a6749364746386436143604340317430 box11156_15_gram16_run0_eq (box11156_15_gram16_run32_eq)

def box11156_15_gram16 : Tree 12 := .close 59 0x40a5408550a4a043a3b25062b34265ba54ba32b6b4a6b4a5b2a542a5a254b673a643a243b342b632a36154bab4a6b4a5b2a542a5b6a4b3a4a254a643a243a36154bab4a6b6a4a1644263a6438043a3613260a398a186a6848493819340636031a34086a9a394a6749364746386436143604340317430
private theorem box11156_15_gram16_checked : box11156_15_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram16_run (by decide +kernel)

private def box11156_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram15_right.bind (run row11156Orientation.signs 16 0x42a54263a243324042a5a263a643a3413240a140a398a084936484934031a340))).map Grid.toRows)
private def box11156_15_gram17_run0 : Option (Grid 12) := box11156_15_gram17_run0Rows.map Grid.ofRows
private theorem box11156_15_gram17_run0_eq : (box11156_15_gram15_right.bind (run row11156Orientation.signs 16 0x42a54263a243324042a5a263a643a3413240a140a398a084936484934031a340)) = box11156_15_gram17_run0 := by decide +kernel

private theorem box11156_15_gram17_run : box11156_15_gram15_right.bind (run row11156Orientation.signs 16 0x42a54263a243324042a5a263a643a3413240a140a398a084936484934031a340) = box11156_15_gram17_run0 :=
  box11156_15_gram17_run0_eq

def box11156_15_gram17 : Tree 12 := .close 16 0x42a54263a243324042a5a263a643a3413240a140a398a084936484934031a340
private theorem box11156_15_gram17_checked : box11156_15_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram17_run (by decide +kernel)

def box11156_15_gram15 : Tree 12 := .split 8 0xa0848493b4a593645463706360436031 3 4 (39396067590814) box11156_15_gram16 box11156_15_gram17
private theorem box11156_15_gram15_checked : box11156_15_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram15_run box11156_15_gram15_left_eq box11156_15_gram15_right_eq box11156_15_gram16_checked box11156_15_gram17_checked

def box11156_15_gram11 : Tree 12 := .split 6 0xa098904390319364a0424031 3 6 (60613369819242) box11156_15_gram12 box11156_15_gram15
private theorem box11156_15_gram11_checked : box11156_15_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram11_run box11156_15_gram11_left_eq box11156_15_gram11_right_eq box11156_15_gram12_checked box11156_15_gram15_checked

private def box11156_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram10_right.bind (run row11156Orientation.signs 17 0xa341a163a643a341a398a340a0988043849090433240743093647063604390414031))).map Grid.toRows)
private def box11156_15_gram18_run0 : Option (Grid 12) := box11156_15_gram18_run0Rows.map Grid.ofRows
private theorem box11156_15_gram18_run0_eq : (box11156_15_gram10_right.bind (run row11156Orientation.signs 17 0xa341a163a643a341a398a340a0988043849090433240743093647063604390414031)) = box11156_15_gram18_run0 := by decide +kernel

private theorem box11156_15_gram18_run : box11156_15_gram10_right.bind (run row11156Orientation.signs 17 0xa341a163a643a341a398a340a0988043849090433240743093647063604390414031) = box11156_15_gram18_run0 :=
  box11156_15_gram18_run0_eq

private def box11156_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram18_run0 0 0 3 6 (60613369819242) false).map Grid.toRows)
private def box11156_15_gram18_left : Option (Grid 12) := box11156_15_gram18_leftRows.map Grid.ofRows
private theorem box11156_15_gram18_left_eq : splitChild? row11156Orientation.signs box11156_15_gram18_run0 0 0 3 6 (60613369819242) false = box11156_15_gram18_left := by decide +kernel

private def box11156_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram18_run0 0 0 3 6 (60613369819242) true).map Grid.toRows)
private def box11156_15_gram18_right : Option (Grid 12) := box11156_15_gram18_rightRows.map Grid.ofRows
private theorem box11156_15_gram18_right_eq : splitChild? row11156Orientation.signs box11156_15_gram18_run0 0 0 3 6 (60613369819242) true = box11156_15_gram18_right := by decide +kernel

private def box11156_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram18_left.bind (run row11156Orientation.signs 11 0x42a54263a243324042a5a263a6433240a39893644263))).map Grid.toRows)
private def box11156_15_gram19_run0 : Option (Grid 12) := box11156_15_gram19_run0Rows.map Grid.ofRows
private theorem box11156_15_gram19_run0_eq : (box11156_15_gram18_left.bind (run row11156Orientation.signs 11 0x42a54263a243324042a5a263a6433240a39893644263)) = box11156_15_gram19_run0 := by decide +kernel

private theorem box11156_15_gram19_run : box11156_15_gram18_left.bind (run row11156Orientation.signs 11 0x42a54263a243324042a5a263a6433240a39893644263) = box11156_15_gram19_run0 :=
  box11156_15_gram19_run0_eq

def box11156_15_gram19 : Tree 12 := .close 11 0x42a54263a243324042a5a263a6433240a39893644263
private theorem box11156_15_gram19_checked : box11156_15_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram19_run (by decide +kernel)

private def box11156_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram18_right.bind (run row11156Orientation.signs 7 0x8490804384909364546380438490))).map Grid.toRows)
private def box11156_15_gram20_run0 : Option (Grid 12) := box11156_15_gram20_run0Rows.map Grid.ofRows
private theorem box11156_15_gram20_run0_eq : (box11156_15_gram18_right.bind (run row11156Orientation.signs 7 0x8490804384909364546380438490)) = box11156_15_gram20_run0 := by decide +kernel

private theorem box11156_15_gram20_run : box11156_15_gram18_right.bind (run row11156Orientation.signs 7 0x8490804384909364546380438490) = box11156_15_gram20_run0 :=
  box11156_15_gram20_run0_eq

private def box11156_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram20_run0 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11156_15_gram20_left : Option (Grid 12) := box11156_15_gram20_leftRows.map Grid.ofRows
private theorem box11156_15_gram20_left_eq : splitChild? row11156Orientation.signs box11156_15_gram20_run0 0 0 3 4 (58435458865239) false = box11156_15_gram20_left := by decide +kernel

private def box11156_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram20_run0 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11156_15_gram20_right : Option (Grid 12) := box11156_15_gram20_rightRows.map Grid.ofRows
private theorem box11156_15_gram20_right_eq : splitChild? row11156Orientation.signs box11156_15_gram20_run0 0 0 3 4 (58435458865239) true = box11156_15_gram20_right := by decide +kernel

private def box11156_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram20_left.bind (run row11156Orientation.signs 24 0x42b7b4a5b2a542a5a28572634263a843a2438243b43284903240a39842a593647463a2634263a64390438043a3414031))).map Grid.toRows)
private def box11156_15_gram21_run0 : Option (Grid 12) := box11156_15_gram21_run0Rows.map Grid.ofRows
private theorem box11156_15_gram21_run0_eq : (box11156_15_gram20_left.bind (run row11156Orientation.signs 24 0x42b7b4a5b2a542a5a28572634263a843a2438243b43284903240a39842a593647463a2634263a64390438043a3414031)) = box11156_15_gram21_run0 := by decide +kernel

private theorem box11156_15_gram21_run : box11156_15_gram20_left.bind (run row11156Orientation.signs 24 0x42b7b4a5b2a542a5a28572634263a843a2438243b43284903240a39842a593647463a2634263a64390438043a3414031) = box11156_15_gram21_run0 :=
  box11156_15_gram21_run0_eq

def box11156_15_gram21 : Tree 12 := .close 24 0x42b7b4a5b2a542a5a28572634263a843a2438243b43284903240a39842a593647463a2634263a64390438043a3414031
private theorem box11156_15_gram21_checked : box11156_15_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram21_run (by decide +kernel)

private def box11156_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram20_right.bind (run row11156Orientation.signs 25 0x42b7b4a5b2a542a5a2857263a843a2438243b43284903240a398a964936484a3746354634263a64390438043a34140313240))).map Grid.toRows)
private def box11156_15_gram22_run0 : Option (Grid 12) := box11156_15_gram22_run0Rows.map Grid.ofRows
private theorem box11156_15_gram22_run0_eq : (box11156_15_gram20_right.bind (run row11156Orientation.signs 25 0x42b7b4a5b2a542a5a2857263a843a2438243b43284903240a398a964936484a3746354634263a64390438043a34140313240)) = box11156_15_gram22_run0 := by decide +kernel

private theorem box11156_15_gram22_run : box11156_15_gram20_right.bind (run row11156Orientation.signs 25 0x42b7b4a5b2a542a5a2857263a843a2438243b43284903240a398a964936484a3746354634263a64390438043a34140313240) = box11156_15_gram22_run0 :=
  box11156_15_gram22_run0_eq

def box11156_15_gram22 : Tree 12 := .close 25 0x42b7b4a5b2a542a5a2857263a843a2438243b43284903240a398a964936484a3746354634263a64390438043a34140313240
private theorem box11156_15_gram22_checked : box11156_15_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram22_run (by decide +kernel)

def box11156_15_gram20 : Tree 12 := .split 7 0x8490804384909364546380438490 3 4 (58435458865239) box11156_15_gram21 box11156_15_gram22
private theorem box11156_15_gram20_checked : box11156_15_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram20_run box11156_15_gram20_left_eq box11156_15_gram20_right_eq box11156_15_gram21_checked box11156_15_gram22_checked

def box11156_15_gram18 : Tree 12 := .split 17 0xa341a163a643a341a398a340a0988043849090433240743093647063604390414031 3 6 (60613369819242) box11156_15_gram19 box11156_15_gram20
private theorem box11156_15_gram18_checked : box11156_15_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram18_run box11156_15_gram18_left_eq box11156_15_gram18_right_eq box11156_15_gram19_checked box11156_15_gram20_checked

def box11156_15_gram10 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11156_15_gram11 box11156_15_gram18
private theorem box11156_15_gram10_checked : box11156_15_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram10_run box11156_15_gram10_left_eq box11156_15_gram10_right_eq box11156_15_gram11_checked box11156_15_gram18_checked

def box11156_15_gram4 : Tree 12 := .split 0 0x0 3 6 (50367703864029) box11156_15_gram5 box11156_15_gram10
theorem box11156_15_gram4_checked : box11156_15_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram4_run box11156_15_gram4_left_eq box11156_15_gram4_right_eq box11156_15_gram5_checked box11156_15_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
