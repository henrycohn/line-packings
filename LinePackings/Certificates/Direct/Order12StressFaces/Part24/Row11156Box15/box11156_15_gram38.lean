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
private theorem box11156_15_gram38_run : box11156_15_gram37_left.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram37_left :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram37_left

private def box11156_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram37_left 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11156_15_gram38_left : Option (Grid 12) := box11156_15_gram38_leftRows.map Grid.ofRows
private theorem box11156_15_gram38_left_eq : splitChild? row11156Orientation.signs box11156_15_gram37_left 0 0 3 4 (48915763228027) false = box11156_15_gram38_left := by decide +kernel

private def box11156_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram37_left 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11156_15_gram38_right : Option (Grid 12) := box11156_15_gram38_rightRows.map Grid.ofRows
private theorem box11156_15_gram38_right_eq : splitChild? row11156Orientation.signs box11156_15_gram37_left 0 0 3 4 (48915763228027) true = box11156_15_gram38_right := by decide +kernel

private def box11156_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram38_left.bind (run row11156Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11156_15_gram39_run0 : Option (Grid 12) := box11156_15_gram39_run0Rows.map Grid.ofRows
private theorem box11156_15_gram39_run0_eq : (box11156_15_gram38_left.bind (run row11156Orientation.signs 1 0x4031)) = box11156_15_gram39_run0 := by decide +kernel

private theorem box11156_15_gram39_run : box11156_15_gram38_left.bind (run row11156Orientation.signs 1 0x4031) = box11156_15_gram39_run0 :=
  box11156_15_gram39_run0_eq

private def box11156_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram39_run0 0 0 3 6 (81104701729669) false).map Grid.toRows)
private def box11156_15_gram39_left : Option (Grid 12) := box11156_15_gram39_leftRows.map Grid.ofRows
private theorem box11156_15_gram39_left_eq : splitChild? row11156Orientation.signs box11156_15_gram39_run0 0 0 3 6 (81104701729669) false = box11156_15_gram39_left := by decide +kernel

private def box11156_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram39_run0 0 0 3 6 (81104701729669) true).map Grid.toRows)
private def box11156_15_gram39_right : Option (Grid 12) := box11156_15_gram39_rightRows.map Grid.ofRows
private theorem box11156_15_gram39_right_eq : splitChild? row11156Orientation.signs box11156_15_gram39_run0 0 0 3 6 (81104701729669) true = box11156_15_gram39_right := by decide +kernel

private def box11156_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram39_left.bind (run row11156Orientation.signs 9 0xa09890439031b4a593645463706360436031))).map Grid.toRows)
private def box11156_15_gram40_run0 : Option (Grid 12) := box11156_15_gram40_run0Rows.map Grid.ofRows
private theorem box11156_15_gram40_run0_eq : (box11156_15_gram39_left.bind (run row11156Orientation.signs 9 0xa09890439031b4a593645463706360436031)) = box11156_15_gram40_run0 := by decide +kernel

private theorem box11156_15_gram40_run : box11156_15_gram39_left.bind (run row11156Orientation.signs 9 0xa09890439031b4a593645463706360436031) = box11156_15_gram40_run0 :=
  box11156_15_gram40_run0_eq

private def box11156_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram40_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11156_15_gram40_left : Option (Grid 12) := box11156_15_gram40_leftRows.map Grid.ofRows
private theorem box11156_15_gram40_left_eq : splitChild? row11156Orientation.signs box11156_15_gram40_run0 0 0 3 4 (39396067590814) false = box11156_15_gram40_left := by decide +kernel

private def box11156_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram40_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11156_15_gram40_right : Option (Grid 12) := box11156_15_gram40_rightRows.map Grid.ofRows
private theorem box11156_15_gram40_right_eq : splitChild? row11156Orientation.signs box11156_15_gram40_run0 0 0 3 4 (39396067590814) true = box11156_15_gram40_right := by decide +kernel

private def box11156_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram40_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6b6a4b4a5a643a36154bab4a6b6a4a164a643a3614263a163a643804390313260a3988493914390436031a340a084a67493648493746361436043a34140317430))).map Grid.toRows)
private def box11156_15_gram41_run0 : Option (Grid 12) := box11156_15_gram41_run0Rows.map Grid.ofRows
private theorem box11156_15_gram41_run0_eq : (box11156_15_gram40_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6b6a4b4a5a643a36154bab4a6b6a4a164a643a3614263a163a643804390313260a3988493914390436031a340a084a67493648493746361436043a34140317430)) = box11156_15_gram41_run0 := by decide +kernel

private def box11156_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram41_run0.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6))).map Grid.toRows)
private def box11156_15_gram41_run32 : Option (Grid 12) := box11156_15_gram41_run32Rows.map Grid.ofRows
private theorem box11156_15_gram41_run32_eq : (box11156_15_gram41_run0.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6)) = box11156_15_gram41_run32 := by decide +kernel

private def box11156_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram41_run32.bind (run row11156Orientation.signs 1 0x54ba))).map Grid.toRows)
private def box11156_15_gram41_run64 : Option (Grid 12) := box11156_15_gram41_run64Rows.map Grid.ofRows
private theorem box11156_15_gram41_run64_eq : (box11156_15_gram41_run32.bind (run row11156Orientation.signs 1 0x54ba)) = box11156_15_gram41_run64 := by decide +kernel

private theorem box11156_15_gram41_run : box11156_15_gram40_left.bind (run row11156Orientation.signs 65 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6b6a4b4a5a643a36154bab4a6b6a4a164a643a3614263a163a643804390313260a3988493914390436031a340a084a67493648493746361436043a34140317430) = box11156_15_gram41_run64 :=
  run_from_eq row11156Orientation.signs 32 33 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6b6a4b4a5a643a36154bab4a6b6a4a164a643a3614263a163a643804390313260a3988493914390436031a340a084a67493648493746361436043a34140317430 box11156_15_gram41_run0_eq (run_from_eq row11156Orientation.signs 32 1 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6 box11156_15_gram41_run32_eq (box11156_15_gram41_run64_eq))

private def box11156_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram41_run64 0 0 3 6 (75981868752062) false).map Grid.toRows)
private def box11156_15_gram41_left : Option (Grid 12) := box11156_15_gram41_leftRows.map Grid.ofRows
private theorem box11156_15_gram41_left_eq : splitChild? row11156Orientation.signs box11156_15_gram41_run64 0 0 3 6 (75981868752062) false = box11156_15_gram41_left := by decide +kernel

private def box11156_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram41_run64 0 0 3 6 (75981868752062) true).map Grid.toRows)
private def box11156_15_gram41_right : Option (Grid 12) := box11156_15_gram41_rightRows.map Grid.ofRows
private theorem box11156_15_gram41_right_eq : splitChild? row11156Orientation.signs box11156_15_gram41_run64 0 0 3 6 (75981868752062) true = box11156_15_gram41_right := by decide +kernel

private def box11156_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram41_left.bind (run row11156Orientation.signs 32 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4a164a2548493b67342637063a643a243b842b342a3616031326054baa398b4a6b4a5b2a5b6749364a164a25474634263a643a243824361436043a36160313260))).map Grid.toRows)
private def box11156_15_gram42_run0 : Option (Grid 12) := box11156_15_gram42_run0Rows.map Grid.ofRows
private theorem box11156_15_gram42_run0_eq : (box11156_15_gram41_left.bind (run row11156Orientation.signs 32 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4a164a2548493b67342637063a643a243b842b342a3616031326054baa398b4a6b4a5b2a5b6749364a164a25474634263a643a243824361436043a36160313260)) = box11156_15_gram42_run0 := by decide +kernel

private def box11156_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram42_run0.bind (run row11156Orientation.signs 32 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4))).map Grid.toRows)
private def box11156_15_gram42_run32 : Option (Grid 12) := box11156_15_gram42_run32Rows.map Grid.ofRows
private theorem box11156_15_gram42_run32_eq : (box11156_15_gram42_run0.bind (run row11156Orientation.signs 32 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4)) = box11156_15_gram42_run32 := by decide +kernel

private def box11156_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram42_run32.bind (run row11156Orientation.signs 7 0x6053504360b250626532326065ba))).map Grid.toRows)
private def box11156_15_gram42_run64 : Option (Grid 12) := box11156_15_gram42_run64Rows.map Grid.ofRows
private theorem box11156_15_gram42_run64_eq : (box11156_15_gram42_run32.bind (run row11156Orientation.signs 7 0x6053504360b250626532326065ba)) = box11156_15_gram42_run64 := by decide +kernel

private theorem box11156_15_gram42_run : box11156_15_gram41_left.bind (run row11156Orientation.signs 71 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4a164a2548493b67342637063a643a243b842b342a3616031326054baa398b4a6b4a5b2a5b6749364a164a25474634263a643a243824361436043a36160313260) = box11156_15_gram42_run64 :=
  run_from_eq row11156Orientation.signs 32 39 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4a164a2548493b67342637063a643a243b842b342a3616031326054baa398b4a6b4a5b2a5b6749364a164a25474634263a643a243824361436043a36160313260 box11156_15_gram42_run0_eq (run_from_eq row11156Orientation.signs 32 7 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4 box11156_15_gram42_run32_eq (box11156_15_gram42_run64_eq))

def box11156_15_gram42 : Tree 12 := .close 71 0x6053504360b250626532326065ba539832b6b2a5b3a4a254b673954360b25362b342b63265ba54bab4a5b2a5b485b3a45384a254b673b0734263a643a243b342a361326054bab4a6b4a5b2a5b3a4a164a2548493b67342637063a643a243b842b342a3616031326054baa398b4a6b4a5b2a5b6749364a164a25474634263a643a243824361436043a36160313260
private theorem box11156_15_gram42_checked : box11156_15_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram42_run (by decide +kernel)

private def box11156_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram41_right.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b67342638643a243b342326054bab4a6b4a5b2a5a164a2548493b6734263a643a243b342a36160318790326054bab4a6b4a597649364b673746342637063a64361436043))).map Grid.toRows)
private def box11156_15_gram43_run0 : Option (Grid 12) := box11156_15_gram43_run0Rows.map Grid.ofRows
private theorem box11156_15_gram43_run0_eq : (box11156_15_gram41_right.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b67342638643a243b342326054bab4a6b4a5b2a5a164a2548493b6734263a643a243b342a36160318790326054bab4a6b4a597649364b673746342637063a64361436043)) = box11156_15_gram43_run0 := by decide +kernel

private def box11156_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram43_run0.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b6734263))).map Grid.toRows)
private def box11156_15_gram43_run32 : Option (Grid 12) := box11156_15_gram43_run32Rows.map Grid.ofRows
private theorem box11156_15_gram43_run32_eq : (box11156_15_gram43_run0.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b6734263)) = box11156_15_gram43_run32 := by decide +kernel

private def box11156_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram43_run32.bind (run row11156Orientation.signs 9 0x439884b5b4a554bab4a5b48554bab4a5b485))).map Grid.toRows)
private def box11156_15_gram43_run64 : Option (Grid 12) := box11156_15_gram43_run64Rows.map Grid.ofRows
private theorem box11156_15_gram43_run64_eq : (box11156_15_gram43_run32.bind (run row11156Orientation.signs 9 0x439884b5b4a554bab4a5b48554bab4a5b485)) = box11156_15_gram43_run64 := by decide +kernel

private theorem box11156_15_gram43_run : box11156_15_gram41_right.bind (run row11156Orientation.signs 73 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b67342638643a243b342326054bab4a6b4a5b2a5a164a2548493b6734263a643a243b342a36160318790326054bab4a6b4a597649364b673746342637063a64361436043) = box11156_15_gram43_run64 :=
  run_from_eq row11156Orientation.signs 32 41 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b67342638643a243b342326054bab4a6b4a5b2a5a164a2548493b6734263a643a243b342a36160318790326054bab4a6b4a597649364b673746342637063a64361436043 box11156_15_gram43_run0_eq (run_from_eq row11156Orientation.signs 32 9 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b6734263 box11156_15_gram43_run32_eq (box11156_15_gram43_run64_eq))

def box11156_15_gram43 : Tree 12 := .close 73 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a5b48554bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b873b6738763a643a243b342a36154bab4a6b4a5b2a5b67342638643a243b342326054bab4a6b4a5b2a5a164a2548493b6734263a643a243b342a36160318790326054bab4a6b4a597649364b673746342637063a64361436043
private theorem box11156_15_gram43_checked : box11156_15_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram43_run (by decide +kernel)

def box11156_15_gram41 : Tree 12 := .split 65 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5b6a4a25454bab4a6b4a5b6a454bab4a6b4a5b6a4a643a243a36154bab4a554bab4a6b6a4b4a5a643a36154bab4a6b6a4a164a643a3614263a163a643804390313260a3988493914390436031a340a084a67493648493746361436043a34140317430 3 6 (75981868752062) box11156_15_gram42 box11156_15_gram43
private theorem box11156_15_gram41_checked : box11156_15_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram41_run box11156_15_gram41_left_eq box11156_15_gram41_right_eq box11156_15_gram42_checked box11156_15_gram43_checked

private def box11156_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram40_right.bind (run row11156Orientation.signs 32 0x6342324042b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398a0848493746342638043a34032407430b4a59364849354634031))).map Grid.toRows)
private def box11156_15_gram44_run0 : Option (Grid 12) := box11156_15_gram44_run0Rows.map Grid.ofRows
private theorem box11156_15_gram44_run0_eq : (box11156_15_gram40_right.bind (run row11156Orientation.signs 32 0x6342324042b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398a0848493746342638043a34032407430b4a59364849354634031)) = box11156_15_gram44_run0 := by decide +kernel

private def box11156_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram44_run0.bind (run row11156Orientation.signs 5 0x6342324042b7b4a5b2a5))).map Grid.toRows)
private def box11156_15_gram44_run32 : Option (Grid 12) := box11156_15_gram44_run32Rows.map Grid.ofRows
private theorem box11156_15_gram44_run32_eq : (box11156_15_gram44_run0.bind (run row11156Orientation.signs 5 0x6342324042b7b4a5b2a5)) = box11156_15_gram44_run32 := by decide +kernel

private theorem box11156_15_gram44_run : box11156_15_gram40_right.bind (run row11156Orientation.signs 37 0x6342324042b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398a0848493746342638043a34032407430b4a59364849354634031) = box11156_15_gram44_run32 :=
  run_from_eq row11156Orientation.signs 32 5 0x6342324042b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398a0848493746342638043a34032407430b4a59364849354634031 box11156_15_gram44_run0_eq (box11156_15_gram44_run32_eq)

def box11156_15_gram44 : Tree 12 := .close 37 0x6342324042b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398a0848493746342638043a34032407430b4a59364849354634031
private theorem box11156_15_gram44_checked : box11156_15_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram44_run (by decide +kernel)

def box11156_15_gram40 : Tree 12 := .split 9 0xa09890439031b4a593645463706360436031 3 4 (39396067590814) box11156_15_gram41 box11156_15_gram44
private theorem box11156_15_gram40_checked : box11156_15_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram40_run box11156_15_gram40_left_eq box11156_15_gram40_right_eq box11156_15_gram41_checked box11156_15_gram44_checked

private def box11156_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram39_right.bind (run row11156Orientation.signs 2 0x93647163))).map Grid.toRows)
private def box11156_15_gram45_run0 : Option (Grid 12) := box11156_15_gram45_run0Rows.map Grid.ofRows
private theorem box11156_15_gram45_run0_eq : (box11156_15_gram39_right.bind (run row11156Orientation.signs 2 0x93647163)) = box11156_15_gram45_run0 := by decide +kernel

private theorem box11156_15_gram45_run : box11156_15_gram39_right.bind (run row11156Orientation.signs 2 0x93647163) = box11156_15_gram45_run0 :=
  box11156_15_gram45_run0_eq

private def box11156_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram45_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11156_15_gram45_left : Option (Grid 12) := box11156_15_gram45_leftRows.map Grid.ofRows
private theorem box11156_15_gram45_left_eq : splitChild? row11156Orientation.signs box11156_15_gram45_run0 0 0 3 4 (39396067590814) false = box11156_15_gram45_left := by decide +kernel

private def box11156_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram45_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11156_15_gram45_right : Option (Grid 12) := box11156_15_gram45_rightRows.map Grid.ofRows
private theorem box11156_15_gram45_right_eq : splitChild? row11156Orientation.signs box11156_15_gram45_run0 0 0 3 4 (39396067590814) true = box11156_15_gram45_right := by decide +kernel

private def box11156_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram45_left.bind (run row11156Orientation.signs 9 0xa398a364a098a67493647463904390417431))).map Grid.toRows)
private def box11156_15_gram46_run0 : Option (Grid 12) := box11156_15_gram46_run0Rows.map Grid.ofRows
private theorem box11156_15_gram46_run0_eq : (box11156_15_gram45_left.bind (run row11156Orientation.signs 9 0xa398a364a098a67493647463904390417431)) = box11156_15_gram46_run0 := by decide +kernel

private theorem box11156_15_gram46_run : box11156_15_gram45_left.bind (run row11156Orientation.signs 9 0xa398a364a098a67493647463904390417431) = box11156_15_gram46_run0 :=
  box11156_15_gram46_run0_eq

private def box11156_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram46_run0 0 0 3 6 (86227534707276) false).map Grid.toRows)
private def box11156_15_gram46_left : Option (Grid 12) := box11156_15_gram46_leftRows.map Grid.ofRows
private theorem box11156_15_gram46_left_eq : splitChild? row11156Orientation.signs box11156_15_gram46_run0 0 0 3 6 (86227534707276) false = box11156_15_gram46_left := by decide +kernel

private def box11156_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram46_run0 0 0 3 6 (86227534707276) true).map Grid.toRows)
private def box11156_15_gram46_right : Option (Grid 12) := box11156_15_gram46_rightRows.map Grid.ofRows
private theorem box11156_15_gram46_right_eq : splitChild? row11156Orientation.signs box11156_15_gram46_run0 0 0 3 6 (86227534707276) true = box11156_15_gram46_right := by decide +kernel

private def box11156_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram46_left.bind (run row11156Orientation.signs 9 0xa384a1648493a6436031b4a5936454636143))).map Grid.toRows)
private def box11156_15_gram47_run0 : Option (Grid 12) := box11156_15_gram47_run0Rows.map Grid.ofRows
private theorem box11156_15_gram47_run0_eq : (box11156_15_gram46_left.bind (run row11156Orientation.signs 9 0xa384a1648493a6436031b4a5936454636143)) = box11156_15_gram47_run0 := by decide +kernel

private theorem box11156_15_gram47_run : box11156_15_gram46_left.bind (run row11156Orientation.signs 9 0xa384a1648493a6436031b4a5936454636143) = box11156_15_gram47_run0 :=
  box11156_15_gram47_run0_eq

private def box11156_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram47_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11156_15_gram47_left : Option (Grid 12) := box11156_15_gram47_leftRows.map Grid.ofRows
private theorem box11156_15_gram47_left_eq : splitChild? row11156Orientation.signs box11156_15_gram47_run0 0 0 3 4 (34636219772208) false = box11156_15_gram47_left := by decide +kernel

private def box11156_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram47_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11156_15_gram47_right : Option (Grid 12) := box11156_15_gram47_rightRows.map Grid.ofRows
private theorem box11156_15_gram47_right_eq : splitChild? row11156Orientation.signs box11156_15_gram47_run0 0 0 3 4 (34636219772208) true = box11156_15_gram47_right := by decide +kernel

private def box11156_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram47_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263a6438643a243b84265212170326051a4a384a1648493726342637063a6438243a3617261603132603240a3849364849374635163a64365438143614360434031))).map Grid.toRows)
private def box11156_15_gram48_run0 : Option (Grid 12) := box11156_15_gram48_run0Rows.map Grid.ofRows
private theorem box11156_15_gram48_run0_eq : (box11156_15_gram47_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263a6438643a243b84265212170326051a4a384a1648493726342637063a6438243a3617261603132603240a3849364849374635163a64365438143614360434031)) = box11156_15_gram48_run0 := by decide +kernel

private def box11156_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram48_run0.bind (run row11156Orientation.signs 16 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263))).map Grid.toRows)
private def box11156_15_gram48_run32 : Option (Grid 12) := box11156_15_gram48_run32Rows.map Grid.ofRows
private theorem box11156_15_gram48_run32_eq : (box11156_15_gram48_run0.bind (run row11156Orientation.signs 16 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263)) = box11156_15_gram48_run32 := by decide +kernel

private theorem box11156_15_gram48_run : box11156_15_gram47_left.bind (run row11156Orientation.signs 48 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263a6438643a243b84265212170326051a4a384a1648493726342637063a6438243a3617261603132603240a3849364849374635163a64365438143614360434031) = box11156_15_gram48_run32 :=
  run_from_eq row11156Orientation.signs 32 16 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263a6438643a243b84265212170326051a4a384a1648493726342637063a6438243a3617261603132603240a3849364849374635163a64365438143614360434031 box11156_15_gram48_run0_eq (box11156_15_gram48_run32_eq)

def box11156_15_gram48 : Tree 12 := .close 48 0x42b7b476b4a5b2a5b68565a4a2546521217054ba5186b476b68551a4a1647263a6438643a243b84265212170326051a4a384a1648493726342637063a6438243a3617261603132603240a3849364849374635163a64365438143614360434031
private theorem box11156_15_gram48_checked : box11156_15_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram48_run (by decide +kernel)

private def box11156_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram47_right.bind (run row11156Orientation.signs 32 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054bab4a6b1a6b4a5b2a5b3a4a384a2548493b67372634263a643a243b3427261324054bab4a6b4a5a384b674936484937463546371637063a64361436043a3414031))).map Grid.toRows)
private def box11156_15_gram49_run0 : Option (Grid 12) := box11156_15_gram49_run0Rows.map Grid.ofRows
private theorem box11156_15_gram49_run0_eq : (box11156_15_gram47_right.bind (run row11156Orientation.signs 32 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054bab4a6b1a6b4a5b2a5b3a4a384a2548493b67372634263a643a243b3427261324054bab4a6b4a5a384b674936484937463546371637063a64361436043a3414031)) = box11156_15_gram49_run0 := by decide +kernel

private def box11156_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram49_run0.bind (run row11156Orientation.signs 14 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054ba))).map Grid.toRows)
private def box11156_15_gram49_run32 : Option (Grid 12) := box11156_15_gram49_run32Rows.map Grid.ofRows
private theorem box11156_15_gram49_run32_eq : (box11156_15_gram49_run0.bind (run row11156Orientation.signs 14 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054ba)) = box11156_15_gram49_run32 := by decide +kernel

private theorem box11156_15_gram49_run : box11156_15_gram47_right.bind (run row11156Orientation.signs 46 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054bab4a6b1a6b4a5b2a5b3a4a384a2548493b67372634263a643a243b3427261324054bab4a6b4a5a384b674936484937463546371637063a64361436043a3414031) = box11156_15_gram49_run32 :=
  run_from_eq row11156Orientation.signs 32 14 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054bab4a6b1a6b4a5b2a5b3a4a384a2548493b67372634263a643a243b3427261324054bab4a6b4a5a384b674936484937463546371637063a64361436043a3414031 box11156_15_gram49_run0_eq (box11156_15_gram49_run32_eq)

def box11156_15_gram49 : Tree 12 := .close 46 0x21b7b176b2a5a25472634263a243b142b632b432b1322170324054bab4a6b1a6b4a5b2a5b3a4a384a2548493b67372634263a643a243b3427261324054bab4a6b4a5a384b674936484937463546371637063a64361436043a3414031
private theorem box11156_15_gram49_checked : box11156_15_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram49_run (by decide +kernel)

def box11156_15_gram47 : Tree 12 := .split 9 0xa384a1648493a6436031b4a5936454636143 3 4 (34636219772208) box11156_15_gram48 box11156_15_gram49
private theorem box11156_15_gram47_checked : box11156_15_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram47_run box11156_15_gram47_left_eq box11156_15_gram47_right_eq box11156_15_gram48_checked box11156_15_gram49_checked

private def box11156_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram46_right.bind (run row11156Orientation.signs 5 0x8493b4a5936474635463))).map Grid.toRows)
private def box11156_15_gram50_run0 : Option (Grid 12) := box11156_15_gram50_run0Rows.map Grid.ofRows
private theorem box11156_15_gram50_run0_eq : (box11156_15_gram46_right.bind (run row11156Orientation.signs 5 0x8493b4a5936474635463)) = box11156_15_gram50_run0 := by decide +kernel

private theorem box11156_15_gram50_run : box11156_15_gram46_right.bind (run row11156Orientation.signs 5 0x8493b4a5936474635463) = box11156_15_gram50_run0 :=
  box11156_15_gram50_run0_eq

private def box11156_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram50_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11156_15_gram50_left : Option (Grid 12) := box11156_15_gram50_leftRows.map Grid.ofRows
private theorem box11156_15_gram50_left_eq : splitChild? row11156Orientation.signs box11156_15_gram50_run0 0 0 3 4 (34636219772208) false = box11156_15_gram50_left := by decide +kernel

private def box11156_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram50_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11156_15_gram50_right : Option (Grid 12) := box11156_15_gram50_rightRows.map Grid.ofRows
private theorem box11156_15_gram50_right_eq : splitChild? row11156Orientation.signs box11156_15_gram50_run0 0 0 3 4 (34636219772208) true = box11156_15_gram50_right := by decide +kernel

private def box11156_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram50_left.bind (run row11156Orientation.signs 32 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b34232604276a384849372637063b6715361726132616031a3403240b1a651a4a084b674b17487649364a164849374637163a64386436543914361436043a3414031))).map Grid.toRows)
private def box11156_15_gram51_run0 : Option (Grid 12) := box11156_15_gram51_run0Rows.map Grid.ofRows
private theorem box11156_15_gram51_run0_eq : (box11156_15_gram50_left.bind (run row11156Orientation.signs 32 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b34232604276a384849372637063b6715361726132616031a3403240b1a651a4a084b674b17487649364a164849374637163a64386436543914361436043a3414031)) = box11156_15_gram51_run0 := by decide +kernel

private def box11156_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram51_run0.bind (run row11156Orientation.signs 32 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b342))).map Grid.toRows)
private def box11156_15_gram51_run32 : Option (Grid 12) := box11156_15_gram51_run32Rows.map Grid.ofRows
private theorem box11156_15_gram51_run32_eq : (box11156_15_gram51_run0.bind (run row11156Orientation.signs 32 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b342)) = box11156_15_gram51_run32 := by decide +kernel

private def box11156_15_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram51_run32.bind (run row11156Orientation.signs 26 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384))).map Grid.toRows)
private def box11156_15_gram51_run64 : Option (Grid 12) := box11156_15_gram51_run64Rows.map Grid.ofRows
private theorem box11156_15_gram51_run64_eq : (box11156_15_gram51_run32.bind (run row11156Orientation.signs 26 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384)) = box11156_15_gram51_run64 := by decide +kernel

private theorem box11156_15_gram51_run : box11156_15_gram50_left.bind (run row11156Orientation.signs 90 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b34232604276a384849372637063b6715361726132616031a3403240b1a651a4a084b674b17487649364a164849374637163a64386436543914361436043a3414031) = box11156_15_gram51_run64 :=
  run_from_eq row11156Orientation.signs 32 58 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b34232604276a384849372637063b6715361726132616031a3403240b1a651a4a084b674b17487649364a164849374637163a64386436543914361436043a3414031 box11156_15_gram51_run0_eq (run_from_eq row11156Orientation.signs 32 26 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b342 box11156_15_gram51_run32_eq (box11156_15_gram51_run64_eq))

def box11156_15_gram51 : Tree 12 := .close 90 0x915454b351b3958354839543b472b172b3425342b142514272b1324054ba42b7b1a6b476b376b176b4a5b2a5b68565a4b1a45384b674b854a254a1545143652154ba53865186b476b4a5b685b873b3426521217054bab4a65186b2a5b68551a4a164a254b87387637263a6438643a2438143b34232604276a384849372637063b6715361726132616031a3403240b1a651a4a084b674b17487649364a164849374637163a64386436543914361436043a3414031
private theorem box11156_15_gram51_checked : box11156_15_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram51_run (by decide +kernel)

private def box11156_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram50_right.bind (run row11156Orientation.signs 32 0x32b7b2a5b3a4a25472634263a243b342324054bab476b2a5b685a384a2548493b873876342638643a243b34272613240b4a5936484935463874365436143a3414031))).map Grid.toRows)
private def box11156_15_gram52_run0 : Option (Grid 12) := box11156_15_gram52_run0Rows.map Grid.ofRows
private theorem box11156_15_gram52_run0_eq : (box11156_15_gram50_right.bind (run row11156Orientation.signs 32 0x32b7b2a5b3a4a25472634263a243b342324054bab476b2a5b685a384a2548493b873876342638643a243b34272613240b4a5936484935463874365436143a3414031)) = box11156_15_gram52_run0 := by decide +kernel

private def box11156_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram52_run0.bind (run row11156Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box11156_15_gram52_run32 : Option (Grid 12) := box11156_15_gram52_run32Rows.map Grid.ofRows
private theorem box11156_15_gram52_run32_eq : (box11156_15_gram52_run0.bind (run row11156Orientation.signs 1 0x32b7)) = box11156_15_gram52_run32 := by decide +kernel

private theorem box11156_15_gram52_run : box11156_15_gram50_right.bind (run row11156Orientation.signs 33 0x32b7b2a5b3a4a25472634263a243b342324054bab476b2a5b685a384a2548493b873876342638643a243b34272613240b4a5936484935463874365436143a3414031) = box11156_15_gram52_run32 :=
  run_from_eq row11156Orientation.signs 32 1 0x32b7b2a5b3a4a25472634263a243b342324054bab476b2a5b685a384a2548493b873876342638643a243b34272613240b4a5936484935463874365436143a3414031 box11156_15_gram52_run0_eq (box11156_15_gram52_run32_eq)

def box11156_15_gram52 : Tree 12 := .close 33 0x32b7b2a5b3a4a25472634263a243b342324054bab476b2a5b685a384a2548493b873876342638643a243b34272613240b4a5936484935463874365436143a3414031
private theorem box11156_15_gram52_checked : box11156_15_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram52_run (by decide +kernel)

def box11156_15_gram50 : Tree 12 := .split 5 0x8493b4a5936474635463 3 4 (34636219772208) box11156_15_gram51 box11156_15_gram52
private theorem box11156_15_gram50_checked : box11156_15_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram50_run box11156_15_gram50_left_eq box11156_15_gram50_right_eq box11156_15_gram51_checked box11156_15_gram52_checked

def box11156_15_gram46 : Tree 12 := .split 9 0xa398a364a098a67493647463904390417431 3 6 (86227534707276) box11156_15_gram47 box11156_15_gram50
private theorem box11156_15_gram46_checked : box11156_15_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram46_run box11156_15_gram46_left_eq box11156_15_gram46_right_eq box11156_15_gram47_checked box11156_15_gram50_checked

private def box11156_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram45_right.bind (run row11156Orientation.signs 32 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073b342b042b032b2a5a643a2438043b342a341a140a398a0849764a25484937463726342639043a34032407430a098b4a593645463706361439043604390414031))).map Grid.toRows)
private def box11156_15_gram53_run0 : Option (Grid 12) := box11156_15_gram53_run0Rows.map Grid.ofRows
private theorem box11156_15_gram53_run0_eq : (box11156_15_gram45_right.bind (run row11156Orientation.signs 32 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073b342b042b032b2a5a643a2438043b342a341a140a398a0849764a25484937463726342639043a34032407430a098b4a593645463706361439043604390414031)) = box11156_15_gram53_run0 := by decide +kernel

private def box11156_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram53_run0.bind (run row11156Orientation.signs 19 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073))).map Grid.toRows)
private def box11156_15_gram53_run32 : Option (Grid 12) := box11156_15_gram53_run32Rows.map Grid.ofRows
private theorem box11156_15_gram53_run32_eq : (box11156_15_gram53_run0.bind (run row11156Orientation.signs 19 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073)) = box11156_15_gram53_run32 := by decide +kernel

private theorem box11156_15_gram53_run : box11156_15_gram45_right.bind (run row11156Orientation.signs 51 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073b342b042b032b2a5a643a2438043b342a341a140a398a0849764a25484937463726342639043a34032407430a098b4a593645463706361439043604390414031) = box11156_15_gram53_run32 :=
  run_from_eq row11156Orientation.signs 32 19 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073b342b042b032b2a5a643a2438043b342a341a140a398a0849764a25484937463726342639043a34032407430a098b4a593645463706361439043604390414031 box11156_15_gram53_run0_eq (box11156_15_gram53_run32_eq)

def box11156_15_gram53 : Tree 12 := .close 51 0x617371b2b142b1323240214042b7b4a5b2a5a254b480b14054bab097b980b480b840b9a6b073b342b042b032b2a5a643a2438043b342a341a140a398a0849764a25484937463726342639043a34032407430a098b4a593645463706361439043604390414031
private theorem box11156_15_gram53_checked : box11156_15_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram53_run (by decide +kernel)

def box11156_15_gram45 : Tree 12 := .split 2 0x93647163 3 4 (39396067590814) box11156_15_gram46 box11156_15_gram53
private theorem box11156_15_gram45_checked : box11156_15_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram45_run box11156_15_gram45_left_eq box11156_15_gram45_right_eq box11156_15_gram46_checked box11156_15_gram53_checked

def box11156_15_gram39 : Tree 12 := .split 1 0x4031 3 6 (81104701729669) box11156_15_gram40 box11156_15_gram45
private theorem box11156_15_gram39_checked : box11156_15_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram39_run box11156_15_gram39_left_eq box11156_15_gram39_right_eq box11156_15_gram40_checked box11156_15_gram45_checked

private def box11156_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram38_right.bind (run row11156Orientation.signs 5 0x74307063604390414031))).map Grid.toRows)
private def box11156_15_gram54_run0 : Option (Grid 12) := box11156_15_gram54_run0Rows.map Grid.ofRows
private theorem box11156_15_gram54_run0_eq : (box11156_15_gram38_right.bind (run row11156Orientation.signs 5 0x74307063604390414031)) = box11156_15_gram54_run0 := by decide +kernel

private theorem box11156_15_gram54_run : box11156_15_gram38_right.bind (run row11156Orientation.signs 5 0x74307063604390414031) = box11156_15_gram54_run0 :=
  box11156_15_gram54_run0_eq

private def box11156_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram54_run0 0 0 3 6 (81104701729669) false).map Grid.toRows)
private def box11156_15_gram54_left : Option (Grid 12) := box11156_15_gram54_leftRows.map Grid.ofRows
private theorem box11156_15_gram54_left_eq : splitChild? row11156Orientation.signs box11156_15_gram54_run0 0 0 3 6 (81104701729669) false = box11156_15_gram54_left := by decide +kernel

private def box11156_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram54_run0 0 0 3 6 (81104701729669) true).map Grid.toRows)
private def box11156_15_gram54_right : Option (Grid 12) := box11156_15_gram54_rightRows.map Grid.ofRows
private theorem box11156_15_gram54_right_eq : splitChild? row11156Orientation.signs box11156_15_gram54_run0 0 0 3 6 (81104701729669) true = box11156_15_gram54_right := by decide +kernel

private def box11156_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram54_left.bind (run row11156Orientation.signs 9 0xa398a340a098804384939043b4a593645463))).map Grid.toRows)
private def box11156_15_gram55_run0 : Option (Grid 12) := box11156_15_gram55_run0Rows.map Grid.ofRows
private theorem box11156_15_gram55_run0_eq : (box11156_15_gram54_left.bind (run row11156Orientation.signs 9 0xa398a340a098804384939043b4a593645463)) = box11156_15_gram55_run0 := by decide +kernel

private theorem box11156_15_gram55_run : box11156_15_gram54_left.bind (run row11156Orientation.signs 9 0xa398a340a098804384939043b4a593645463) = box11156_15_gram55_run0 :=
  box11156_15_gram55_run0_eq

private def box11156_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram55_run0 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11156_15_gram55_left : Option (Grid 12) := box11156_15_gram55_leftRows.map Grid.ofRows
private theorem box11156_15_gram55_left_eq : splitChild? row11156Orientation.signs box11156_15_gram55_run0 0 0 3 4 (58435458865239) false = box11156_15_gram55_left := by decide +kernel

private def box11156_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram55_run0 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11156_15_gram55_right : Option (Grid 12) := box11156_15_gram55_rightRows.map Grid.ofRows
private theorem box11156_15_gram55_right_eq : splitChild? row11156Orientation.signs box11156_15_gram55_run0 0 0 3 4 (58435458865239) true = box11156_15_gram55_right := by decide +kernel

private def box11156_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram55_left.bind (run row11156Orientation.signs 23 0x74b2b472b480b2a542a5a254849372634263a2438043b0423240a3989364b073746370636043b342a34140313240))).map Grid.toRows)
private def box11156_15_gram56_run0 : Option (Grid 12) := box11156_15_gram56_run0Rows.map Grid.ofRows
private theorem box11156_15_gram56_run0_eq : (box11156_15_gram55_left.bind (run row11156Orientation.signs 23 0x74b2b472b480b2a542a5a254849372634263a2438043b0423240a3989364b073746370636043b342a34140313240)) = box11156_15_gram56_run0 := by decide +kernel

private theorem box11156_15_gram56_run : box11156_15_gram55_left.bind (run row11156Orientation.signs 23 0x74b2b472b480b2a542a5a254849372634263a2438043b0423240a3989364b073746370636043b342a34140313240) = box11156_15_gram56_run0 :=
  box11156_15_gram56_run0_eq

def box11156_15_gram56 : Tree 12 := .close 23 0x74b2b472b480b2a542a5a254849372634263a2438043b0423240a3989364b073746370636043b342a34140313240
private theorem box11156_15_gram56_checked : box11156_15_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram56_run (by decide +kernel)

private def box11156_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram55_right.bind (run row11156Orientation.signs 21 0xb372b34232b7b2a5a25472634263a243b3423240a398b4a5b2a59364a25454634263a243a34140313240))).map Grid.toRows)
private def box11156_15_gram57_run0 : Option (Grid 12) := box11156_15_gram57_run0Rows.map Grid.ofRows
private theorem box11156_15_gram57_run0_eq : (box11156_15_gram55_right.bind (run row11156Orientation.signs 21 0xb372b34232b7b2a5a25472634263a243b3423240a398b4a5b2a59364a25454634263a243a34140313240)) = box11156_15_gram57_run0 := by decide +kernel

private theorem box11156_15_gram57_run : box11156_15_gram55_right.bind (run row11156Orientation.signs 21 0xb372b34232b7b2a5a25472634263a243b3423240a398b4a5b2a59364a25454634263a243a34140313240) = box11156_15_gram57_run0 :=
  box11156_15_gram57_run0_eq

def box11156_15_gram57 : Tree 12 := .close 21 0xb372b34232b7b2a5a25472634263a243b3423240a398b4a5b2a59364a25454634263a243a34140313240
private theorem box11156_15_gram57_checked : box11156_15_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram57_run (by decide +kernel)

def box11156_15_gram55 : Tree 12 := .split 9 0xa398a340a098804384939043b4a593645463 3 4 (58435458865239) box11156_15_gram56 box11156_15_gram57
private theorem box11156_15_gram55_checked : box11156_15_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram55_run box11156_15_gram55_left_eq box11156_15_gram55_right_eq box11156_15_gram56_checked box11156_15_gram57_checked

private def box11156_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram54_right.bind (run row11156Orientation.signs 5 0xa34242633240b4a55463))).map Grid.toRows)
private def box11156_15_gram58_run0 : Option (Grid 12) := box11156_15_gram58_run0Rows.map Grid.ofRows
private theorem box11156_15_gram58_run0_eq : (box11156_15_gram54_right.bind (run row11156Orientation.signs 5 0xa34242633240b4a55463)) = box11156_15_gram58_run0 := by decide +kernel

private theorem box11156_15_gram58_run : box11156_15_gram54_right.bind (run row11156Orientation.signs 5 0xa34242633240b4a55463) = box11156_15_gram58_run0 :=
  box11156_15_gram58_run0_eq

private def box11156_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram58_run0 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11156_15_gram58_left : Option (Grid 12) := box11156_15_gram58_leftRows.map Grid.ofRows
private theorem box11156_15_gram58_left_eq : splitChild? row11156Orientation.signs box11156_15_gram58_run0 0 0 3 4 (58435458865239) false = box11156_15_gram58_left := by decide +kernel

private def box11156_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram58_run0 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11156_15_gram58_right : Option (Grid 12) := box11156_15_gram58_rightRows.map Grid.ofRows
private theorem box11156_15_gram58_right_eq : splitChild? row11156Orientation.signs box11156_15_gram58_run0 0 0 3 4 (58435458865239) true = box11156_15_gram58_right := by decide +kernel

private def box11156_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram58_left.bind (run row11156Orientation.signs 17 0x43624231213032b7b2a5a25472634263a243b3423240a39893644263a34140313240))).map Grid.toRows)
private def box11156_15_gram59_run0 : Option (Grid 12) := box11156_15_gram59_run0Rows.map Grid.ofRows
private theorem box11156_15_gram59_run0_eq : (box11156_15_gram58_left.bind (run row11156Orientation.signs 17 0x43624231213032b7b2a5a25472634263a243b3423240a39893644263a34140313240)) = box11156_15_gram59_run0 := by decide +kernel

private theorem box11156_15_gram59_run : box11156_15_gram58_left.bind (run row11156Orientation.signs 17 0x43624231213032b7b2a5a25472634263a243b3423240a39893644263a34140313240) = box11156_15_gram59_run0 :=
  box11156_15_gram59_run0_eq

def box11156_15_gram59 : Tree 12 := .close 17 0x43624231213032b7b2a5a25472634263a243b3423240a39893644263a34140313240
private theorem box11156_15_gram59_checked : box11156_15_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram59_run (by decide +kernel)

private def box11156_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram58_right.bind (run row11156Orientation.signs 14 0x32b7b2a5a25472634263a243b342a3413240a398b4a5936454634031))).map Grid.toRows)
private def box11156_15_gram60_run0 : Option (Grid 12) := box11156_15_gram60_run0Rows.map Grid.ofRows
private theorem box11156_15_gram60_run0_eq : (box11156_15_gram58_right.bind (run row11156Orientation.signs 14 0x32b7b2a5a25472634263a243b342a3413240a398b4a5936454634031)) = box11156_15_gram60_run0 := by decide +kernel

private theorem box11156_15_gram60_run : box11156_15_gram58_right.bind (run row11156Orientation.signs 14 0x32b7b2a5a25472634263a243b342a3413240a398b4a5936454634031) = box11156_15_gram60_run0 :=
  box11156_15_gram60_run0_eq

def box11156_15_gram60 : Tree 12 := .close 14 0x32b7b2a5a25472634263a243b342a3413240a398b4a5936454634031
private theorem box11156_15_gram60_checked : box11156_15_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram60_run (by decide +kernel)

def box11156_15_gram58 : Tree 12 := .split 5 0xa34242633240b4a55463 3 4 (58435458865239) box11156_15_gram59 box11156_15_gram60
private theorem box11156_15_gram58_checked : box11156_15_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram58_run box11156_15_gram58_left_eq box11156_15_gram58_right_eq box11156_15_gram59_checked box11156_15_gram60_checked

def box11156_15_gram54 : Tree 12 := .split 5 0x74307063604390414031 3 6 (81104701729669) box11156_15_gram55 box11156_15_gram58
private theorem box11156_15_gram54_checked : box11156_15_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram54_run box11156_15_gram54_left_eq box11156_15_gram54_right_eq box11156_15_gram55_checked box11156_15_gram58_checked

def box11156_15_gram38 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11156_15_gram39 box11156_15_gram54
theorem box11156_15_gram38_checked : box11156_15_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram38_run box11156_15_gram38_left_eq box11156_15_gram38_right_eq box11156_15_gram39_checked box11156_15_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
