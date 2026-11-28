module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

/-! # Gram checks for row 11156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_11_gram21_run : box11156_11_gram20_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram20_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram20_left

private def box11156_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram20_left 0 0 3 6 (91134809365039) false).map Grid.toRows)
private def box11156_11_gram21_left : Option (Grid 12) := box11156_11_gram21_leftRows.map Grid.ofRows
private theorem box11156_11_gram21_left_eq : splitChild? row11156Orientation.signs box11156_11_gram20_left 0 0 3 6 (91134809365039) false = box11156_11_gram21_left := by decide +kernel

private def box11156_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram20_left 0 0 3 6 (91134809365039) true).map Grid.toRows)
private def box11156_11_gram21_right : Option (Grid 12) := box11156_11_gram21_rightRows.map Grid.ofRows
private theorem box11156_11_gram21_right_eq : splitChild? row11156Orientation.signs box11156_11_gram20_left 0 0 3 6 (91134809365039) true = box11156_11_gram21_right := by decide +kernel

private theorem box11156_11_gram22_run : box11156_11_gram21_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram21_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram21_left

private def box11156_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram21_left 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11156_11_gram22_left : Option (Grid 12) := box11156_11_gram22_leftRows.map Grid.ofRows
private theorem box11156_11_gram22_left_eq : splitChild? row11156Orientation.signs box11156_11_gram21_left 0 0 3 4 (45157779368258) false = box11156_11_gram22_left := by decide +kernel

private def box11156_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram21_left 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11156_11_gram22_right : Option (Grid 12) := box11156_11_gram22_rightRows.map Grid.ofRows
private theorem box11156_11_gram22_right_eq : splitChild? row11156Orientation.signs box11156_11_gram21_left 0 0 3 4 (45157779368258) true = box11156_11_gram22_right := by decide +kernel

private def box11156_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031))).map Grid.toRows)
private def box11156_11_gram23_run0 : Option (Grid 12) := box11156_11_gram23_run0Rows.map Grid.ofRows
private theorem box11156_11_gram23_run0_eq : (box11156_11_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031)) = box11156_11_gram23_run0 := by decide +kernel

private theorem box11156_11_gram23_run : box11156_11_gram22_left.bind (run row11156Orientation.signs 6 0xa09890439364a34190414031) = box11156_11_gram23_run0 :=
  box11156_11_gram23_run0_eq

private def box11156_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram23_run0 0 0 3 6 (80195002871715) false).map Grid.toRows)
private def box11156_11_gram23_left : Option (Grid 12) := box11156_11_gram23_leftRows.map Grid.ofRows
private theorem box11156_11_gram23_left_eq : splitChild? row11156Orientation.signs box11156_11_gram23_run0 0 0 3 6 (80195002871715) false = box11156_11_gram23_left := by decide +kernel

private def box11156_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram23_run0 0 0 3 6 (80195002871715) true).map Grid.toRows)
private def box11156_11_gram23_right : Option (Grid 12) := box11156_11_gram23_rightRows.map Grid.ofRows
private theorem box11156_11_gram23_right_eq : splitChild? row11156Orientation.signs box11156_11_gram23_run0 0 0 3 6 (80195002871715) true = box11156_11_gram23_right := by decide +kernel

private def box11156_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram23_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354bab4a5a36154bab4a6b6a48163a643a36186a9b4a5a163a643a36154bab4a6b6a4a163a643a632a2433260a3986031a3406194a08484939143b4a5936454636043))).map Grid.toRows)
private def box11156_11_gram24_run0 : Option (Grid 12) := box11156_11_gram24_run0Rows.map Grid.ofRows
private theorem box11156_11_gram24_run0_eq : (box11156_11_gram23_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354bab4a5a36154bab4a6b6a48163a643a36186a9b4a5a163a643a36154bab4a6b6a4a163a643a632a2433260a3986031a3406194a08484939143b4a5936454636043)) = box11156_11_gram24_run0 := by decide +kernel

private def box11156_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram24_run0.bind (run row11156Orientation.signs 22 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354ba))).map Grid.toRows)
private def box11156_11_gram24_run32 : Option (Grid 12) := box11156_11_gram24_run32Rows.map Grid.ofRows
private theorem box11156_11_gram24_run32_eq : (box11156_11_gram24_run0.bind (run row11156Orientation.signs 22 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354ba)) = box11156_11_gram24_run32 := by decide +kernel

private theorem box11156_11_gram24_run : box11156_11_gram23_left.bind (run row11156Orientation.signs 54 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354bab4a5a36154bab4a6b6a48163a643a36186a9b4a5a163a643a36154bab4a6b6a4a163a643a632a2433260a3986031a3406194a08484939143b4a5936454636043) = box11156_11_gram24_run32 :=
  run_from_eq row11156Orientation.signs 32 22 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354bab4a5a36154bab4a6b6a48163a643a36186a9b4a5a163a643a36154bab4a6b6a4a163a643a632a2433260a3986031a3406194a08484939143b4a5936454636043 box11156_11_gram24_run0_eq (box11156_11_gram24_run32_eq)

private def box11156_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram24_run32 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11156_11_gram24_left : Option (Grid 12) := box11156_11_gram24_leftRows.map Grid.ofRows
private theorem box11156_11_gram24_left_eq : splitChild? row11156Orientation.signs box11156_11_gram24_run32 0 0 3 4 (35326874886678) false = box11156_11_gram24_left := by decide +kernel

private def box11156_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram24_run32 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11156_11_gram24_right : Option (Grid 12) := box11156_11_gram24_rightRows.map Grid.ofRows
private theorem box11156_11_gram24_right_eq : splitChild? row11156Orientation.signs box11156_11_gram24_run32 0 0 3 4 (35326874886678) true = box11156_11_gram24_right := by decide +kernel

private def box11156_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram24_left.bind (run row11156Orientation.signs 32 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a2634263a163a6435143a0435062b342b6328761a3616031326065ba54ba86a9a398b4a6b4a5b2a5b6a4b3a49364a164a254a26342637163a6438143614360434031))).map Grid.toRows)
private def box11156_11_gram25_run0 : Option (Grid 12) := box11156_11_gram25_run0Rows.map Grid.ofRows
private theorem box11156_11_gram25_run0_eq : (box11156_11_gram24_left.bind (run row11156Orientation.signs 32 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a2634263a163a6435143a0435062b342b6328761a3616031326065ba54ba86a9a398b4a6b4a5b2a5b6a4b3a49364a164a254a26342637163a6438143614360434031)) = box11156_11_gram25_run0 := by decide +kernel

private def box11156_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram25_run0.bind (run row11156Orientation.signs 21 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a263))).map Grid.toRows)
private def box11156_11_gram25_run32 : Option (Grid 12) := box11156_11_gram25_run32Rows.map Grid.ofRows
private theorem box11156_11_gram25_run32_eq : (box11156_11_gram25_run0.bind (run row11156Orientation.signs 21 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a263)) = box11156_11_gram25_run32 := by decide +kernel

private theorem box11156_11_gram25_run : box11156_11_gram24_left.bind (run row11156Orientation.signs 53 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a2634263a163a6435143a0435062b342b6328761a3616031326065ba54ba86a9a398b4a6b4a5b2a5b6a4b3a49364a164a254a26342637163a6438143614360434031) = box11156_11_gram25_run32 :=
  run_from_eq row11156Orientation.signs 32 21 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a2634263a163a6435143a0435062b342b6328761a3616031326065ba54ba86a9a398b4a6b4a5b2a5b6a4b3a49364a164a254a26342637163a6438143614360434031 box11156_11_gram25_run0_eq (box11156_11_gram25_run32_eq)

def box11156_11_gram25 : Tree 12 := .close 53 0x65215140213065ba54ba32b6b4a5b2a540a5b485b3a451a450a4a2548493b483b873b67387638463a2634263a163a6435143a0435062b342b6328761a3616031326065ba54ba86a9a398b4a6b4a5b2a5b6a4b3a49364a164a254a26342637163a6438143614360434031
private theorem box11156_11_gram25_checked : box11156_11_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram25_run (by decide +kernel)

private def box11156_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram24_right.bind (run row11156Orientation.signs 26 0xba6565a4b673a643b342b632653253403240652054baa398b4a6b4a5b2a542a5b6a4b3a450a49364a254a263a643a043a3414031))).map Grid.toRows)
private def box11156_11_gram26_run0 : Option (Grid 12) := box11156_11_gram26_run0Rows.map Grid.ofRows
private theorem box11156_11_gram26_run0_eq : (box11156_11_gram24_right.bind (run row11156Orientation.signs 26 0xba6565a4b673a643b342b632653253403240652054baa398b4a6b4a5b2a542a5b6a4b3a450a49364a254a263a643a043a3414031)) = box11156_11_gram26_run0 := by decide +kernel

private theorem box11156_11_gram26_run : box11156_11_gram24_right.bind (run row11156Orientation.signs 26 0xba6565a4b673a643b342b632653253403240652054baa398b4a6b4a5b2a542a5b6a4b3a450a49364a254a263a643a043a3414031) = box11156_11_gram26_run0 :=
  box11156_11_gram26_run0_eq

def box11156_11_gram26 : Tree 12 := .close 26 0xba6565a4b673a643b342b632653253403240652054baa398b4a6b4a5b2a542a5b6a4b3a450a49364a254a263a643a043a3414031
private theorem box11156_11_gram26_checked : box11156_11_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram26_run (by decide +kernel)

def box11156_11_gram24 : Tree 12 := .split 54 0x54bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673b34254bab4a6b4a5b2a5b6a4a254a263a64354bab4a5a36154bab4a6b6a48163a643a36186a9b4a5a163a643a36154bab4a6b6a4a163a643a632a2433260a3986031a3406194a08484939143b4a5936454636043 3 4 (35326874886678) box11156_11_gram25 box11156_11_gram26
private theorem box11156_11_gram24_checked : box11156_11_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram24_run box11156_11_gram24_left_eq box11156_11_gram24_right_eq box11156_11_gram25_checked box11156_11_gram26_checked

private def box11156_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram23_right.bind (run row11156Orientation.signs 8 0xa0848493b4a593645463706360436031))).map Grid.toRows)
private def box11156_11_gram27_run0 : Option (Grid 12) := box11156_11_gram27_run0Rows.map Grid.ofRows
private theorem box11156_11_gram27_run0_eq : (box11156_11_gram23_right.bind (run row11156Orientation.signs 8 0xa0848493b4a593645463706360436031)) = box11156_11_gram27_run0 := by decide +kernel

private theorem box11156_11_gram27_run : box11156_11_gram23_right.bind (run row11156Orientation.signs 8 0xa0848493b4a593645463706360436031) = box11156_11_gram27_run0 :=
  box11156_11_gram27_run0_eq

private def box11156_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram27_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11156_11_gram27_left : Option (Grid 12) := box11156_11_gram27_leftRows.map Grid.ofRows
private theorem box11156_11_gram27_left_eq : splitChild? row11156Orientation.signs box11156_11_gram27_run0 0 0 3 4 (35326874886678) false = box11156_11_gram27_left := by decide +kernel

private def box11156_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram27_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11156_11_gram27_right : Option (Grid 12) := box11156_11_gram27_rightRows.map Grid.ofRows
private theorem box11156_11_gram27_right_eq : splitChild? row11156Orientation.signs box11156_11_gram27_run0 0 0 3 4 (35326874886678) true = box11156_11_gram27_right := by decide +kernel

private def box11156_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram27_left.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243a36154bab4a6b3a4a164b673a643b342a361a643a1433260a3986194849391436031a340a6749364746361436043a34140317430))).map Grid.toRows)
private def box11156_11_gram28_run0 : Option (Grid 12) := box11156_11_gram28_run0Rows.map Grid.ofRows
private theorem box11156_11_gram28_run0_eq : (box11156_11_gram27_left.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243a36154bab4a6b3a4a164b673a643b342a361a643a1433260a3986194849391436031a340a6749364746361436043a34140317430)) = box11156_11_gram28_run0 := by decide +kernel

private def box11156_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram28_run0.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5))).map Grid.toRows)
private def box11156_11_gram28_run32 : Option (Grid 12) := box11156_11_gram28_run32Rows.map Grid.ofRows
private theorem box11156_11_gram28_run32_eq : (box11156_11_gram28_run0.bind (run row11156Orientation.signs 32 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5)) = box11156_11_gram28_run32 := by decide +kernel

private def box11156_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram28_run32.bind (run row11156Orientation.signs 9 0x439884b5b4a554bab4a5b48554bab4a5b485))).map Grid.toRows)
private def box11156_11_gram28_run64 : Option (Grid 12) := box11156_11_gram28_run64Rows.map Grid.ofRows
private theorem box11156_11_gram28_run64_eq : (box11156_11_gram28_run32.bind (run row11156Orientation.signs 9 0x439884b5b4a554bab4a5b48554bab4a5b485)) = box11156_11_gram28_run64 := by decide +kernel

private theorem box11156_11_gram28_run : box11156_11_gram27_left.bind (run row11156Orientation.signs 73 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243a36154bab4a6b3a4a164b673a643b342a361a643a1433260a3986194849391436031a340a6749364746361436043a34140317430) = box11156_11_gram28_run64 :=
  run_from_eq row11156Orientation.signs 32 41 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243a36154bab4a6b3a4a164b673a643b342a361a643a1433260a3986194849391436031a340a6749364746361436043a34140317430 box11156_11_gram28_run0_eq (run_from_eq row11156Orientation.signs 32 9 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5 box11156_11_gram28_run32_eq (box11156_11_gram28_run64_eq))

def box11156_11_gram28 : Tree 12 := .close 73 0x439884b5b4a554bab4a5b48554bab4a5b48554bab4a5b48554bab8a6b4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154ba86a9b4a6b4a5b2a5a164a254b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243a36154bab4a6b3a4a164b673a643b342a361a643a1433260a3986194849391436031a340a6749364746361436043a34140317430
private theorem box11156_11_gram28_checked : box11156_11_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram28_run (by decide +kernel)

private def box11156_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram27_right.bind (run row11156Orientation.signs 30 0x60426032324042b732b7b2a542a5a25472634263a243b342b4327261a3413240a140a398b4a56194a0849364849374635463914380434031a3407430))).map Grid.toRows)
private def box11156_11_gram29_run0 : Option (Grid 12) := box11156_11_gram29_run0Rows.map Grid.ofRows
private theorem box11156_11_gram29_run0_eq : (box11156_11_gram27_right.bind (run row11156Orientation.signs 30 0x60426032324042b732b7b2a542a5a25472634263a243b342b4327261a3413240a140a398b4a56194a0849364849374635463914380434031a3407430)) = box11156_11_gram29_run0 := by decide +kernel

private theorem box11156_11_gram29_run : box11156_11_gram27_right.bind (run row11156Orientation.signs 30 0x60426032324042b732b7b2a542a5a25472634263a243b342b4327261a3413240a140a398b4a56194a0849364849374635463914380434031a3407430) = box11156_11_gram29_run0 :=
  box11156_11_gram29_run0_eq

def box11156_11_gram29 : Tree 12 := .close 30 0x60426032324042b732b7b2a542a5a25472634263a243b342b4327261a3413240a140a398b4a56194a0849364849374635463914380434031a3407430
private theorem box11156_11_gram29_checked : box11156_11_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram29_run (by decide +kernel)

def box11156_11_gram27 : Tree 12 := .split 8 0xa0848493b4a593645463706360436031 3 4 (35326874886678) box11156_11_gram28 box11156_11_gram29
private theorem box11156_11_gram27_checked : box11156_11_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram27_run box11156_11_gram27_left_eq box11156_11_gram27_right_eq box11156_11_gram28_checked box11156_11_gram29_checked

def box11156_11_gram23 : Tree 12 := .split 6 0xa09890439364a34190414031 3 6 (80195002871715) box11156_11_gram24 box11156_11_gram27
private theorem box11156_11_gram23_checked : box11156_11_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram23_run box11156_11_gram23_left_eq box11156_11_gram23_right_eq box11156_11_gram24_checked box11156_11_gram27_checked

private def box11156_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram22_right.bind (run row11156Orientation.signs 32 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b63254bab4a5b34254bab4a554bab4a572634263b432a341324054bab4a5426354bab4323240b4a5936454634031))).map Grid.toRows)
private def box11156_11_gram30_run0 : Option (Grid 12) := box11156_11_gram30_run0Rows.map Grid.ofRows
private theorem box11156_11_gram30_run0_eq : (box11156_11_gram22_right.bind (run row11156Orientation.signs 32 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b63254bab4a5b34254bab4a554bab4a572634263b432a341324054bab4a5426354bab4323240b4a5936454634031)) = box11156_11_gram30_run0 := by decide +kernel

private def box11156_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram30_run0.bind (run row11156Orientation.signs 32 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5))).map Grid.toRows)
private def box11156_11_gram30_run32 : Option (Grid 12) := box11156_11_gram30_run32Rows.map Grid.ofRows
private theorem box11156_11_gram30_run32_eq : (box11156_11_gram30_run0.bind (run row11156Orientation.signs 32 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5)) = box11156_11_gram30_run32 := by decide +kernel

private def box11156_11_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram30_run32.bind (run row11156Orientation.signs 2 0xa39832b7))).map Grid.toRows)
private def box11156_11_gram30_run64 : Option (Grid 12) := box11156_11_gram30_run64Rows.map Grid.ofRows
private theorem box11156_11_gram30_run64_eq : (box11156_11_gram30_run32.bind (run row11156Orientation.signs 2 0xa39832b7)) = box11156_11_gram30_run64 := by decide +kernel

private theorem box11156_11_gram30_run : box11156_11_gram22_right.bind (run row11156Orientation.signs 66 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b63254bab4a5b34254bab4a554bab4a572634263b432a341324054bab4a5426354bab4323240b4a5936454634031) = box11156_11_gram30_run64 :=
  run_from_eq row11156Orientation.signs 32 34 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b63254bab4a5b34254bab4a554bab4a572634263b432a341324054bab4a5426354bab4323240b4a5936454634031 box11156_11_gram30_run0_eq (run_from_eq row11156Orientation.signs 32 2 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5 box11156_11_gram30_run32_eq (box11156_11_gram30_run64_eq))

private def box11156_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram30_run64 0 0 3 6 (80195002871715) false).map Grid.toRows)
private def box11156_11_gram30_left : Option (Grid 12) := box11156_11_gram30_leftRows.map Grid.ofRows
private theorem box11156_11_gram30_left_eq : splitChild? row11156Orientation.signs box11156_11_gram30_run64 0 0 3 6 (80195002871715) false = box11156_11_gram30_left := by decide +kernel

private def box11156_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram30_run64 0 0 3 6 (80195002871715) true).map Grid.toRows)
private def box11156_11_gram30_right : Option (Grid 12) := box11156_11_gram30_rightRows.map Grid.ofRows
private theorem box11156_11_gram30_right_eq : splitChild? row11156Orientation.signs box11156_11_gram30_run64 0 0 3 6 (80195002871715) true = box11156_11_gram30_right := by decide +kernel

private def box11156_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram30_left.bind (run row11156Orientation.signs 3 0xa432a3212130))).map Grid.toRows)
private def box11156_11_gram31_run0 : Option (Grid 12) := box11156_11_gram31_run0Rows.map Grid.ofRows
private theorem box11156_11_gram31_run0_eq : (box11156_11_gram30_left.bind (run row11156Orientation.signs 3 0xa432a3212130)) = box11156_11_gram31_run0 := by decide +kernel

private theorem box11156_11_gram31_run : box11156_11_gram30_left.bind (run row11156Orientation.signs 3 0xa432a3212130) = box11156_11_gram31_run0 :=
  box11156_11_gram31_run0_eq

def box11156_11_gram31 : Tree 12 := .close 3 0xa432a3212130
private theorem box11156_11_gram31_checked : box11156_11_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram31_run (by decide +kernel)

private def box11156_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram30_right.bind (run row11156Orientation.signs 3 0xa432a3212130))).map Grid.toRows)
private def box11156_11_gram32_run0 : Option (Grid 12) := box11156_11_gram32_run0Rows.map Grid.ofRows
private theorem box11156_11_gram32_run0_eq : (box11156_11_gram30_right.bind (run row11156Orientation.signs 3 0xa432a3212130)) = box11156_11_gram32_run0 := by decide +kernel

private theorem box11156_11_gram32_run : box11156_11_gram30_right.bind (run row11156Orientation.signs 3 0xa432a3212130) = box11156_11_gram32_run0 :=
  box11156_11_gram32_run0_eq

def box11156_11_gram32 : Tree 12 := .close 3 0xa432a3212130
private theorem box11156_11_gram32_checked : box11156_11_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram32_run (by decide +kernel)

def box11156_11_gram30 : Tree 12 := .split 66 0xa39832b7b376a3b5a2b5a254b673b273b34254bab376b4a5b673b3425342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b632b43254bab376b4a5b673b342b63254bab4a5b34254bab4a554bab4a572634263b432a341324054bab4a5426354bab4323240b4a5936454634031 3 6 (80195002871715) box11156_11_gram31 box11156_11_gram32
private theorem box11156_11_gram30_checked : box11156_11_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram30_run box11156_11_gram30_left_eq box11156_11_gram30_right_eq box11156_11_gram31_checked box11156_11_gram32_checked

def box11156_11_gram22 : Tree 12 := .split 0 0x0 3 4 (45157779368258) box11156_11_gram23 box11156_11_gram30
private theorem box11156_11_gram22_checked : box11156_11_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram22_run box11156_11_gram22_left_eq box11156_11_gram22_right_eq box11156_11_gram23_checked box11156_11_gram30_checked

private theorem box11156_11_gram33_run : box11156_11_gram21_right.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram21_right :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram21_right

private def box11156_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram21_right 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11156_11_gram33_left : Option (Grid 12) := box11156_11_gram33_leftRows.map Grid.ofRows
private theorem box11156_11_gram33_left_eq : splitChild? row11156Orientation.signs box11156_11_gram21_right 0 0 3 4 (45157779368258) false = box11156_11_gram33_left := by decide +kernel

private def box11156_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram21_right 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11156_11_gram33_right : Option (Grid 12) := box11156_11_gram33_rightRows.map Grid.ofRows
private theorem box11156_11_gram33_right_eq : splitChild? row11156Orientation.signs box11156_11_gram21_right 0 0 3 4 (45157779368258) true = box11156_11_gram33_right := by decide +kernel

private def box11156_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram33_left.bind (run row11156Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box11156_11_gram34_run0 : Option (Grid 12) := box11156_11_gram34_run0Rows.map Grid.ofRows
private theorem box11156_11_gram34_run0_eq : (box11156_11_gram33_left.bind (run row11156Orientation.signs 2 0x90414031)) = box11156_11_gram34_run0 := by decide +kernel

private theorem box11156_11_gram34_run : box11156_11_gram33_left.bind (run row11156Orientation.signs 2 0x90414031) = box11156_11_gram34_run0 :=
  box11156_11_gram34_run0_eq

private def box11156_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram34_run0 0 0 3 6 (102074615858362) false).map Grid.toRows)
private def box11156_11_gram34_left : Option (Grid 12) := box11156_11_gram34_leftRows.map Grid.ofRows
private theorem box11156_11_gram34_left_eq : splitChild? row11156Orientation.signs box11156_11_gram34_run0 0 0 3 6 (102074615858362) false = box11156_11_gram34_left := by decide +kernel

private def box11156_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram34_run0 0 0 3 6 (102074615858362) true).map Grid.toRows)
private def box11156_11_gram34_right : Option (Grid 12) := box11156_11_gram34_rightRows.map Grid.ofRows
private theorem box11156_11_gram34_right_eq : splitChild? row11156Orientation.signs box11156_11_gram34_run0 0 0 3 6 (102074615858362) true = box11156_11_gram34_right := by decide +kernel

private def box11156_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram34_left.bind (run row11156Orientation.signs 3 0xa09890439364))).map Grid.toRows)
private def box11156_11_gram35_run0 : Option (Grid 12) := box11156_11_gram35_run0Rows.map Grid.ofRows
private theorem box11156_11_gram35_run0_eq : (box11156_11_gram34_left.bind (run row11156Orientation.signs 3 0xa09890439364)) = box11156_11_gram35_run0 := by decide +kernel

private theorem box11156_11_gram35_run : box11156_11_gram34_left.bind (run row11156Orientation.signs 3 0xa09890439364) = box11156_11_gram35_run0 :=
  box11156_11_gram35_run0_eq

private def box11156_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram35_run0 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11156_11_gram35_left : Option (Grid 12) := box11156_11_gram35_leftRows.map Grid.ofRows
private theorem box11156_11_gram35_left_eq : splitChild? row11156Orientation.signs box11156_11_gram35_run0 0 0 3 4 (35326874886678) false = box11156_11_gram35_left := by decide +kernel

private def box11156_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram35_run0 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11156_11_gram35_right : Option (Grid 12) := box11156_11_gram35_rightRows.map Grid.ofRows
private theorem box11156_11_gram35_right_eq : splitChild? row11156Orientation.signs box11156_11_gram35_run0 0 0 3 4 (35326874886678) true = box11156_11_gram35_right := by decide +kernel

private def box11156_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram35_left.bind (run row11156Orientation.signs 11 0xa398a36490433240a674a76493647463a34174314031))).map Grid.toRows)
private def box11156_11_gram36_run0 : Option (Grid 12) := box11156_11_gram36_run0Rows.map Grid.ofRows
private theorem box11156_11_gram36_run0_eq : (box11156_11_gram35_left.bind (run row11156Orientation.signs 11 0xa398a36490433240a674a76493647463a34174314031)) = box11156_11_gram36_run0 := by decide +kernel

private theorem box11156_11_gram36_run : box11156_11_gram35_left.bind (run row11156Orientation.signs 11 0xa398a36490433240a674a76493647463a34174314031) = box11156_11_gram36_run0 :=
  box11156_11_gram36_run0_eq

private def box11156_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram36_run0 0 0 3 6 (96604712611700) false).map Grid.toRows)
private def box11156_11_gram36_left : Option (Grid 12) := box11156_11_gram36_leftRows.map Grid.ofRows
private theorem box11156_11_gram36_left_eq : splitChild? row11156Orientation.signs box11156_11_gram36_run0 0 0 3 6 (96604712611700) false = box11156_11_gram36_left := by decide +kernel

private def box11156_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram36_run0 0 0 3 6 (96604712611700) true).map Grid.toRows)
private def box11156_11_gram36_right : Option (Grid 12) := box11156_11_gram36_rightRows.map Grid.ofRows
private theorem box11156_11_gram36_right_eq : splitChild? row11156Orientation.signs box11156_11_gram36_run0 0 0 3 6 (96604712611700) true = box11156_11_gram36_right := by decide +kernel

private def box11156_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram36_left.bind (run row11156Orientation.signs 9 0x8790a398b4a5976493647463546370636043))).map Grid.toRows)
private def box11156_11_gram37_run0 : Option (Grid 12) := box11156_11_gram37_run0Rows.map Grid.ofRows
private theorem box11156_11_gram37_run0_eq : (box11156_11_gram36_left.bind (run row11156Orientation.signs 9 0x8790a398b4a5976493647463546370636043)) = box11156_11_gram37_run0 := by decide +kernel

private theorem box11156_11_gram37_run : box11156_11_gram36_left.bind (run row11156Orientation.signs 9 0x8790a398b4a5976493647463546370636043) = box11156_11_gram37_run0 :=
  box11156_11_gram37_run0_eq

private def box11156_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram37_run0 0 0 3 4 (30411422645888) false).map Grid.toRows)
private def box11156_11_gram37_left : Option (Grid 12) := box11156_11_gram37_leftRows.map Grid.ofRows
private theorem box11156_11_gram37_left_eq : splitChild? row11156Orientation.signs box11156_11_gram37_run0 0 0 3 4 (30411422645888) false = box11156_11_gram37_left := by decide +kernel

private def box11156_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram37_run0 0 0 3 4 (30411422645888) true).map Grid.toRows)
private def box11156_11_gram37_right : Option (Grid 12) := box11156_11_gram37_rightRows.map Grid.ofRows
private theorem box11156_11_gram37_right_eq : splitChild? row11156Orientation.signs box11156_11_gram37_run0 0 0 3 4 (30411422645888) true = box11156_11_gram37_right := by decide +kernel

private def box11156_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram37_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b6738763726342637063a6438643a2438143b342726132616031652121703260a34054baa398b4a651a4a0849364a1648493b6737463726351637063a643654361436043b3424031))).map Grid.toRows)
private def box11156_11_gram38_run0 : Option (Grid 12) := box11156_11_gram38_run0Rows.map Grid.ofRows
private theorem box11156_11_gram38_run0_eq : (box11156_11_gram37_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b6738763726342637063a6438643a2438143b342726132616031652121703260a34054baa398b4a651a4a0849364a1648493b6737463726351637063a643654361436043b3424031)) = box11156_11_gram38_run0 := by decide +kernel

private def box11156_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram38_run0.bind (run row11156Orientation.signs 29 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b673876372634263))).map Grid.toRows)
private def box11156_11_gram38_run32 : Option (Grid 12) := box11156_11_gram38_run32Rows.map Grid.ofRows
private theorem box11156_11_gram38_run32_eq : (box11156_11_gram38_run0.bind (run row11156Orientation.signs 29 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b673876372634263)) = box11156_11_gram38_run32 := by decide +kernel

private theorem box11156_11_gram38_run : box11156_11_gram37_left.bind (run row11156Orientation.signs 61 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b6738763726342637063a6438643a2438143b342726132616031652121703260a34054baa398b4a651a4a0849364a1648493b6737463726351637063a643654361436043b3424031) = box11156_11_gram38_run32 :=
  run_from_eq row11156Orientation.signs 32 29 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b6738763726342637063a6438643a2438143b342726132616031652121703260a34054baa398b4a651a4a0849364a1648493b6737463726351637063a643654361436043b3424031 box11156_11_gram38_run0_eq (box11156_11_gram38_run32_eq)

def box11156_11_gram38 : Tree 12 := .close 61 0xb476b4a5b68565a4b873b673a6438643b34265212170326054ba5186b476b4a5b2a5b685b3a451a4a384a164a2548493b873b6738763726342637063a6438643a2438143b342726132616031652121703260a34054baa398b4a651a4a0849364a1648493b6737463726351637063a643654361436043b3424031
private theorem box11156_11_gram38_checked : box11156_11_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram38_run (by decide +kernel)

private def box11156_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram37_right.bind (run row11156Orientation.signs 31 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4a1648493b673716351637063a643654361436043b342a3414031))).map Grid.toRows)
private def box11156_11_gram39_run0 : Option (Grid 12) := box11156_11_gram39_run0Rows.map Grid.ofRows
private theorem box11156_11_gram39_run0_eq : (box11156_11_gram37_right.bind (run row11156Orientation.signs 31 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4a1648493b673716351637063a643654361436043b342a3414031)) = box11156_11_gram39_run0 := by decide +kernel

private theorem box11156_11_gram39_run : box11156_11_gram37_right.bind (run row11156Orientation.signs 31 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4a1648493b673716351637063a643654361436043b342a3414031) = box11156_11_gram39_run0 :=
  box11156_11_gram39_run0_eq

def box11156_11_gram39 : Tree 12 := .close 31 0x21b7b1a6b176b685b285b873b6738763726386438243b3426521217072603240b1a651a4a1648493b673716351637063a643654361436043b342a3414031
private theorem box11156_11_gram39_checked : box11156_11_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram39_run (by decide +kernel)

def box11156_11_gram37 : Tree 12 := .split 9 0x8790a398b4a5976493647463546370636043 3 4 (30411422645888) box11156_11_gram38 box11156_11_gram39
private theorem box11156_11_gram37_checked : box11156_11_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram37_run box11156_11_gram37_left_eq box11156_11_gram37_right_eq box11156_11_gram38_checked box11156_11_gram39_checked

private def box11156_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram36_right.bind (run row11156Orientation.signs 13 0x726187906194a38484939143b4a5976493647463546370636043))).map Grid.toRows)
private def box11156_11_gram40_run0 : Option (Grid 12) := box11156_11_gram40_run0Rows.map Grid.ofRows
private theorem box11156_11_gram40_run0_eq : (box11156_11_gram36_right.bind (run row11156Orientation.signs 13 0x726187906194a38484939143b4a5976493647463546370636043)) = box11156_11_gram40_run0 := by decide +kernel

private theorem box11156_11_gram40_run : box11156_11_gram36_right.bind (run row11156Orientation.signs 13 0x726187906194a38484939143b4a5976493647463546370636043) = box11156_11_gram40_run0 :=
  box11156_11_gram40_run0_eq

private def box11156_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram40_run0 0 0 3 4 (30411422645888) false).map Grid.toRows)
private def box11156_11_gram40_left : Option (Grid 12) := box11156_11_gram40_leftRows.map Grid.ofRows
private theorem box11156_11_gram40_left_eq : splitChild? row11156Orientation.signs box11156_11_gram40_run0 0 0 3 4 (30411422645888) false = box11156_11_gram40_left := by decide +kernel

private def box11156_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram40_run0 0 0 3 4 (30411422645888) true).map Grid.toRows)
private def box11156_11_gram40_right : Option (Grid 12) := box11156_11_gram40_rightRows.map Grid.ofRows
private theorem box11156_11_gram40_right_eq : splitChild? row11156Orientation.signs box11156_11_gram40_run0 0 0 3 4 (30411422645888) true = box11156_11_gram40_right := by decide +kernel

private def box11156_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram40_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba5186b476b6858493b873876372638643b34272613261652121703260a340518651a4a384a0849364a1648493746372637063a643864365438143614360434031))).map Grid.toRows)
private def box11156_11_gram41_run0 : Option (Grid 12) := box11156_11_gram41_run0Rows.map Grid.ofRows
private theorem box11156_11_gram41_run0_eq : (box11156_11_gram40_left.bind (run row11156Orientation.signs 32 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba5186b476b6858493b873876372638643b34272613261652121703260a340518651a4a384a0849364a1648493746372637063a643864365438143614360434031)) = box11156_11_gram41_run0 := by decide +kernel

private def box11156_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram41_run0.bind (run row11156Orientation.signs 13 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba))).map Grid.toRows)
private def box11156_11_gram41_run32 : Option (Grid 12) := box11156_11_gram41_run32Rows.map Grid.ofRows
private theorem box11156_11_gram41_run32_eq : (box11156_11_gram41_run0.bind (run row11156Orientation.signs 13 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba)) = box11156_11_gram41_run32 := by decide +kernel

private theorem box11156_11_gram41_run : box11156_11_gram40_left.bind (run row11156Orientation.signs 45 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba5186b476b6858493b873876372638643b34272613261652121703260a340518651a4a384a0849364a1648493746372637063a643864365438143614360434031) = box11156_11_gram41_run32 :=
  run_from_eq row11156Orientation.signs 32 13 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba5186b476b6858493b873876372638643b34272613261652121703260a340518651a4a384a0849364a1648493746372637063a643864365438143614360434031 box11156_11_gram41_run0_eq (box11156_11_gram41_run32_eq)

def box11156_11_gram41 : Tree 12 := .close 45 0xb476b4a5b68565a4b674b854b8738763a64386436521217054ba5186b476b6858493b873876372638643b34272613261652121703260a340518651a4a384a0849364a1648493746372637063a643864365438143614360434031
private theorem box11156_11_gram41_checked : box11156_11_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram41_run (by decide +kernel)

private def box11156_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram40_right.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b685a254b873b673876342638643a243b34265212170726032405186b4a551a4a384a164849354637063a64386436543814361436043a3414031))).map Grid.toRows)
private def box11156_11_gram42_run0 : Option (Grid 12) := box11156_11_gram42_run0Rows.map Grid.ofRows
private theorem box11156_11_gram42_run0_eq : (box11156_11_gram40_right.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b685a254b873b673876342638643a243b34265212170726032405186b4a551a4a384a164849354637063a64386436543814361436043a3414031)) = box11156_11_gram42_run0 := by decide +kernel

private theorem box11156_11_gram42_run : box11156_11_gram40_right.bind (run row11156Orientation.signs 32 0x32b6b376b2a5b685a254b873b673876342638643a243b34265212170726032405186b4a551a4a384a164849354637063a64386436543814361436043a3414031) = box11156_11_gram42_run0 :=
  box11156_11_gram42_run0_eq

def box11156_11_gram42 : Tree 12 := .close 32 0x32b6b376b2a5b685a254b873b673876342638643a243b34265212170726032405186b4a551a4a384a164849354637063a64386436543814361436043a3414031
private theorem box11156_11_gram42_checked : box11156_11_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram42_run (by decide +kernel)

def box11156_11_gram40 : Tree 12 := .split 13 0x726187906194a38484939143b4a5976493647463546370636043 3 4 (30411422645888) box11156_11_gram41 box11156_11_gram42
private theorem box11156_11_gram40_checked : box11156_11_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram40_run box11156_11_gram40_left_eq box11156_11_gram40_right_eq box11156_11_gram41_checked box11156_11_gram42_checked

def box11156_11_gram36 : Tree 12 := .split 11 0xa398a36490433240a674a76493647463a34174314031 3 6 (96604712611700) box11156_11_gram37 box11156_11_gram40
private theorem box11156_11_gram36_checked : box11156_11_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram36_run box11156_11_gram36_left_eq box11156_11_gram36_right_eq box11156_11_gram37_checked box11156_11_gram40_checked

private def box11156_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram35_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5a164a254b6737163a643a243b632b132a341b140a140214054baa3986194b073726342639143b342b432a3403240b4a5a084936484935463706360434031))).map Grid.toRows)
private def box11156_11_gram43_run0 : Option (Grid 12) := box11156_11_gram43_run0Rows.map Grid.ofRows
private theorem box11156_11_gram43_run0_eq : (box11156_11_gram35_right.bind (run row11156Orientation.signs 32 0x21b7b1a6b176b2a5a164a254b6737163a643a243b632b132a341b140a140214054baa3986194b073726342639143b342b432a3403240b4a5a084936484935463706360434031)) = box11156_11_gram43_run0 := by decide +kernel

private def box11156_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram43_run0.bind (run row11156Orientation.signs 3 0x21b7b1a6b176))).map Grid.toRows)
private def box11156_11_gram43_run32 : Option (Grid 12) := box11156_11_gram43_run32Rows.map Grid.ofRows
private theorem box11156_11_gram43_run32_eq : (box11156_11_gram43_run0.bind (run row11156Orientation.signs 3 0x21b7b1a6b176)) = box11156_11_gram43_run32 := by decide +kernel

private theorem box11156_11_gram43_run : box11156_11_gram35_right.bind (run row11156Orientation.signs 35 0x21b7b1a6b176b2a5a164a254b6737163a643a243b632b132a341b140a140214054baa3986194b073726342639143b342b432a3403240b4a5a084936484935463706360434031) = box11156_11_gram43_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0x21b7b1a6b176b2a5a164a254b6737163a643a243b632b132a341b140a140214054baa3986194b073726342639143b342b432a3403240b4a5a084936484935463706360434031 box11156_11_gram43_run0_eq (box11156_11_gram43_run32_eq)

def box11156_11_gram43 : Tree 12 := .close 35 0x21b7b1a6b176b2a5a164a254b6737163a643a243b632b132a341b140a140214054baa3986194b073726342639143b342b432a3403240b4a5a084936484935463706360434031
private theorem box11156_11_gram43_checked : box11156_11_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram43_run (by decide +kernel)

def box11156_11_gram35 : Tree 12 := .split 3 0xa09890439364 3 4 (35326874886678) box11156_11_gram36 box11156_11_gram43
private theorem box11156_11_gram35_checked : box11156_11_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram35_run box11156_11_gram35_left_eq box11156_11_gram35_right_eq box11156_11_gram36_checked box11156_11_gram43_checked

private theorem box11156_11_gram44_run : box11156_11_gram34_right.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram34_right :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram34_right

private def box11156_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram34_right 0 0 3 4 (35326874886678) false).map Grid.toRows)
private def box11156_11_gram44_left : Option (Grid 12) := box11156_11_gram44_leftRows.map Grid.ofRows
private theorem box11156_11_gram44_left_eq : splitChild? row11156Orientation.signs box11156_11_gram34_right 0 0 3 4 (35326874886678) false = box11156_11_gram44_left := by decide +kernel

private def box11156_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram34_right 0 0 3 4 (35326874886678) true).map Grid.toRows)
private def box11156_11_gram44_right : Option (Grid 12) := box11156_11_gram44_rightRows.map Grid.ofRows
private theorem box11156_11_gram44_right_eq : splitChild? row11156Orientation.signs box11156_11_gram34_right 0 0 3 4 (35326874886678) true = box11156_11_gram44_right := by decide +kernel

private def box11156_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram44_left.bind (run row11156Orientation.signs 11 0xa398a3643240a674a764936474636543a34174314031))).map Grid.toRows)
private def box11156_11_gram45_run0 : Option (Grid 12) := box11156_11_gram45_run0Rows.map Grid.ofRows
private theorem box11156_11_gram45_run0_eq : (box11156_11_gram44_left.bind (run row11156Orientation.signs 11 0xa398a3643240a674a764936474636543a34174314031)) = box11156_11_gram45_run0 := by decide +kernel

private theorem box11156_11_gram45_run : box11156_11_gram44_left.bind (run row11156Orientation.signs 11 0xa398a3643240a674a764936474636543a34174314031) = box11156_11_gram45_run0 :=
  box11156_11_gram45_run0_eq

private def box11156_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram45_run0 0 0 3 6 (107544519105024) false).map Grid.toRows)
private def box11156_11_gram45_left : Option (Grid 12) := box11156_11_gram45_leftRows.map Grid.ofRows
private theorem box11156_11_gram45_left_eq : splitChild? row11156Orientation.signs box11156_11_gram45_run0 0 0 3 6 (107544519105024) false = box11156_11_gram45_left := by decide +kernel

private def box11156_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram45_run0 0 0 3 6 (107544519105024) true).map Grid.toRows)
private def box11156_11_gram45_right : Option (Grid 12) := box11156_11_gram45_rightRows.map Grid.ofRows
private theorem box11156_11_gram45_right_eq : splitChild? row11156Orientation.signs box11156_11_gram45_run0 0 0 3 6 (107544519105024) true = box11156_11_gram45_right := by decide +kernel

private def box11156_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram45_left.bind (run row11156Orientation.signs 32 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554bab476b685b873b3423210217051a4a164879372637163a6438643814372613261879032106194a3848493914390432170b4a59764936474635463726370636043))).map Grid.toRows)
private def box11156_11_gram46_run0 : Option (Grid 12) := box11156_11_gram46_run0Rows.map Grid.ofRows
private theorem box11156_11_gram46_run0_eq : (box11156_11_gram45_left.bind (run row11156Orientation.signs 32 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554bab476b685b873b3423210217051a4a164879372637163a6438643814372613261879032106194a3848493914390432170b4a59764936474635463726370636043)) = box11156_11_gram46_run0 := by decide +kernel

private def box11156_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram46_run0.bind (run row11156Orientation.signs 32 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554ba))).map Grid.toRows)
private def box11156_11_gram46_run32 : Option (Grid 12) := box11156_11_gram46_run32Rows.map Grid.ofRows
private theorem box11156_11_gram46_run32_eq : (box11156_11_gram46_run0.bind (run row11156Orientation.signs 32 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554ba)) = box11156_11_gram46_run32 := by decide +kernel

private def box11156_11_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram46_run32.bind (run row11156Orientation.signs 8 0xb152b1425142b132b2717261213042b7))).map Grid.toRows)
private def box11156_11_gram46_run64 : Option (Grid 12) := box11156_11_gram46_run64Rows.map Grid.ofRows
private theorem box11156_11_gram46_run64_eq : (box11156_11_gram46_run32.bind (run row11156Orientation.signs 8 0xb152b1425142b132b2717261213042b7)) = box11156_11_gram46_run64 := by decide +kernel

private theorem box11156_11_gram46_run : box11156_11_gram45_left.bind (run row11156Orientation.signs 72 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554bab476b685b873b3423210217051a4a164879372637163a6438643814372613261879032106194a3848493914390432170b4a59764936474635463726370636043) = box11156_11_gram46_run64 :=
  run_from_eq row11156Orientation.signs 32 40 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554bab476b685b873b3423210217051a4a164879372637163a6438643814372613261879032106194a3848493914390432170b4a59764936474635463726370636043 box11156_11_gram46_run0_eq (run_from_eq row11156Orientation.signs 32 8 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554ba box11156_11_gram46_run32_eq (box11156_11_gram46_run64_eq))

def box11156_11_gram46 : Tree 12 := .close 72 0xb152b1425142b132b2717261213042b732b732b6b376b4a5b2a5b685b48565a4b354a254b183b873b6737263b342b14254bab376b4a5b2a55384a254b67354bab476b685b873a243b143b342b4a554bab476b685b873b3423210217051a4a164879372637163a6438643814372613261879032106194a3848493914390432170b4a59764936474635463726370636043
private theorem box11156_11_gram46_checked : box11156_11_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram46_run (by decide +kernel)

private def box11156_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram45_right.bind (run row11156Orientation.signs 32 0x42b7b4a5b2a5a25472634263a243321054bab476b4a5b685b873217054bab476b6858793b873876372638643b34287903210a384849390432170b4a5976493643264746354637263706365436043))).map Grid.toRows)
private def box11156_11_gram47_run0 : Option (Grid 12) := box11156_11_gram47_run0Rows.map Grid.ofRows
private theorem box11156_11_gram47_run0_eq : (box11156_11_gram45_right.bind (run row11156Orientation.signs 32 0x42b7b4a5b2a5a25472634263a243321054bab476b4a5b685b873217054bab476b6858793b873876372638643b34287903210a384849390432170b4a5976493643264746354637263706365436043)) = box11156_11_gram47_run0 := by decide +kernel

private def box11156_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram47_run0.bind (run row11156Orientation.signs 7 0x42b7b4a5b2a5a25472634263a243))).map Grid.toRows)
private def box11156_11_gram47_run32 : Option (Grid 12) := box11156_11_gram47_run32Rows.map Grid.ofRows
private theorem box11156_11_gram47_run32_eq : (box11156_11_gram47_run0.bind (run row11156Orientation.signs 7 0x42b7b4a5b2a5a25472634263a243)) = box11156_11_gram47_run32 := by decide +kernel

private theorem box11156_11_gram47_run : box11156_11_gram45_right.bind (run row11156Orientation.signs 39 0x42b7b4a5b2a5a25472634263a243321054bab476b4a5b685b873217054bab476b6858793b873876372638643b34287903210a384849390432170b4a5976493643264746354637263706365436043) = box11156_11_gram47_run32 :=
  run_from_eq row11156Orientation.signs 32 7 0x42b7b4a5b2a5a25472634263a243321054bab476b4a5b685b873217054bab476b6858793b873876372638643b34287903210a384849390432170b4a5976493643264746354637263706365436043 box11156_11_gram47_run0_eq (box11156_11_gram47_run32_eq)

def box11156_11_gram47 : Tree 12 := .close 39 0x42b7b4a5b2a5a25472634263a243321054bab476b4a5b685b873217054bab476b6858793b873876372638643b34287903210a384849390432170b4a5976493643264746354637263706365436043
private theorem box11156_11_gram47_checked : box11156_11_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram47_run (by decide +kernel)

def box11156_11_gram45 : Tree 12 := .split 11 0xa398a3643240a674a764936474636543a34174314031 3 6 (107544519105024) box11156_11_gram46 box11156_11_gram47
private theorem box11156_11_gram45_checked : box11156_11_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram45_run box11156_11_gram45_left_eq box11156_11_gram45_right_eq box11156_11_gram46_checked box11156_11_gram47_checked

private def box11156_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram44_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_11_gram48_run0 : Option (Grid 12) := box11156_11_gram48_run0Rows.map Grid.ofRows
private theorem box11156_11_gram48_run0_eq : (box11156_11_gram44_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031)) = box11156_11_gram48_run0 := by decide +kernel

private theorem box11156_11_gram48_run : box11156_11_gram44_right.bind (run row11156Orientation.signs 7 0x32b77263b3423240b4a554634031) = box11156_11_gram48_run0 :=
  box11156_11_gram48_run0_eq

def box11156_11_gram48 : Tree 12 := .close 7 0x32b77263b3423240b4a554634031
private theorem box11156_11_gram48_checked : box11156_11_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram48_run (by decide +kernel)

def box11156_11_gram44 : Tree 12 := .split 0 0x0 3 4 (35326874886678) box11156_11_gram45 box11156_11_gram48
private theorem box11156_11_gram44_checked : box11156_11_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram44_run box11156_11_gram44_left_eq box11156_11_gram44_right_eq box11156_11_gram45_checked box11156_11_gram48_checked

def box11156_11_gram34 : Tree 12 := .split 2 0x90414031 3 6 (102074615858362) box11156_11_gram35 box11156_11_gram44
private theorem box11156_11_gram34_checked : box11156_11_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram34_run box11156_11_gram34_left_eq box11156_11_gram34_right_eq box11156_11_gram35_checked box11156_11_gram44_checked

private def box11156_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram33_right.bind (run row11156Orientation.signs 11 0x43b2b3727261213032b77263b3423240b4a554634031))).map Grid.toRows)
private def box11156_11_gram49_run0 : Option (Grid 12) := box11156_11_gram49_run0Rows.map Grid.ofRows
private theorem box11156_11_gram49_run0_eq : (box11156_11_gram33_right.bind (run row11156Orientation.signs 11 0x43b2b3727261213032b77263b3423240b4a554634031)) = box11156_11_gram49_run0 := by decide +kernel

private theorem box11156_11_gram49_run : box11156_11_gram33_right.bind (run row11156Orientation.signs 11 0x43b2b3727261213032b77263b3423240b4a554634031) = box11156_11_gram49_run0 :=
  box11156_11_gram49_run0_eq

def box11156_11_gram49 : Tree 12 := .close 11 0x43b2b3727261213032b77263b3423240b4a554634031
private theorem box11156_11_gram49_checked : box11156_11_gram49.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram49_run (by decide +kernel)

def box11156_11_gram33 : Tree 12 := .split 0 0x0 3 4 (45157779368258) box11156_11_gram34 box11156_11_gram49
private theorem box11156_11_gram33_checked : box11156_11_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram33_run box11156_11_gram33_left_eq box11156_11_gram33_right_eq box11156_11_gram34_checked box11156_11_gram49_checked

def box11156_11_gram21 : Tree 12 := .split 0 0x0 3 6 (91134809365039) box11156_11_gram22 box11156_11_gram33
theorem box11156_11_gram21_checked : box11156_11_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram21_run box11156_11_gram21_left_eq box11156_11_gram21_right_eq box11156_11_gram22_checked box11156_11_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
