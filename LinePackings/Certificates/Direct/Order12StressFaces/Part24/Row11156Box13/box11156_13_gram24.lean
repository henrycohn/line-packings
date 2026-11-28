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
private theorem box11156_13_gram24_run : box11156_13_gram23_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram23_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram23_left

private def box11156_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram23_left 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11156_13_gram24_left : Option (Grid 12) := box11156_13_gram24_leftRows.map Grid.ofRows
private theorem box11156_13_gram24_left_eq : splitChild? row11156Orientation.signs box11156_13_gram23_left 0 0 3 4 (47036072955622) false = box11156_13_gram24_left := by decide +kernel

private def box11156_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram23_left 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11156_13_gram24_right : Option (Grid 12) := box11156_13_gram24_rightRows.map Grid.ofRows
private theorem box11156_13_gram24_right_eq : splitChild? row11156Orientation.signs box11156_13_gram23_left 0 0 3 4 (47036072955622) true = box11156_13_gram24_right := by decide +kernel

private def box11156_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram24_left.bind (run row11156Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11156_13_gram25_run0 : Option (Grid 12) := box11156_13_gram25_run0Rows.map Grid.ofRows
private theorem box11156_13_gram25_run0_eq : (box11156_13_gram24_left.bind (run row11156Orientation.signs 1 0x4031)) = box11156_13_gram25_run0 := by decide +kernel

private theorem box11156_13_gram25_run : box11156_13_gram24_left.bind (run row11156Orientation.signs 1 0x4031) = box11156_13_gram25_run0 :=
  box11156_13_gram25_run0_eq

private def box11156_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram25_run0 0 0 3 6 (80655547174484) false).map Grid.toRows)
private def box11156_13_gram25_left : Option (Grid 12) := box11156_13_gram25_leftRows.map Grid.ofRows
private theorem box11156_13_gram25_left_eq : splitChild? row11156Orientation.signs box11156_13_gram25_run0 0 0 3 6 (80655547174484) false = box11156_13_gram25_left := by decide +kernel

private def box11156_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram25_run0 0 0 3 6 (80655547174484) true).map Grid.toRows)
private def box11156_13_gram25_right : Option (Grid 12) := box11156_13_gram25_rightRows.map Grid.ofRows
private theorem box11156_13_gram25_right_eq : splitChild? row11156Orientation.signs box11156_13_gram25_run0 0 0 3 6 (80655547174484) true = box11156_13_gram25_right := by decide +kernel

private def box11156_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram25_left.bind (run row11156Orientation.signs 8 0xa084a098849390439031b4a593645463))).map Grid.toRows)
private def box11156_13_gram26_run0 : Option (Grid 12) := box11156_13_gram26_run0Rows.map Grid.ofRows
private theorem box11156_13_gram26_run0_eq : (box11156_13_gram25_left.bind (run row11156Orientation.signs 8 0xa084a098849390439031b4a593645463)) = box11156_13_gram26_run0 := by decide +kernel

private theorem box11156_13_gram26_run : box11156_13_gram25_left.bind (run row11156Orientation.signs 8 0xa084a098849390439031b4a593645463) = box11156_13_gram26_run0 :=
  box11156_13_gram26_run0_eq

private def box11156_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram26_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11156_13_gram26_left : Option (Grid 12) := box11156_13_gram26_leftRows.map Grid.ofRows
private theorem box11156_13_gram26_left_eq : splitChild? row11156Orientation.signs box11156_13_gram26_run0 0 0 3 4 (37359182528975) false = box11156_13_gram26_left := by decide +kernel

private def box11156_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram26_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11156_13_gram26_right : Option (Grid 12) := box11156_13_gram26_rightRows.map Grid.ofRows
private theorem box11156_13_gram26_right_eq : splitChild? row11156Orientation.signs box11156_13_gram26_run0 0 0 3 4 (37359182528975) true = box11156_13_gram26_right := by decide +kernel

private def box11156_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram26_left.bind (run row11156Orientation.signs 32 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342a36154ba86a9b4a6b4a5b2a5b6a4b3a4a164a254a643a243a36154bab4a6b6a4a1644263a64380433260a398849370636031a3409364716361436043a3414031))).map Grid.toRows)
private def box11156_13_gram27_run0 : Option (Grid 12) := box11156_13_gram27_run0Rows.map Grid.ofRows
private theorem box11156_13_gram27_run0_eq : (box11156_13_gram26_left.bind (run row11156Orientation.signs 32 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342a36154ba86a9b4a6b4a5b2a5b6a4b3a4a164a254a643a243a36154bab4a6b6a4a1644263a64380433260a398849370636031a3409364716361436043a3414031)) = box11156_13_gram27_run0 := by decide +kernel

private def box11156_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram27_run0.bind (run row11156Orientation.signs 32 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342))).map Grid.toRows)
private def box11156_13_gram27_run32 : Option (Grid 12) := box11156_13_gram27_run32Rows.map Grid.ofRows
private theorem box11156_13_gram27_run32_eq : (box11156_13_gram27_run0.bind (run row11156Orientation.signs 32 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342)) = box11156_13_gram27_run32 := by decide +kernel

private def box11156_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram27_run32.bind (run row11156Orientation.signs 15 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b073))).map Grid.toRows)
private def box11156_13_gram27_run64 : Option (Grid 12) := box11156_13_gram27_run64Rows.map Grid.ofRows
private theorem box11156_13_gram27_run64_eq : (box11156_13_gram27_run32.bind (run row11156Orientation.signs 15 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b073)) = box11156_13_gram27_run64 := by decide +kernel

private theorem box11156_13_gram27_run : box11156_13_gram26_left.bind (run row11156Orientation.signs 79 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342a36154ba86a9b4a6b4a5b2a5b6a4b3a4a164a254a643a243a36154bab4a6b6a4a1644263a64380433260a398849370636031a3409364716361436043a3414031) = box11156_13_gram27_run64 :=
  run_from_eq row11156Orientation.signs 32 47 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342a36154ba86a9b4a6b4a5b2a5b6a4b3a4a164a254a643a243a36154bab4a6b6a4a1644263a64380433260a398849370636031a3409364716361436043a3414031 box11156_13_gram27_run0_eq (run_from_eq row11156Orientation.signs 32 15 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342 box11156_13_gram27_run32_eq (box11156_13_gram27_run64_eq))

def box11156_13_gram27 : Tree 12 := .close 79 0x75b17561652121b0b150b140514054bab4a5b2a540a5b4854085a254b0737063a043504360b2b062506265ba54bab1a6b4a5b2a5b485b3a451a45384a254b673b073b34254bab8a6b4a6b4a5b2a5b3a4a254b673a643a243b1435143b342a36154ba86a9b4a6b4a5b2a5b6a4b3a4a164a254a643a243a36154bab4a6b6a4a1644263a64380433260a398849370636031a3409364716361436043a3414031
private theorem box11156_13_gram27_checked : box11156_13_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram27_run (by decide +kernel)

private def box11156_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram26_right.bind (run row11156Orientation.signs 16 0x42a54263a243a341324042a5a164a643a243a3413240a140a39893644031a340))).map Grid.toRows)
private def box11156_13_gram28_run0 : Option (Grid 12) := box11156_13_gram28_run0Rows.map Grid.ofRows
private theorem box11156_13_gram28_run0_eq : (box11156_13_gram26_right.bind (run row11156Orientation.signs 16 0x42a54263a243a341324042a5a164a643a243a3413240a140a39893644031a340)) = box11156_13_gram28_run0 := by decide +kernel

private theorem box11156_13_gram28_run : box11156_13_gram26_right.bind (run row11156Orientation.signs 16 0x42a54263a243a341324042a5a164a643a243a3413240a140a39893644031a340) = box11156_13_gram28_run0 :=
  box11156_13_gram28_run0_eq

def box11156_13_gram28 : Tree 12 := .close 16 0x42a54263a243a341324042a5a164a643a243a3413240a140a39893644031a340
private theorem box11156_13_gram28_checked : box11156_13_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram28_run (by decide +kernel)

def box11156_13_gram26 : Tree 12 := .split 8 0xa084a098849390439031b4a593645463 3 4 (37359182528975) box11156_13_gram27 box11156_13_gram28
private theorem box11156_13_gram26_checked : box11156_13_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram26_run box11156_13_gram26_left_eq box11156_13_gram26_right_eq box11156_13_gram27_checked box11156_13_gram28_checked

private def box11156_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram25_right.bind (run row11156Orientation.signs 7 0xa09890439031b4a5936454637163))).map Grid.toRows)
private def box11156_13_gram29_run0 : Option (Grid 12) := box11156_13_gram29_run0Rows.map Grid.ofRows
private theorem box11156_13_gram29_run0_eq : (box11156_13_gram25_right.bind (run row11156Orientation.signs 7 0xa09890439031b4a5936454637163)) = box11156_13_gram29_run0 := by decide +kernel

private theorem box11156_13_gram29_run : box11156_13_gram25_right.bind (run row11156Orientation.signs 7 0xa09890439031b4a5936454637163) = box11156_13_gram29_run0 :=
  box11156_13_gram29_run0_eq

private def box11156_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram29_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11156_13_gram29_left : Option (Grid 12) := box11156_13_gram29_leftRows.map Grid.ofRows
private theorem box11156_13_gram29_left_eq : splitChild? row11156Orientation.signs box11156_13_gram29_run0 0 0 3 4 (37359182528975) false = box11156_13_gram29_left := by decide +kernel

private def box11156_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram29_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11156_13_gram29_right : Option (Grid 12) := box11156_13_gram29_rightRows.map Grid.ofRows
private theorem box11156_13_gram29_right_eq : splitChild? row11156Orientation.signs box11156_13_gram29_run0 0 0 3 4 (37359182528975) true = box11156_13_gram29_right := by decide +kernel

private def box11156_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram29_left.bind (run row11156Orientation.signs 18 0xa643a361a164a64380439031a3986194a364849391439043a67493647463a34174314031))).map Grid.toRows)
private def box11156_13_gram30_run0 : Option (Grid 12) := box11156_13_gram30_run0Rows.map Grid.ofRows
private theorem box11156_13_gram30_run0_eq : (box11156_13_gram29_left.bind (run row11156Orientation.signs 18 0xa643a361a164a64380439031a3986194a364849391439043a67493647463a34174314031)) = box11156_13_gram30_run0 := by decide +kernel

private theorem box11156_13_gram30_run : box11156_13_gram29_left.bind (run row11156Orientation.signs 18 0xa643a361a164a64380439031a3986194a364849391439043a67493647463a34174314031) = box11156_13_gram30_run0 :=
  box11156_13_gram30_run0_eq

private def box11156_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram30_run0 0 0 3 6 (85952872681699) false).map Grid.toRows)
private def box11156_13_gram30_left : Option (Grid 12) := box11156_13_gram30_leftRows.map Grid.ofRows
private theorem box11156_13_gram30_left_eq : splitChild? row11156Orientation.signs box11156_13_gram30_run0 0 0 3 6 (85952872681699) false = box11156_13_gram30_left := by decide +kernel

private def box11156_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram30_run0 0 0 3 6 (85952872681699) true).map Grid.toRows)
private def box11156_13_gram30_right : Option (Grid 12) := box11156_13_gram30_rightRows.map Grid.ofRows
private theorem box11156_13_gram30_right_eq : splitChild? row11156Orientation.signs box11156_13_gram30_run0 0 0 3 6 (85952872681699) true = box11156_13_gram30_right := by decide +kernel

private def box11156_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram30_left.bind (run row11156Orientation.signs 32 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361326054bab4a6b4a5b674a164849387634263a643a36160318790326054ba86a9a398b4a6b4a5b67497649364a164746354637063a643864361436043a3616031))).map Grid.toRows)
private def box11156_13_gram31_run0 : Option (Grid 12) := box11156_13_gram31_run0Rows.map Grid.ofRows
private theorem box11156_13_gram31_run0_eq : (box11156_13_gram30_left.bind (run row11156Orientation.signs 32 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361326054bab4a6b4a5b674a164849387634263a643a36160318790326054ba86a9a398b4a6b4a5b67497649364a164746354637063a643864361436043a3616031)) = box11156_13_gram31_run0 := by decide +kernel

private def box11156_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram31_run0.bind (run row11156Orientation.signs 32 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361))).map Grid.toRows)
private def box11156_13_gram31_run32 : Option (Grid 12) := box11156_13_gram31_run32Rows.map Grid.ofRows
private theorem box11156_13_gram31_run32_eq : (box11156_13_gram31_run0.bind (run row11156Orientation.signs 32 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361)) = box11156_13_gram31_run32 := by decide +kernel

private def box11156_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram31_run32.bind (run row11156Orientation.signs 7 0x5042403154ba439842b784b5b4a5))).map Grid.toRows)
private def box11156_13_gram31_run64 : Option (Grid 12) := box11156_13_gram31_run64Rows.map Grid.ofRows
private theorem box11156_13_gram31_run64_eq : (box11156_13_gram31_run32.bind (run row11156Orientation.signs 7 0x5042403154ba439842b784b5b4a5)) = box11156_13_gram31_run64 := by decide +kernel

private theorem box11156_13_gram31_run : box11156_13_gram30_left.bind (run row11156Orientation.signs 71 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361326054bab4a6b4a5b674a164849387634263a643a36160318790326054ba86a9a398b4a6b4a5b67497649364a164746354637063a643864361436043a3616031) = box11156_13_gram31_run64 :=
  run_from_eq row11156Orientation.signs 32 39 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361326054bab4a6b4a5b674a164849387634263a643a36160318790326054ba86a9a398b4a6b4a5b67497649364a164746354637063a643864361436043a3616031 box11156_13_gram31_run0_eq (run_from_eq row11156Orientation.signs 32 7 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361 box11156_13_gram31_run32_eq (box11156_13_gram31_run64_eq))

def box11156_13_gram31 : Tree 12 := .close 71 0x5042403154ba439842b784b5b4a5b2a5b485a254a243504354bab4a5b485538454bab4a5b48554bab4a5b48554bab4a6b4a5b873b673b34254bab4a6b4a5b2a5b674a25472634263a643a243a361326054bab4a6b4a5b674a164849387634263a643a36160318790326054ba86a9a398b4a6b4a5b67497649364a164746354637063a643864361436043a3616031
private theorem box11156_13_gram31_checked : box11156_13_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram31_run (by decide +kernel)

private def box11156_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram30_right.bind (run row11156Orientation.signs 16 0xa3613260b4a6a384b674849360318790b4a59764936474635463706361436043))).map Grid.toRows)
private def box11156_13_gram32_run0 : Option (Grid 12) := box11156_13_gram32_run0Rows.map Grid.ofRows
private theorem box11156_13_gram32_run0_eq : (box11156_13_gram30_right.bind (run row11156Orientation.signs 16 0xa3613260b4a6a384b674849360318790b4a59764936474635463706361436043)) = box11156_13_gram32_run0 := by decide +kernel

private theorem box11156_13_gram32_run : box11156_13_gram30_right.bind (run row11156Orientation.signs 16 0xa3613260b4a6a384b674849360318790b4a59764936474635463706361436043) = box11156_13_gram32_run0 :=
  box11156_13_gram32_run0_eq

private def box11156_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram32_run0 0 0 3 4 (32520737315651) false).map Grid.toRows)
private def box11156_13_gram32_left : Option (Grid 12) := box11156_13_gram32_leftRows.map Grid.ofRows
private theorem box11156_13_gram32_left_eq : splitChild? row11156Orientation.signs box11156_13_gram32_run0 0 0 3 4 (32520737315651) false = box11156_13_gram32_left := by decide +kernel

private def box11156_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram32_run0 0 0 3 4 (32520737315651) true).map Grid.toRows)
private def box11156_13_gram32_right : Option (Grid 12) := box11156_13_gram32_rightRows.map Grid.ofRows
private theorem box11156_13_gram32_right_eq : splitChild? row11156Orientation.signs box11156_13_gram32_run0 0 0 3 4 (32520737315651) true = box11156_13_gram32_right := by decide +kernel

private def box11156_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram32_left.bind (run row11156Orientation.signs 32 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a25484938193726342637063a6438643a243b671a361726160313260324054bab4a6b1a6a384b674b1749364a1648493746342637163a64365438143614360434031))).map Grid.toRows)
private def box11156_13_gram33_run0 : Option (Grid 12) := box11156_13_gram33_run0Rows.map Grid.ofRows
private theorem box11156_13_gram33_run0_eq : (box11156_13_gram32_left.bind (run row11156Orientation.signs 32 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a25484938193726342637063a6438643a243b671a361726160313260324054bab4a6b1a6a384b674b1749364a1648493746342637163a64365438143614360434031)) = box11156_13_gram33_run0 := by decide +kernel

private def box11156_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram33_run0.bind (run row11156Orientation.signs 32 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a254))).map Grid.toRows)
private def box11156_13_gram33_run32 : Option (Grid 12) := box11156_13_gram33_run32Rows.map Grid.ofRows
private theorem box11156_13_gram33_run32_eq : (box11156_13_gram33_run0.bind (run row11156Orientation.signs 32 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a254)) = box11156_13_gram33_run32 := by decide +kernel

private def box11156_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram33_run32.bind (run row11156Orientation.signs 1 0x7462))).map Grid.toRows)
private def box11156_13_gram33_run64 : Option (Grid 12) := box11156_13_gram33_run64Rows.map Grid.ofRows
private theorem box11156_13_gram33_run64_eq : (box11156_13_gram33_run32.bind (run row11156Orientation.signs 1 0x7462)) = box11156_13_gram33_run64 := by decide +kernel

private theorem box11156_13_gram33_run : box11156_13_gram32_left.bind (run row11156Orientation.signs 65 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a25484938193726342637063a6438643a243b671a361726160313260324054bab4a6b1a6a384b674b1749364a1648493746342637163a64365438143614360434031) = box11156_13_gram33_run64 :=
  run_from_eq row11156Orientation.signs 32 33 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a25484938193726342637063a6438643a243b671a361726160313260324054bab4a6b1a6a384b674b1749364a1648493746342637163a64365438143614360434031 box11156_13_gram33_run0_eq (run_from_eq row11156Orientation.signs 32 1 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a254 box11156_13_gram33_run32_eq (box11156_13_gram33_run64_eq))

def box11156_13_gram33 : Tree 12 := .close 65 0x746272b1217042b7b476b176b4a5b2a5b685a2547183b873b6738763726342638643a243b342b142a36165212170326054bab4a65186b4a5b2a551a4a384a164a25484938193726342637063a6438643a243b671a361726160313260324054bab4a6b1a6a384b674b1749364a1648493746342637163a64365438143614360434031
private theorem box11156_13_gram33_checked : box11156_13_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram33_run (by decide +kernel)

private def box11156_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram32_right.bind (run row11156Orientation.signs 30 0x42b7b476b4a5b2a542a5b685a254b8738763726342638643a243b342652121707260324051a4a1647463546351637063a643654361436043a3414031))).map Grid.toRows)
private def box11156_13_gram34_run0 : Option (Grid 12) := box11156_13_gram34_run0Rows.map Grid.ofRows
private theorem box11156_13_gram34_run0_eq : (box11156_13_gram32_right.bind (run row11156Orientation.signs 30 0x42b7b476b4a5b2a542a5b685a254b8738763726342638643a243b342652121707260324051a4a1647463546351637063a643654361436043a3414031)) = box11156_13_gram34_run0 := by decide +kernel

private theorem box11156_13_gram34_run : box11156_13_gram32_right.bind (run row11156Orientation.signs 30 0x42b7b476b4a5b2a542a5b685a254b8738763726342638643a243b342652121707260324051a4a1647463546351637063a643654361436043a3414031) = box11156_13_gram34_run0 :=
  box11156_13_gram34_run0_eq

def box11156_13_gram34 : Tree 12 := .close 30 0x42b7b476b4a5b2a542a5b685a254b8738763726342638643a243b342652121707260324051a4a1647463546351637063a643654361436043a3414031
private theorem box11156_13_gram34_checked : box11156_13_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram34_run (by decide +kernel)

def box11156_13_gram32 : Tree 12 := .split 16 0xa3613260b4a6a384b674849360318790b4a59764936474635463706361436043 3 4 (32520737315651) box11156_13_gram33 box11156_13_gram34
private theorem box11156_13_gram32_checked : box11156_13_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram32_run box11156_13_gram32_left_eq box11156_13_gram32_right_eq box11156_13_gram33_checked box11156_13_gram34_checked

def box11156_13_gram30 : Tree 12 := .split 18 0xa643a361a164a64380439031a3986194a364849391439043a67493647463a34174314031 3 6 (85952872681699) box11156_13_gram31 box11156_13_gram32
private theorem box11156_13_gram30_checked : box11156_13_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram30_run box11156_13_gram30_left_eq box11156_13_gram30_right_eq box11156_13_gram31_checked box11156_13_gram32_checked

private def box11156_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram29_right.bind (run row11156Orientation.signs 31 0x31b2b372b172b342b13232b7b1a6b2a5a254a643a243b3427261a341a140214054baa3986194a0848493726342639143b432a3403240b4a5936454634031))).map Grid.toRows)
private def box11156_13_gram35_run0 : Option (Grid 12) := box11156_13_gram35_run0Rows.map Grid.ofRows
private theorem box11156_13_gram35_run0_eq : (box11156_13_gram29_right.bind (run row11156Orientation.signs 31 0x31b2b372b172b342b13232b7b1a6b2a5a254a643a243b3427261a341a140214054baa3986194a0848493726342639143b432a3403240b4a5936454634031)) = box11156_13_gram35_run0 := by decide +kernel

private theorem box11156_13_gram35_run : box11156_13_gram29_right.bind (run row11156Orientation.signs 31 0x31b2b372b172b342b13232b7b1a6b2a5a254a643a243b3427261a341a140214054baa3986194a0848493726342639143b432a3403240b4a5936454634031) = box11156_13_gram35_run0 :=
  box11156_13_gram35_run0_eq

def box11156_13_gram35 : Tree 12 := .close 31 0x31b2b372b172b342b13232b7b1a6b2a5a254a643a243b3427261a341a140214054baa3986194a0848493726342639143b432a3403240b4a5936454634031
private theorem box11156_13_gram35_checked : box11156_13_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram35_run (by decide +kernel)

def box11156_13_gram29 : Tree 12 := .split 7 0xa09890439031b4a5936454637163 3 4 (37359182528975) box11156_13_gram30 box11156_13_gram35
private theorem box11156_13_gram29_checked : box11156_13_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram29_run box11156_13_gram29_left_eq box11156_13_gram29_right_eq box11156_13_gram30_checked box11156_13_gram35_checked

def box11156_13_gram25 : Tree 12 := .split 1 0x4031 3 6 (80655547174484) box11156_13_gram26 box11156_13_gram29
private theorem box11156_13_gram25_checked : box11156_13_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram25_run box11156_13_gram25_left_eq box11156_13_gram25_right_eq box11156_13_gram26_checked box11156_13_gram29_checked

private def box11156_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram24_right.bind (run row11156Orientation.signs 13 0x8043926484934263924332407430936454637063614360434031))).map Grid.toRows)
private def box11156_13_gram36_run0 : Option (Grid 12) := box11156_13_gram36_run0Rows.map Grid.ofRows
private theorem box11156_13_gram36_run0_eq : (box11156_13_gram24_right.bind (run row11156Orientation.signs 13 0x8043926484934263924332407430936454637063614360434031)) = box11156_13_gram36_run0 := by decide +kernel

private theorem box11156_13_gram36_run : box11156_13_gram24_right.bind (run row11156Orientation.signs 13 0x8043926484934263924332407430936454637063614360434031) = box11156_13_gram36_run0 :=
  box11156_13_gram36_run0_eq

private def box11156_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram36_run0 0 0 3 6 (80655547174484) false).map Grid.toRows)
private def box11156_13_gram36_left : Option (Grid 12) := box11156_13_gram36_leftRows.map Grid.ofRows
private theorem box11156_13_gram36_left_eq : splitChild? row11156Orientation.signs box11156_13_gram36_run0 0 0 3 6 (80655547174484) false = box11156_13_gram36_left := by decide +kernel

private def box11156_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram36_run0 0 0 3 6 (80655547174484) true).map Grid.toRows)
private def box11156_13_gram36_right : Option (Grid 12) := box11156_13_gram36_rightRows.map Grid.ofRows
private theorem box11156_13_gram36_right_eq : splitChild? row11156Orientation.signs box11156_13_gram36_run0 0 0 3 6 (80655547174484) true = box11156_13_gram36_right := by decide +kernel

private def box11156_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram36_left.bind (run row11156Orientation.signs 32 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5b2a5a254b63254bab476b4a5b2a5a243b342b632a341b2a5a254a163a643a243b342a34154baa398b4a5a340324054baa098b4a5426390439062b43293647463))).map Grid.toRows)
private def box11156_13_gram37_run0 : Option (Grid 12) := box11156_13_gram37_run0Rows.map Grid.ofRows
private theorem box11156_13_gram37_run0_eq : (box11156_13_gram36_left.bind (run row11156Orientation.signs 32 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5b2a5a254b63254bab476b4a5b2a5a243b342b632a341b2a5a254a163a643a243b342a34154baa398b4a5a340324054baa098b4a5426390439062b43293647463)) = box11156_13_gram37_run0 := by decide +kernel

private def box11156_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram37_run0.bind (run row11156Orientation.signs 11 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5))).map Grid.toRows)
private def box11156_13_gram37_run32 : Option (Grid 12) := box11156_13_gram37_run32Rows.map Grid.ofRows
private theorem box11156_13_gram37_run32_eq : (box11156_13_gram37_run0.bind (run row11156Orientation.signs 11 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5)) = box11156_13_gram37_run32 := by decide +kernel

private theorem box11156_13_gram37_run : box11156_13_gram36_left.bind (run row11156Orientation.signs 43 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5b2a5a254b63254bab476b4a5b2a5a243b342b632a341b2a5a254a163a643a243b342a34154baa398b4a5a340324054baa098b4a5426390439062b43293647463) = box11156_13_gram37_run32 :=
  run_from_eq row11156Orientation.signs 32 11 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5b2a5a254b63254bab476b4a5b2a5a243b342b632a341b2a5a254a163a643a243b342a34154baa398b4a5a340324054baa098b4a5426390439062b43293647463 box11156_13_gram37_run0_eq (box11156_13_gram37_run32_eq)

def box11156_13_gram37 : Tree 12 := .close 43 0x32b7b376b2a5a254b6737263b342b63254bab476b4a5b2a5a254b63254bab476b4a5b2a5a243b342b632a341b2a5a254a163a643a243b342a34154baa398b4a5a340324054baa098b4a5426390439062b43293647463
private theorem box11156_13_gram37_checked : box11156_13_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box11156_13_gram37_run (by decide +kernel)

private def box11156_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram36_right.bind (run row11156Orientation.signs 32 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b4328490b2a5a2438043a3418490a398b0737263426380438490a3403240a098a254706380439062b34260318490b4a5936492647463546342636143604390626031))).map Grid.toRows)
private def box11156_13_gram38_run0 : Option (Grid 12) := box11156_13_gram38_run0Rows.map Grid.ofRows
private theorem box11156_13_gram38_run0_eq : (box11156_13_gram36_right.bind (run row11156Orientation.signs 32 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b4328490b2a5a2438043a3418490a398b0737263426380438490a3403240a098a254706380439062b34260318490b4a5936492647463546342636143604390626031)) = box11156_13_gram38_run0 := by decide +kernel

private def box11156_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram38_run0.bind (run row11156Orientation.signs 28 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b432))).map Grid.toRows)
private def box11156_13_gram38_run32 : Option (Grid 12) := box11156_13_gram38_run32Rows.map Grid.ofRows
private theorem box11156_13_gram38_run32_eq : (box11156_13_gram38_run0.bind (run row11156Orientation.signs 28 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b432)) = box11156_13_gram38_run32 := by decide +kernel

private theorem box11156_13_gram38_run : box11156_13_gram36_right.bind (run row11156Orientation.signs 60 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b4328490b2a5a2438043a3418490a398b0737263426380438490a3403240a098a254706380439062b34260318490b4a5936492647463546342636143604390626031) = box11156_13_gram38_run32 :=
  run_from_eq row11156Orientation.signs 32 28 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b4328490b2a5a2438043a3418490a398b0737263426380438490a3403240a098a254706380439062b34260318490b4a5936492647463546342636143604390626031 box11156_13_gram38_run0_eq (box11156_13_gram38_run32_eq)

def box11156_13_gram38 : Tree 12 := .close 60 0x724374b2b472b4327261213032b7b376b2a5a254b673b342b63254bab376b4a5b2a5a254b632b480b84054bab673b0738043b342b042b4328490b2a5a2438043a3418490a398b0737263426380438490a3403240a098a254706380439062b34260318490b4a5936492647463546342636143604390626031
private theorem box11156_13_gram38_checked : box11156_13_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box11156_13_gram38_run (by decide +kernel)

def box11156_13_gram36 : Tree 12 := .split 13 0x8043926484934263924332407430936454637063614360434031 3 6 (80655547174484) box11156_13_gram37 box11156_13_gram38
private theorem box11156_13_gram36_checked : box11156_13_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box11156_13_gram36_run box11156_13_gram36_left_eq box11156_13_gram36_right_eq box11156_13_gram37_checked box11156_13_gram38_checked

def box11156_13_gram24 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11156_13_gram25 box11156_13_gram36
theorem box11156_13_gram24_checked : box11156_13_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box11156_13_gram24_run box11156_13_gram24_left_eq box11156_13_gram24_right_eq box11156_13_gram25_checked box11156_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
