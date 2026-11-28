module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14.Bounds

/-! # Gram checks for row 11156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_14_gram3_run : box11156_14_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_14_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_14_gram2_left

private def box11156_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram2_left 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11156_14_gram3_left : Option (Grid 12) := box11156_14_gram3_leftRows.map Grid.ofRows
private theorem box11156_14_gram3_left_eq : splitChild? row11156Orientation.signs box11156_14_gram2_left 0 0 3 4 (67173165541299) false = box11156_14_gram3_left := by decide +kernel

private def box11156_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram2_left 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11156_14_gram3_right : Option (Grid 12) := box11156_14_gram3_rightRows.map Grid.ofRows
private theorem box11156_14_gram3_right_eq : splitChild? row11156Orientation.signs box11156_14_gram2_left 0 0 3 4 (67173165541299) true = box11156_14_gram3_right := by decide +kernel

private theorem box11156_14_gram4_run : box11156_14_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_14_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_14_gram3_left

private def box11156_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram3_left 0 0 3 6 (49619645932893) false).map Grid.toRows)
private def box11156_14_gram4_left : Option (Grid 12) := box11156_14_gram4_leftRows.map Grid.ofRows
private theorem box11156_14_gram4_left_eq : splitChild? row11156Orientation.signs box11156_14_gram3_left 0 0 3 6 (49619645932893) false = box11156_14_gram4_left := by decide +kernel

private def box11156_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram3_left 0 0 3 6 (49619645932893) true).map Grid.toRows)
private def box11156_14_gram4_right : Option (Grid 12) := box11156_14_gram4_rightRows.map Grid.ofRows
private theorem box11156_14_gram4_right_eq : splitChild? row11156Orientation.signs box11156_14_gram3_left 0 0 3 6 (49619645932893) true = box11156_14_gram4_right := by decide +kernel

private def box11156_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram4_left.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_14_gram5_run0 : Option (Grid 12) := box11156_14_gram5_run0Rows.map Grid.ofRows
private theorem box11156_14_gram5_run0_eq : (box11156_14_gram4_left.bind (run row11156Orientation.signs 1 0x9364)) = box11156_14_gram5_run0 := by decide +kernel

private theorem box11156_14_gram5_run : box11156_14_gram4_left.bind (run row11156Orientation.signs 1 0x9364) = box11156_14_gram5_run0 :=
  box11156_14_gram5_run0_eq

private def box11156_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram5_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11156_14_gram5_left : Option (Grid 12) := box11156_14_gram5_leftRows.map Grid.ofRows
private theorem box11156_14_gram5_left_eq : splitChild? row11156Orientation.signs box11156_14_gram5_run0 0 0 3 4 (47975763900004) false = box11156_14_gram5_left := by decide +kernel

private def box11156_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram5_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11156_14_gram5_right : Option (Grid 12) := box11156_14_gram5_rightRows.map Grid.ofRows
private theorem box11156_14_gram5_right_eq : splitChild? row11156Orientation.signs box11156_14_gram5_run0 0 0 3 4 (47975763900004) true = box11156_14_gram5_right := by decide +kernel

private def box11156_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram5_left.bind (run row11156Orientation.signs 11 0xa340a0984063904390316031936491436143a3414031))).map Grid.toRows)
private def box11156_14_gram6_run0 : Option (Grid 12) := box11156_14_gram6_run0Rows.map Grid.ofRows
private theorem box11156_14_gram6_run0_eq : (box11156_14_gram5_left.bind (run row11156Orientation.signs 11 0xa340a0984063904390316031936491436143a3414031)) = box11156_14_gram6_run0 := by decide +kernel

private theorem box11156_14_gram6_run : box11156_14_gram5_left.bind (run row11156Orientation.signs 11 0xa340a0984063904390316031936491436143a3414031) = box11156_14_gram6_run0 :=
  box11156_14_gram6_run0_eq

private def box11156_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram6_run0 0 0 3 6 (39199004095801) false).map Grid.toRows)
private def box11156_14_gram6_left : Option (Grid 12) := box11156_14_gram6_leftRows.map Grid.ofRows
private theorem box11156_14_gram6_left_eq : splitChild? row11156Orientation.signs box11156_14_gram6_run0 0 0 3 6 (39199004095801) false = box11156_14_gram6_left := by decide +kernel

private def box11156_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram6_run0 0 0 3 6 (39199004095801) true).map Grid.toRows)
private def box11156_14_gram6_right : Option (Grid 12) := box11156_14_gram6_rightRows.map Grid.ofRows
private theorem box11156_14_gram6_right_eq : splitChild? row11156Orientation.signs box11156_14_gram6_run0 0 0 3 6 (39199004095801) true = box11156_14_gram6_right := by decide +kernel

private def box11156_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram6_left.bind (run row11156Orientation.signs 14 0x42a5a263a6433240a398426340636031a3403240a394936440636143))).map Grid.toRows)
private def box11156_14_gram7_run0 : Option (Grid 12) := box11156_14_gram7_run0Rows.map Grid.ofRows
private theorem box11156_14_gram7_run0_eq : (box11156_14_gram6_left.bind (run row11156Orientation.signs 14 0x42a5a263a6433240a398426340636031a3403240a394936440636143)) = box11156_14_gram7_run0 := by decide +kernel

private theorem box11156_14_gram7_run : box11156_14_gram6_left.bind (run row11156Orientation.signs 14 0x42a5a263a6433240a398426340636031a3403240a394936440636143) = box11156_14_gram7_run0 :=
  box11156_14_gram7_run0_eq

def box11156_14_gram7 : Tree 12 := .close 14 0x42a5a263a6433240a398426340636031a3403240a394936440636143
private theorem box11156_14_gram7_checked : box11156_14_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram7_run (by decide +kernel)

private def box11156_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram6_right.bind (run row11156Orientation.signs 11 0x42a5a263a643a361a643a1433260a398936460436031))).map Grid.toRows)
private def box11156_14_gram8_run0 : Option (Grid 12) := box11156_14_gram8_run0Rows.map Grid.ofRows
private theorem box11156_14_gram8_run0_eq : (box11156_14_gram6_right.bind (run row11156Orientation.signs 11 0x42a5a263a643a361a643a1433260a398936460436031)) = box11156_14_gram8_run0 := by decide +kernel

private theorem box11156_14_gram8_run : box11156_14_gram6_right.bind (run row11156Orientation.signs 11 0x42a5a263a643a361a643a1433260a398936460436031) = box11156_14_gram8_run0 :=
  box11156_14_gram8_run0_eq

def box11156_14_gram8 : Tree 12 := .close 11 0x42a5a263a643a361a643a1433260a398936460436031
private theorem box11156_14_gram8_checked : box11156_14_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram8_run (by decide +kernel)

def box11156_14_gram6 : Tree 12 := .split 11 0xa340a0984063904390316031936491436143a3414031 3 6 (39199004095801) box11156_14_gram7 box11156_14_gram8
private theorem box11156_14_gram6_checked : box11156_14_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram6_run box11156_14_gram6_left_eq box11156_14_gram6_right_eq box11156_14_gram7_checked box11156_14_gram8_checked

private def box11156_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram5_right.bind (run row11156Orientation.signs 27 0x6342324063a993a842a5a983a263a643a3413240a140a398a08442638490a3403240a098904380438490936484939043a04190414031))).map Grid.toRows)
private def box11156_14_gram9_run0 : Option (Grid 12) := box11156_14_gram9_run0Rows.map Grid.ofRows
private theorem box11156_14_gram9_run0_eq : (box11156_14_gram5_right.bind (run row11156Orientation.signs 27 0x6342324063a993a842a5a983a263a643a3413240a140a398a08442638490a3403240a098904380438490936484939043a04190414031)) = box11156_14_gram9_run0 := by decide +kernel

private theorem box11156_14_gram9_run : box11156_14_gram5_right.bind (run row11156Orientation.signs 27 0x6342324063a993a842a5a983a263a643a3413240a140a398a08442638490a3403240a098904380438490936484939043a04190414031) = box11156_14_gram9_run0 :=
  box11156_14_gram9_run0_eq

def box11156_14_gram9 : Tree 12 := .close 27 0x6342324063a993a842a5a983a263a643a3413240a140a398a08442638490a3403240a098904380438490936484939043a04190414031
private theorem box11156_14_gram9_checked : box11156_14_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram9_run (by decide +kernel)

def box11156_14_gram5 : Tree 12 := .split 1 0x9364 3 4 (47975763900004) box11156_14_gram6 box11156_14_gram9
private theorem box11156_14_gram5_checked : box11156_14_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram5_run box11156_14_gram5_left_eq box11156_14_gram5_right_eq box11156_14_gram6_checked box11156_14_gram9_checked

private def box11156_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_14_gram10_run0 : Option (Grid 12) := box11156_14_gram10_run0Rows.map Grid.ofRows
private theorem box11156_14_gram10_run0_eq : (box11156_14_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_14_gram10_run0 := by decide +kernel

private theorem box11156_14_gram10_run : box11156_14_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_14_gram10_run0 :=
  box11156_14_gram10_run0_eq

private def box11156_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram10_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11156_14_gram10_left : Option (Grid 12) := box11156_14_gram10_leftRows.map Grid.ofRows
private theorem box11156_14_gram10_left_eq : splitChild? row11156Orientation.signs box11156_14_gram10_run0 0 0 3 4 (47975763900004) false = box11156_14_gram10_left := by decide +kernel

private def box11156_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram10_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11156_14_gram10_right : Option (Grid 12) := box11156_14_gram10_rightRows.map Grid.ofRows
private theorem box11156_14_gram10_right_eq : splitChild? row11156Orientation.signs box11156_14_gram10_run0 0 0 3 4 (47975763900004) true = box11156_14_gram10_right := by decide +kernel

private def box11156_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram10_left.bind (run row11156Orientation.signs 5 0xa0989031914390434031))).map Grid.toRows)
private def box11156_14_gram11_run0 : Option (Grid 12) := box11156_14_gram11_run0Rows.map Grid.ofRows
private theorem box11156_14_gram11_run0_eq : (box11156_14_gram10_left.bind (run row11156Orientation.signs 5 0xa0989031914390434031)) = box11156_14_gram11_run0 := by decide +kernel

private theorem box11156_14_gram11_run : box11156_14_gram10_left.bind (run row11156Orientation.signs 5 0xa0989031914390434031) = box11156_14_gram11_run0 :=
  box11156_14_gram11_run0_eq

private def box11156_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram11_run0 0 0 3 6 (60040287769984) false).map Grid.toRows)
private def box11156_14_gram11_left : Option (Grid 12) := box11156_14_gram11_leftRows.map Grid.ofRows
private theorem box11156_14_gram11_left_eq : splitChild? row11156Orientation.signs box11156_14_gram11_run0 0 0 3 6 (60040287769984) false = box11156_14_gram11_left := by decide +kernel

private def box11156_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram11_run0 0 0 3 6 (60040287769984) true).map Grid.toRows)
private def box11156_14_gram11_right : Option (Grid 12) := box11156_14_gram11_rightRows.map Grid.ofRows
private theorem box11156_14_gram11_right_eq : splitChild? row11156Orientation.signs box11156_14_gram11_run0 0 0 3 6 (60040287769984) true = box11156_14_gram11_right := by decide +kernel

private def box11156_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram11_left.bind (run row11156Orientation.signs 32 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842a36154ba86a9b4a6b4a542a5b6a4a9648463a263a643a36154ba86a9b4a6b6a4a163a6438243a3983260a340a084849340636031b4a5a3949364546361436043))).map Grid.toRows)
private def box11156_14_gram12_run0 : Option (Grid 12) := box11156_14_gram12_run0Rows.map Grid.ofRows
private theorem box11156_14_gram12_run0_eq : (box11156_14_gram11_left.bind (run row11156Orientation.signs 32 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842a36154ba86a9b4a6b4a542a5b6a4a9648463a263a643a36154ba86a9b4a6b6a4a163a6438243a3983260a340a084849340636031b4a5a3949364546361436043)) = box11156_14_gram12_run0 := by decide +kernel

private def box11156_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram12_run0.bind (run row11156Orientation.signs 20 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842))).map Grid.toRows)
private def box11156_14_gram12_run32 : Option (Grid 12) := box11156_14_gram12_run32Rows.map Grid.ofRows
private theorem box11156_14_gram12_run32_eq : (box11156_14_gram12_run0.bind (run row11156Orientation.signs 20 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842)) = box11156_14_gram12_run32 := by decide +kernel

private theorem box11156_14_gram12_run : box11156_14_gram11_left.bind (run row11156Orientation.signs 52 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842a36154ba86a9b4a6b4a542a5b6a4a9648463a263a643a36154ba86a9b4a6b6a4a163a6438243a3983260a340a084849340636031b4a5a3949364546361436043) = box11156_14_gram12_run32 :=
  run_from_eq row11156Orientation.signs 32 20 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842a36154ba86a9b4a6b4a542a5b6a4a9648463a263a643a36154ba86a9b4a6b6a4a163a6438243a3983260a340a084849340636031b4a5a3949364546361436043 box11156_14_gram12_run0_eq (box11156_14_gram12_run32_eq)

def box11156_14_gram12 : Tree 12 := .close 52 0xa1545483a163a34253425142a6323261213054bab4a542a5b48532a451a45384a2548463a243b842a36154ba86a9b4a6b4a542a5b6a4a9648463a263a643a36154ba86a9b4a6b6a4a163a6438243a3983260a340a084849340636031b4a5a3949364546361436043
private theorem box11156_14_gram12_checked : box11156_14_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram12_run (by decide +kernel)

private def box11156_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram11_right.bind (run row11156Orientation.signs 9 0xa340a08484933260b4a59364546360436031))).map Grid.toRows)
private def box11156_14_gram13_run0 : Option (Grid 12) := box11156_14_gram13_run0Rows.map Grid.ofRows
private theorem box11156_14_gram13_run0_eq : (box11156_14_gram11_right.bind (run row11156Orientation.signs 9 0xa340a08484933260b4a59364546360436031)) = box11156_14_gram13_run0 := by decide +kernel

private theorem box11156_14_gram13_run : box11156_14_gram11_right.bind (run row11156Orientation.signs 9 0xa340a08484933260b4a59364546360436031) = box11156_14_gram13_run0 :=
  box11156_14_gram13_run0_eq

private def box11156_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram13_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11156_14_gram13_left : Option (Grid 12) := box11156_14_gram13_leftRows.map Grid.ofRows
private theorem box11156_14_gram13_left_eq : splitChild? row11156Orientation.signs box11156_14_gram13_run0 0 0 3 4 (38377063079357) false = box11156_14_gram13_left := by decide +kernel

private def box11156_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram13_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11156_14_gram13_right : Option (Grid 12) := box11156_14_gram13_rightRows.map Grid.ofRows
private theorem box11156_14_gram13_right_eq : splitChild? row11156Orientation.signs box11156_14_gram13_run0 0 0 3 4 (38377063079357) true = box11156_14_gram13_right := by decide +kernel

private def box11156_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram13_left.bind (run row11156Orientation.signs 32 0x32b632a6a3b5b2a5b3a45384a254b673a243b3425342b632b43254bab4a6b4a5b2a542a5b6a4b3a4a254a2634263a643a361326054bab4a6b6a48493a163a6436031a398a3949364614360434031))).map Grid.toRows)
private def box11156_14_gram14_run0 : Option (Grid 12) := box11156_14_gram14_run0Rows.map Grid.ofRows
private theorem box11156_14_gram14_run0_eq : (box11156_14_gram13_left.bind (run row11156Orientation.signs 32 0x32b632a6a3b5b2a5b3a45384a254b673a243b3425342b632b43254bab4a6b4a5b2a542a5b6a4b3a4a254a2634263a643a361326054bab4a6b6a48493a163a6436031a398a3949364614360434031)) = box11156_14_gram14_run0 := by decide +kernel

private def box11156_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram14_run0.bind (run row11156Orientation.signs 7 0x32b632a6a3b5b2a5b3a45384a254))).map Grid.toRows)
private def box11156_14_gram14_run32 : Option (Grid 12) := box11156_14_gram14_run32Rows.map Grid.ofRows
private theorem box11156_14_gram14_run32_eq : (box11156_14_gram14_run0.bind (run row11156Orientation.signs 7 0x32b632a6a3b5b2a5b3a45384a254)) = box11156_14_gram14_run32 := by decide +kernel

private theorem box11156_14_gram14_run : box11156_14_gram13_left.bind (run row11156Orientation.signs 39 0x32b632a6a3b5b2a5b3a45384a254b673a243b3425342b632b43254bab4a6b4a5b2a542a5b6a4b3a4a254a2634263a643a361326054bab4a6b6a48493a163a6436031a398a3949364614360434031) = box11156_14_gram14_run32 :=
  run_from_eq row11156Orientation.signs 32 7 0x32b632a6a3b5b2a5b3a45384a254b673a243b3425342b632b43254bab4a6b4a5b2a542a5b6a4b3a4a254a2634263a643a361326054bab4a6b6a48493a163a6436031a398a3949364614360434031 box11156_14_gram14_run0_eq (box11156_14_gram14_run32_eq)

def box11156_14_gram14 : Tree 12 := .close 39 0x32b632a6a3b5b2a5b3a45384a254b673a243b3425342b632b43254bab4a6b4a5b2a542a5b6a4b3a4a254a2634263a643a361326054bab4a6b6a48493a163a6436031a398a3949364614360434031
private theorem box11156_14_gram14_checked : box11156_14_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram14_run (by decide +kernel)

private def box11156_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram13_right.bind (run row11156Orientation.signs 32 0xa25454834263a243534284905340324054bab4a642a5b6a450a4a263a643a04390438043a34184903240a140a398b4a5a0849364849354634263904380434031))).map Grid.toRows)
private def box11156_14_gram15_run0 : Option (Grid 12) := box11156_14_gram15_run0Rows.map Grid.ofRows
private theorem box11156_14_gram15_run0_eq : (box11156_14_gram13_right.bind (run row11156Orientation.signs 32 0xa25454834263a243534284905340324054bab4a642a5b6a450a4a263a643a04390438043a34184903240a140a398b4a5a0849364849354634263904380434031)) = box11156_14_gram15_run0 := by decide +kernel

private theorem box11156_14_gram15_run : box11156_14_gram13_right.bind (run row11156Orientation.signs 32 0xa25454834263a243534284905340324054bab4a642a5b6a450a4a263a643a04390438043a34184903240a140a398b4a5a0849364849354634263904380434031) = box11156_14_gram15_run0 :=
  box11156_14_gram15_run0_eq

def box11156_14_gram15 : Tree 12 := .close 32 0xa25454834263a243534284905340324054bab4a642a5b6a450a4a263a643a04390438043a34184903240a140a398b4a5a0849364849354634263904380434031
private theorem box11156_14_gram15_checked : box11156_14_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram15_run (by decide +kernel)

def box11156_14_gram13 : Tree 12 := .split 9 0xa340a08484933260b4a59364546360436031 3 4 (38377063079357) box11156_14_gram14 box11156_14_gram15
private theorem box11156_14_gram13_checked : box11156_14_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram13_run box11156_14_gram13_left_eq box11156_14_gram13_right_eq box11156_14_gram14_checked box11156_14_gram15_checked

def box11156_14_gram11 : Tree 12 := .split 5 0xa0989031914390434031 3 6 (60040287769984) box11156_14_gram12 box11156_14_gram13
private theorem box11156_14_gram11_checked : box11156_14_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram11_run box11156_14_gram11_left_eq box11156_14_gram11_right_eq box11156_14_gram12_checked box11156_14_gram13_checked

private def box11156_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram10_right.bind (run row11156Orientation.signs 29 0x6432324042a5a243324042a5a243324042a5a243324042a5a243a341a140a398a0848490a340a098904380438490324093648493904390414031))).map Grid.toRows)
private def box11156_14_gram16_run0 : Option (Grid 12) := box11156_14_gram16_run0Rows.map Grid.ofRows
private theorem box11156_14_gram16_run0_eq : (box11156_14_gram10_right.bind (run row11156Orientation.signs 29 0x6432324042a5a243324042a5a243324042a5a243324042a5a243a341a140a398a0848490a340a098904380438490324093648493904390414031)) = box11156_14_gram16_run0 := by decide +kernel

private theorem box11156_14_gram16_run : box11156_14_gram10_right.bind (run row11156Orientation.signs 29 0x6432324042a5a243324042a5a243324042a5a243324042a5a243a341a140a398a0848490a340a098904380438490324093648493904390414031) = box11156_14_gram16_run0 :=
  box11156_14_gram16_run0_eq

def box11156_14_gram16 : Tree 12 := .close 29 0x6432324042a5a243324042a5a243324042a5a243324042a5a243a341a140a398a0848490a340a098904380438490324093648493904390414031
private theorem box11156_14_gram16_checked : box11156_14_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram16_run (by decide +kernel)

def box11156_14_gram10 : Tree 12 := .split 1 0x9364 3 4 (47975763900004) box11156_14_gram11 box11156_14_gram16
private theorem box11156_14_gram10_checked : box11156_14_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram10_run box11156_14_gram10_left_eq box11156_14_gram10_right_eq box11156_14_gram11_checked box11156_14_gram16_checked

def box11156_14_gram4 : Tree 12 := .split 0 0x0 3 6 (49619645932893) box11156_14_gram5 box11156_14_gram10
private theorem box11156_14_gram4_checked : box11156_14_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram4_run box11156_14_gram4_left_eq box11156_14_gram4_right_eq box11156_14_gram5_checked box11156_14_gram10_checked

private def box11156_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram3_right.bind (run row11156Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11156_14_gram17_run0 : Option (Grid 12) := box11156_14_gram17_run0Rows.map Grid.ofRows
private theorem box11156_14_gram17_run0_eq : (box11156_14_gram3_right.bind (run row11156Orientation.signs 1 0x4031)) = box11156_14_gram17_run0 := by decide +kernel

private theorem box11156_14_gram17_run : box11156_14_gram3_right.bind (run row11156Orientation.signs 1 0x4031) = box11156_14_gram17_run0 :=
  box11156_14_gram17_run0_eq

private def box11156_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram17_run0 0 0 3 6 (49619645932893) false).map Grid.toRows)
private def box11156_14_gram17_left : Option (Grid 12) := box11156_14_gram17_leftRows.map Grid.ofRows
private theorem box11156_14_gram17_left_eq : splitChild? row11156Orientation.signs box11156_14_gram17_run0 0 0 3 6 (49619645932893) false = box11156_14_gram17_left := by decide +kernel

private def box11156_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram17_run0 0 0 3 6 (49619645932893) true).map Grid.toRows)
private def box11156_14_gram17_right : Option (Grid 12) := box11156_14_gram17_rightRows.map Grid.ofRows
private theorem box11156_14_gram17_right_eq : splitChild? row11156Orientation.signs box11156_14_gram17_run0 0 0 3 6 (49619645932893) true = box11156_14_gram17_right := by decide +kernel

private theorem box11156_14_gram18_run : box11156_14_gram17_left.bind (run row11156Orientation.signs 0 0x0) = box11156_14_gram17_left :=
  run_from_zero row11156Orientation.signs 0 box11156_14_gram17_left

private def box11156_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram17_left 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11156_14_gram18_left : Option (Grid 12) := box11156_14_gram18_leftRows.map Grid.ofRows
private theorem box11156_14_gram18_left_eq : splitChild? row11156Orientation.signs box11156_14_gram17_left 0 0 3 4 (86370567182594) false = box11156_14_gram18_left := by decide +kernel

private def box11156_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram17_left 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11156_14_gram18_right : Option (Grid 12) := box11156_14_gram18_rightRows.map Grid.ofRows
private theorem box11156_14_gram18_right_eq : splitChild? row11156Orientation.signs box11156_14_gram17_left 0 0 3 4 (86370567182594) true = box11156_14_gram18_right := by decide +kernel

private def box11156_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram18_left.bind (run row11156Orientation.signs 20 0xa194918484a3a983a14391438143a3418490a140a398a08480438490a340a0989043936490414031))).map Grid.toRows)
private def box11156_14_gram19_run0 : Option (Grid 12) := box11156_14_gram19_run0Rows.map Grid.ofRows
private theorem box11156_14_gram19_run0_eq : (box11156_14_gram18_left.bind (run row11156Orientation.signs 20 0xa194918484a3a983a14391438143a3418490a140a398a08480438490a340a0989043936490414031)) = box11156_14_gram19_run0 := by decide +kernel

private theorem box11156_14_gram19_run : box11156_14_gram18_left.bind (run row11156Orientation.signs 20 0xa194918484a3a983a14391438143a3418490a140a398a08480438490a340a0989043936490414031) = box11156_14_gram19_run0 :=
  box11156_14_gram19_run0_eq

def box11156_14_gram19 : Tree 12 := .close 20 0xa194918484a3a983a14391438143a3418490a140a398a08480438490a340a0989043936490414031
private theorem box11156_14_gram19_checked : box11156_14_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram19_run (by decide +kernel)

private def box11156_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram18_right.bind (run row11156Orientation.signs 10 0xa394a983a341a163a64393a8a3989364a342a341))).map Grid.toRows)
private def box11156_14_gram20_run0 : Option (Grid 12) := box11156_14_gram20_run0Rows.map Grid.ofRows
private theorem box11156_14_gram20_run0_eq : (box11156_14_gram18_right.bind (run row11156Orientation.signs 10 0xa394a983a341a163a64393a8a3989364a342a341)) = box11156_14_gram20_run0 := by decide +kernel

private theorem box11156_14_gram20_run : box11156_14_gram18_right.bind (run row11156Orientation.signs 10 0xa394a983a341a163a64393a8a3989364a342a341) = box11156_14_gram20_run0 :=
  box11156_14_gram20_run0_eq

def box11156_14_gram20 : Tree 12 := .close 10 0xa394a983a341a163a64393a8a3989364a342a341
private theorem box11156_14_gram20_checked : box11156_14_gram20.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram20_run (by decide +kernel)

def box11156_14_gram18 : Tree 12 := .split 0 0x0 3 4 (86370567182594) box11156_14_gram19 box11156_14_gram20
private theorem box11156_14_gram18_checked : box11156_14_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram18_run box11156_14_gram18_left_eq box11156_14_gram18_right_eq box11156_14_gram19_checked box11156_14_gram20_checked

private def box11156_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram17_right.bind (run row11156Orientation.signs 2 0x93645463))).map Grid.toRows)
private def box11156_14_gram21_run0 : Option (Grid 12) := box11156_14_gram21_run0Rows.map Grid.ofRows
private theorem box11156_14_gram21_run0_eq : (box11156_14_gram17_right.bind (run row11156Orientation.signs 2 0x93645463)) = box11156_14_gram21_run0 := by decide +kernel

private theorem box11156_14_gram21_run : box11156_14_gram17_right.bind (run row11156Orientation.signs 2 0x93645463) = box11156_14_gram21_run0 :=
  box11156_14_gram21_run0_eq

private def box11156_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram21_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11156_14_gram21_left : Option (Grid 12) := box11156_14_gram21_leftRows.map Grid.ofRows
private theorem box11156_14_gram21_left_eq : splitChild? row11156Orientation.signs box11156_14_gram21_run0 0 0 3 4 (86370567182594) false = box11156_14_gram21_left := by decide +kernel

private def box11156_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram21_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11156_14_gram21_right : Option (Grid 12) := box11156_14_gram21_rightRows.map Grid.ofRows
private theorem box11156_14_gram21_right_eq : splitChild? row11156Orientation.signs box11156_14_gram21_run0 0 0 3 4 (86370567182594) true = box11156_14_gram21_right := by decide +kernel

private def box11156_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram21_left.bind (run row11156Orientation.signs 32 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062653260313240538661948493a2439243914386a993a884a34263a643a341324086a3a163a643a341a398a3425342a14293644263706365432143604340313240))).map Grid.toRows)
private def box11156_14_gram22_run0 : Option (Grid 12) := box11156_14_gram22_run0Rows.map Grid.ofRows
private theorem box11156_14_gram22_run0_eq : (box11156_14_gram21_left.bind (run row11156Orientation.signs 32 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062653260313240538661948493a2439243914386a993a884a34263a643a341324086a3a163a643a341a398a3425342a14293644263706365432143604340313240)) = box11156_14_gram22_run0 := by decide +kernel

private def box11156_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram22_run0.bind (run row11156Orientation.signs 24 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062))).map Grid.toRows)
private def box11156_14_gram22_run32 : Option (Grid 12) := box11156_14_gram22_run32Rows.map Grid.ofRows
private theorem box11156_14_gram22_run32_eq : (box11156_14_gram22_run0.bind (run row11156Orientation.signs 24 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062)) = box11156_14_gram22_run32 := by decide +kernel

private theorem box11156_14_gram22_run : box11156_14_gram21_left.bind (run row11156Orientation.signs 56 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062653260313240538661948493a2439243914386a993a884a34263a643a341324086a3a163a643a341a398a3425342a14293644263706365432143604340313240) = box11156_14_gram22_run32 :=
  run_from_eq row11156Orientation.signs 32 24 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062653260313240538661948493a2439243914386a993a884a34263a643a341324086a3a163a643a341a398a3425342a14293644263706365432143604340313240 box11156_14_gram22_run0_eq (box11156_14_gram22_run32_eq)

private def box11156_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram22_run32 0 0 3 6 (60040287769984) false).map Grid.toRows)
private def box11156_14_gram22_left : Option (Grid 12) := box11156_14_gram22_leftRows.map Grid.ofRows
private theorem box11156_14_gram22_left_eq : splitChild? row11156Orientation.signs box11156_14_gram22_run32 0 0 3 6 (60040287769984) false = box11156_14_gram22_left := by decide +kernel

private def box11156_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram22_run32 0 0 3 6 (60040287769984) true).map Grid.toRows)
private def box11156_14_gram22_right : Option (Grid 12) := box11156_14_gram22_rightRows.map Grid.ofRows
private theorem box11156_14_gram22_right_eq : splitChild? row11156Orientation.signs box11156_14_gram22_run32 0 0 3 6 (60040287769984) true = box11156_14_gram22_right := by decide +kernel

private def box11156_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram22_left.bind (run row11156Orientation.signs 8 0x64988496869486a384a3a643a3989364))).map Grid.toRows)
private def box11156_14_gram23_run0 : Option (Grid 12) := box11156_14_gram23_run0Rows.map Grid.ofRows
private theorem box11156_14_gram23_run0_eq : (box11156_14_gram22_left.bind (run row11156Orientation.signs 8 0x64988496869486a384a3a643a3989364)) = box11156_14_gram23_run0 := by decide +kernel

private theorem box11156_14_gram23_run : box11156_14_gram22_left.bind (run row11156Orientation.signs 8 0x64988496869486a384a3a643a3989364) = box11156_14_gram23_run0 :=
  box11156_14_gram23_run0_eq

def box11156_14_gram23 : Tree 12 := .close 8 0x64988496869486a384a3a643a3989364
private theorem box11156_14_gram23_checked : box11156_14_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram23_run (by decide +kernel)

private def box11156_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram22_right.bind (run row11156Orientation.signs 31 0xa6b3b6a3b673a643a3b2b372b6323240b376b2a5a25454a3b67372634263a243b342b63232405386b376b4a5b2a5b685a25454a3b6734263b3426532b840))).map Grid.toRows)
private def box11156_14_gram24_run0 : Option (Grid 12) := box11156_14_gram24_run0Rows.map Grid.ofRows
private theorem box11156_14_gram24_run0_eq : (box11156_14_gram22_right.bind (run row11156Orientation.signs 31 0xa6b3b6a3b673a643a3b2b372b6323240b376b2a5a25454a3b67372634263a243b342b63232405386b376b4a5b2a5b685a25454a3b6734263b3426532b840)) = box11156_14_gram24_run0 := by decide +kernel

private theorem box11156_14_gram24_run : box11156_14_gram22_right.bind (run row11156Orientation.signs 31 0xa6b3b6a3b673a643a3b2b372b6323240b376b2a5a25454a3b67372634263a243b342b63232405386b376b4a5b2a5b685a25454a3b6734263b3426532b840) = box11156_14_gram24_run0 :=
  box11156_14_gram24_run0_eq

def box11156_14_gram24 : Tree 12 := .close 31 0xa6b3b6a3b673a643a3b2b372b6323240b376b2a5a25454a3b67372634263a243b342b63232405386b376b4a5b2a5b685a25454a3b6734263b3426532b840
private theorem box11156_14_gram24_checked : box11156_14_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram24_run (by decide +kernel)

def box11156_14_gram22 : Tree 12 := .split 56 0x5386b4a5869454a3b073b342b042653284905386b4a5b2a5a25454a3b0738043b34265325386b4a58694849080439062653260313240538661948493a2439243914386a993a884a34263a643a341324086a3a163a643a341a398a3425342a14293644263706365432143604340313240 3 6 (60040287769984) box11156_14_gram23 box11156_14_gram24
private theorem box11156_14_gram22_checked : box11156_14_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram22_run box11156_14_gram22_left_eq box11156_14_gram22_right_eq box11156_14_gram23_checked box11156_14_gram24_checked

private def box11156_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram21_right.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b34253426042a34184903240a39892644263904393629062a132603132402140a398b4a593649264a2545463426365439243614321436043a3426032a34140313240))).map Grid.toRows)
private def box11156_14_gram25_run0 : Option (Grid 12) := box11156_14_gram25_run0Rows.map Grid.ofRows
private theorem box11156_14_gram25_run0_eq : (box11156_14_gram21_right.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b34253426042a34184903240a39892644263904393629062a132603132402140a398b4a593649264a2545463426365439243614321436043a3426032a34140313240)) = box11156_14_gram25_run0 := by decide +kernel

private def box11156_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram25_run0.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b342))).map Grid.toRows)
private def box11156_14_gram25_run32 : Option (Grid 12) := box11156_14_gram25_run32Rows.map Grid.ofRows
private theorem box11156_14_gram25_run32_eq : (box11156_14_gram25_run0.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b342)) = box11156_14_gram25_run32 := by decide +kernel

private def box11156_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram25_run32.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a34184903240))).map Grid.toRows)
private def box11156_14_gram25_run64 : Option (Grid 12) := box11156_14_gram25_run64Rows.map Grid.ofRows
private theorem box11156_14_gram25_run64_eq : (box11156_14_gram25_run32.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a34184903240)) = box11156_14_gram25_run64 := by decide +kernel

private def box11156_14_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram25_run64.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3))).map Grid.toRows)
private def box11156_14_gram25_run96 : Option (Grid 12) := box11156_14_gram25_run96Rows.map Grid.ofRows
private theorem box11156_14_gram25_run96_eq : (box11156_14_gram25_run64.bind (run row11156Orientation.signs 32 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3)) = box11156_14_gram25_run96 := by decide +kernel

private def box11156_14_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram25_run96.bind (run row11156Orientation.signs 22 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a8))).map Grid.toRows)
private def box11156_14_gram25_run128 : Option (Grid 12) := box11156_14_gram25_run128Rows.map Grid.ofRows
private theorem box11156_14_gram25_run128_eq : (box11156_14_gram25_run96.bind (run row11156Orientation.signs 22 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a8)) = box11156_14_gram25_run128 := by decide +kernel

private theorem box11156_14_gram25_run : box11156_14_gram21_right.bind (run row11156Orientation.signs 150 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b34253426042a34184903240a39892644263904393629062a132603132402140a398b4a593649264a2545463426365439243614321436043a3426032a34140313240) = box11156_14_gram25_run128 :=
  run_from_eq row11156Orientation.signs 32 118 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b34253426042a34184903240a39892644263904393629062a132603132402140a398b4a593649264a2545463426365439243614321436043a3426032a34140313240 box11156_14_gram25_run0_eq (run_from_eq row11156Orientation.signs 32 86 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b342 box11156_14_gram25_run32_eq (run_from_eq row11156Orientation.signs 32 54 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a34184903240 box11156_14_gram25_run64_eq (run_from_eq row11156Orientation.signs 32 22 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3 box11156_14_gram25_run96_eq (box11156_14_gram25_run128_eq))))

def box11156_14_gram25 : Tree 12 := .close 150 0x936232ba93a863b7b376b3a5b2a5b6858694a96484a392a3b673a653a253a943a8439362b3426532849093a85386b376b4a5b2a5b6858694a684a38484a354a3b673a253a943a843a243924380439062653260318490b84093a85386b376b3a5b6858694a3846184a96484a3b0739243814380439062b842b04265326031849093a8a3985386b4a5b3a58694a684618484a354a3a64392438243814380439362906260426532a3418490324093a8a398538686946094926484a3b07342637063904380439362906260426532a132a34184903240a14093a8a3989264a25484a34263a043804393629062b34253426042a34184903240a39892644263904393629062a132603132402140a398b4a593649264a2545463426365439243614321436043a3426032a34140313240
private theorem box11156_14_gram25_checked : box11156_14_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram25_run (by decide +kernel)

def box11156_14_gram21 : Tree 12 := .split 2 0x93645463 3 4 (86370567182594) box11156_14_gram22 box11156_14_gram25
private theorem box11156_14_gram21_checked : box11156_14_gram21.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram21_run box11156_14_gram21_left_eq box11156_14_gram21_right_eq box11156_14_gram22_checked box11156_14_gram25_checked

def box11156_14_gram17 : Tree 12 := .split 1 0x4031 3 6 (49619645932893) box11156_14_gram18 box11156_14_gram21
private theorem box11156_14_gram17_checked : box11156_14_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram17_run box11156_14_gram17_left_eq box11156_14_gram17_right_eq box11156_14_gram18_checked box11156_14_gram21_checked

def box11156_14_gram3 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11156_14_gram4 box11156_14_gram17
theorem box11156_14_gram3_checked : box11156_14_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram3_run box11156_14_gram3_left_eq box11156_14_gram3_right_eq box11156_14_gram4_checked box11156_14_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
