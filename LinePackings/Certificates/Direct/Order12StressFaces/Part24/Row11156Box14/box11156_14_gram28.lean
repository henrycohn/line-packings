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
private theorem box11156_14_gram28_run : box11156_14_gram27_left.bind (run row11156Orientation.signs 0 0x0) = box11156_14_gram27_left :=
  run_from_zero row11156Orientation.signs 0 box11156_14_gram27_left

private def box11156_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram27_left 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11156_14_gram28_left : Option (Grid 12) := box11156_14_gram28_leftRows.map Grid.ofRows
private theorem box11156_14_gram28_left_eq : splitChild? row11156Orientation.signs box11156_14_gram27_left 0 0 3 4 (47975763900004) false = box11156_14_gram28_left := by decide +kernel

private def box11156_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram27_left 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11156_14_gram28_right : Option (Grid 12) := box11156_14_gram28_rightRows.map Grid.ofRows
private theorem box11156_14_gram28_right_eq : splitChild? row11156Orientation.signs box11156_14_gram27_left 0 0 3 4 (47975763900004) true = box11156_14_gram28_right := by decide +kernel

private def box11156_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram28_left.bind (run row11156Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11156_14_gram29_run0 : Option (Grid 12) := box11156_14_gram29_run0Rows.map Grid.ofRows
private theorem box11156_14_gram29_run0_eq : (box11156_14_gram28_left.bind (run row11156Orientation.signs 1 0x4031)) = box11156_14_gram29_run0 := by decide +kernel

private theorem box11156_14_gram29_run : box11156_14_gram28_left.bind (run row11156Orientation.signs 1 0x4031) = box11156_14_gram29_run0 :=
  box11156_14_gram29_run0_eq

private def box11156_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram29_run0 0 0 3 6 (80881571444167) false).map Grid.toRows)
private def box11156_14_gram29_left : Option (Grid 12) := box11156_14_gram29_leftRows.map Grid.ofRows
private theorem box11156_14_gram29_left_eq : splitChild? row11156Orientation.signs box11156_14_gram29_run0 0 0 3 6 (80881571444167) false = box11156_14_gram29_left := by decide +kernel

private def box11156_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram29_run0 0 0 3 6 (80881571444167) true).map Grid.toRows)
private def box11156_14_gram29_right : Option (Grid 12) := box11156_14_gram29_rightRows.map Grid.ofRows
private theorem box11156_14_gram29_right_eq : splitChild? row11156Orientation.signs box11156_14_gram29_run0 0 0 3 6 (80881571444167) true = box11156_14_gram29_right := by decide +kernel

private def box11156_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram29_left.bind (run row11156Orientation.signs 12 0xa084a09884937063904390316031b4a59364546361436043))).map Grid.toRows)
private def box11156_14_gram30_run0 : Option (Grid 12) := box11156_14_gram30_run0Rows.map Grid.ofRows
private theorem box11156_14_gram30_run0_eq : (box11156_14_gram29_left.bind (run row11156Orientation.signs 12 0xa084a09884937063904390316031b4a59364546361436043)) = box11156_14_gram30_run0 := by decide +kernel

private theorem box11156_14_gram30_run : box11156_14_gram29_left.bind (run row11156Orientation.signs 12 0xa084a09884937063904390316031b4a59364546361436043) = box11156_14_gram30_run0 :=
  box11156_14_gram30_run0_eq

private def box11156_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram30_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11156_14_gram30_left : Option (Grid 12) := box11156_14_gram30_leftRows.map Grid.ofRows
private theorem box11156_14_gram30_left_eq : splitChild? row11156Orientation.signs box11156_14_gram30_run0 0 0 3 4 (38377063079357) false = box11156_14_gram30_left := by decide +kernel

private def box11156_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram30_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11156_14_gram30_right : Option (Grid 12) := box11156_14_gram30_rightRows.map Grid.ofRows
private theorem box11156_14_gram30_right_eq : splitChild? row11156Orientation.signs box11156_14_gram30_run0 0 0 3 4 (38377063079357) true = box11156_14_gram30_right := by decide +kernel

private def box11156_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram30_left.bind (run row11156Orientation.signs 32 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154bab4a6b4a5b2a5b6a4b3a4a164a254a643a2438243a36154bab4a6b6a4a1644263a6433260a39884936031a340936461436043a3414031))).map Grid.toRows)
private def box11156_14_gram31_run0 : Option (Grid 12) := box11156_14_gram31_run0Rows.map Grid.ofRows
private theorem box11156_14_gram31_run0_eq : (box11156_14_gram30_left.bind (run row11156Orientation.signs 32 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154bab4a6b4a5b2a5b6a4b3a4a164a254a643a2438243a36154bab4a6b6a4a1644263a6433260a39884936031a340936461436043a3414031)) = box11156_14_gram31_run0 := by decide +kernel

private def box11156_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram31_run0.bind (run row11156Orientation.signs 32 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673))).map Grid.toRows)
private def box11156_14_gram31_run32 : Option (Grid 12) := box11156_14_gram31_run32Rows.map Grid.ofRows
private theorem box11156_14_gram31_run32_eq : (box11156_14_gram31_run0.bind (run row11156Orientation.signs 32 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673)) = box11156_14_gram31_run32 := by decide +kernel

private def box11156_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram31_run32.bind (run row11156Orientation.signs 3 0x805484938043))).map Grid.toRows)
private def box11156_14_gram31_run64 : Option (Grid 12) := box11156_14_gram31_run64Rows.map Grid.ofRows
private theorem box11156_14_gram31_run64_eq : (box11156_14_gram31_run32.bind (run row11156Orientation.signs 3 0x805484938043)) = box11156_14_gram31_run64 := by decide +kernel

private theorem box11156_14_gram31_run : box11156_14_gram30_left.bind (run row11156Orientation.signs 67 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154bab4a6b4a5b2a5b6a4b3a4a164a254a643a2438243a36154bab4a6b6a4a1644263a6433260a39884936031a340936461436043a3414031) = box11156_14_gram31_run64 :=
  run_from_eq row11156Orientation.signs 32 35 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154bab4a6b4a5b2a5b6a4b3a4a164a254a643a2438243a36154bab4a6b6a4a1644263a6433260a39884936031a340936461436043a3414031 box11156_14_gram31_run0_eq (run_from_eq row11156Orientation.signs 32 3 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673 box11156_14_gram31_run32_eq (box11156_14_gram31_run64_eq))

def box11156_14_gram31 : Tree 12 := .close 67 0x80548493804350435062403154ba439884b5b4a5b48565a4538454bab4a5b48554bab4a5b48554bab4a5b485b84254bab4a6b4a5b673b34254bab4a6b4a5b2a5b3a4a254b673a643a243b342a36154bab4a6b4a5b2a5b6a4b3a4a164a254a643a2438243a36154bab4a6b6a4a1644263a6433260a39884936031a340936461436043a3414031
private theorem box11156_14_gram31_checked : box11156_14_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram31_run (by decide +kernel)

private def box11156_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram30_right.bind (run row11156Orientation.signs 31 0x42b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398b4a5a08493647463546380434031a3407430))).map Grid.toRows)
private def box11156_14_gram32_run0 : Option (Grid 12) := box11156_14_gram32_run0Rows.map Grid.ofRows
private theorem box11156_14_gram32_run0_eq : (box11156_14_gram30_right.bind (run row11156Orientation.signs 31 0x42b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398b4a5a08493647463546380434031a3407430)) = box11156_14_gram32_run0 := by decide +kernel

private theorem box11156_14_gram32_run : box11156_14_gram30_right.bind (run row11156Orientation.signs 31 0x42b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398b4a5a08493647463546380434031a3407430) = box11156_14_gram32_run0 :=
  box11156_14_gram32_run0_eq

def box11156_14_gram32 : Tree 12 := .close 31 0x42b7b4a5b2a542a5a25472634263a243b432324054bab4a6b2a542a5b673a643a243b342a3413240a140a398b4a5a08493647463546380434031a3407430
private theorem box11156_14_gram32_checked : box11156_14_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram32_run (by decide +kernel)

def box11156_14_gram30 : Tree 12 := .split 12 0xa084a09884937063904390316031b4a59364546361436043 3 4 (38377063079357) box11156_14_gram31 box11156_14_gram32
private theorem box11156_14_gram30_checked : box11156_14_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram30_run box11156_14_gram30_left_eq box11156_14_gram30_right_eq box11156_14_gram31_checked box11156_14_gram32_checked

private def box11156_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram29_right.bind (run row11156Orientation.signs 5 0x7163a098904390319364))).map Grid.toRows)
private def box11156_14_gram33_run0 : Option (Grid 12) := box11156_14_gram33_run0Rows.map Grid.ofRows
private theorem box11156_14_gram33_run0_eq : (box11156_14_gram29_right.bind (run row11156Orientation.signs 5 0x7163a098904390319364)) = box11156_14_gram33_run0 := by decide +kernel

private theorem box11156_14_gram33_run : box11156_14_gram29_right.bind (run row11156Orientation.signs 5 0x7163a098904390319364) = box11156_14_gram33_run0 :=
  box11156_14_gram33_run0_eq

private def box11156_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram33_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11156_14_gram33_left : Option (Grid 12) := box11156_14_gram33_leftRows.map Grid.ofRows
private theorem box11156_14_gram33_left_eq : splitChild? row11156Orientation.signs box11156_14_gram33_run0 0 0 3 4 (38377063079357) false = box11156_14_gram33_left := by decide +kernel

private def box11156_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram33_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11156_14_gram33_right : Option (Grid 12) := box11156_14_gram33_rightRows.map Grid.ofRows
private theorem box11156_14_gram33_right_eq : splitChild? row11156Orientation.signs box11156_14_gram33_run0 0 0 3 4 (38377063079357) true = box11156_14_gram33_right := by decide +kernel

private def box11156_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram33_left.bind (run row11156Orientation.signs 11 0xa398a364a67493649164746391436143a34174314031))).map Grid.toRows)
private def box11156_14_gram34_run0 : Option (Grid 12) := box11156_14_gram34_run0Rows.map Grid.ofRows
private theorem box11156_14_gram34_run0_eq : (box11156_14_gram33_left.bind (run row11156Orientation.signs 11 0xa398a364a67493649164746391436143a34174314031)) = box11156_14_gram34_run0 := by decide +kernel

private theorem box11156_14_gram34_run : box11156_14_gram33_left.bind (run row11156Orientation.signs 11 0xa398a364a67493649164746391436143a34174314031) = box11156_14_gram34_run0 :=
  box11156_14_gram34_run0_eq

private def box11156_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram34_run0 0 0 3 6 (86091892362713) false).map Grid.toRows)
private def box11156_14_gram34_left : Option (Grid 12) := box11156_14_gram34_leftRows.map Grid.ofRows
private theorem box11156_14_gram34_left_eq : splitChild? row11156Orientation.signs box11156_14_gram34_run0 0 0 3 6 (86091892362713) false = box11156_14_gram34_left := by decide +kernel

private def box11156_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram34_run0 0 0 3 6 (86091892362713) true).map Grid.toRows)
private def box11156_14_gram34_right : Option (Grid 12) := box11156_14_gram34_rightRows.map Grid.ofRows
private theorem box11156_14_gram34_right_eq : splitChild? row11156Orientation.signs box11156_14_gram34_run0 0 0 3 6 (86091892362713) true = box11156_14_gram34_right := by decide +kernel

private def box11156_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram34_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b67454bab4a6b4a5b67454bab4a6b4a5b674a643a3615361326054bab4a651a4a384b674a16484934263a643a361726160313260a398b4a59364a16474635463a643614360436031))).map Grid.toRows)
private def box11156_14_gram35_run0 : Option (Grid 12) := box11156_14_gram35_run0Rows.map Grid.ofRows
private theorem box11156_14_gram35_run0_eq : (box11156_14_gram34_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b67454bab4a6b4a5b67454bab4a6b4a5b674a643a3615361326054bab4a651a4a384b674a16484934263a643a361726160313260a398b4a59364a16474635463a643614360436031)) = box11156_14_gram35_run0 := by decide +kernel

private def box11156_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram35_run0.bind (run row11156Orientation.signs 7 0x54bab4a6b4a5b67454bab4a6b4a5))).map Grid.toRows)
private def box11156_14_gram35_run32 : Option (Grid 12) := box11156_14_gram35_run32Rows.map Grid.ofRows
private theorem box11156_14_gram35_run32_eq : (box11156_14_gram35_run0.bind (run row11156Orientation.signs 7 0x54bab4a6b4a5b67454bab4a6b4a5)) = box11156_14_gram35_run32 := by decide +kernel

private theorem box11156_14_gram35_run : box11156_14_gram34_left.bind (run row11156Orientation.signs 39 0x54bab4a6b4a5b67454bab4a6b4a5b67454bab4a6b4a5b674a643a3615361326054bab4a651a4a384b674a16484934263a643a361726160313260a398b4a59364a16474635463a643614360436031) = box11156_14_gram35_run32 :=
  run_from_eq row11156Orientation.signs 32 7 0x54bab4a6b4a5b67454bab4a6b4a5b67454bab4a6b4a5b674a643a3615361326054bab4a651a4a384b674a16484934263a643a361726160313260a398b4a59364a16474635463a643614360436031 box11156_14_gram35_run0_eq (box11156_14_gram35_run32_eq)

private def box11156_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram35_run32 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11156_14_gram35_left : Option (Grid 12) := box11156_14_gram35_leftRows.map Grid.ofRows
private theorem box11156_14_gram35_left_eq : splitChild? row11156Orientation.signs box11156_14_gram35_run32 0 0 3 4 (33577712669033) false = box11156_14_gram35_left := by decide +kernel

private def box11156_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram35_run32 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11156_14_gram35_right : Option (Grid 12) := box11156_14_gram35_rightRows.map Grid.ofRows
private theorem box11156_14_gram35_right_eq : splitChild? row11156Orientation.signs box11156_14_gram35_run32 0 0 3 4 (33577712669033) true = box11156_14_gram35_right := by decide +kernel

private def box11156_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram35_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b673726342637063a643a24382435143b342a361726160313260324054baa398b4a6b4a5b2a5b3a4a384b674b1749364a2548493746342637163a643a243614360434031))).map Grid.toRows)
private def box11156_14_gram36_run0 : Option (Grid 12) := box11156_14_gram36_run0Rows.map Grid.ofRows
private theorem box11156_14_gram36_run0_eq : (box11156_14_gram35_left.bind (run row11156Orientation.signs 32 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b673726342637063a643a24382435143b342a361726160313260324054baa398b4a6b4a5b2a5b3a4a384b674b1749364a2548493746342637163a643a243614360434031)) = box11156_14_gram36_run0 := by decide +kernel

private def box11156_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram36_run0.bind (run row11156Orientation.signs 26 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b6737263))).map Grid.toRows)
private def box11156_14_gram36_run32 : Option (Grid 12) := box11156_14_gram36_run32Rows.map Grid.ofRows
private theorem box11156_14_gram36_run32_eq : (box11156_14_gram36_run0.bind (run row11156Orientation.signs 26 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b6737263)) = box11156_14_gram36_run32 := by decide +kernel

private theorem box11156_14_gram36_run : box11156_14_gram35_left.bind (run row11156Orientation.signs 58 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b673726342637063a643a24382435143b342a361726160313260324054baa398b4a6b4a5b2a5b3a4a384b674b1749364a2548493746342637163a643a243614360434031) = box11156_14_gram36_run32 :=
  run_from_eq row11156Orientation.signs 32 26 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b673726342637063a643a24382435143b342a361726160313260324054baa398b4a6b4a5b2a5b3a4a384b674b1749364a2548493746342637163a643a243614360434031 box11156_14_gram36_run0_eq (box11156_14_gram36_run32_eq)

def box11156_14_gram36 : Tree 12 := .close 58 0x21b7b176b2a5b685a25472638643a243b842b142a36165212170326065ba54bab1a6b4a5b2a551a4a384a164a2548493b673726342637063a643a24382435143b342a361726160313260324054baa398b4a6b4a5b2a5b3a4a384b674b1749364a2548493746342637163a643a243614360434031
private theorem box11156_14_gram36_checked : box11156_14_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram36_run (by decide +kernel)

private def box11156_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram35_right.bind (run row11156Orientation.signs 32 0x42b7b4a6b2a5b685a254b67372634263a6438643a243b342652121707260b840324054bab4a6b4a5b2a551a4a384b674a164a2548493b0737463426351637063a6436543a243614380436043b342a3414031))).map Grid.toRows)
private def box11156_14_gram37_run0 : Option (Grid 12) := box11156_14_gram37_run0Rows.map Grid.ofRows
private theorem box11156_14_gram37_run0_eq : (box11156_14_gram35_right.bind (run row11156Orientation.signs 32 0x42b7b4a6b2a5b685a254b67372634263a6438643a243b342652121707260b840324054bab4a6b4a5b2a551a4a384b674a164a2548493b0737463426351637063a6436543a243614380436043b342a3414031)) = box11156_14_gram37_run0 := by decide +kernel

private def box11156_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram37_run0.bind (run row11156Orientation.signs 9 0x42b7b4a6b2a5b685a254b67372634263a643))).map Grid.toRows)
private def box11156_14_gram37_run32 : Option (Grid 12) := box11156_14_gram37_run32Rows.map Grid.ofRows
private theorem box11156_14_gram37_run32_eq : (box11156_14_gram37_run0.bind (run row11156Orientation.signs 9 0x42b7b4a6b2a5b685a254b67372634263a643)) = box11156_14_gram37_run32 := by decide +kernel

private theorem box11156_14_gram37_run : box11156_14_gram35_right.bind (run row11156Orientation.signs 41 0x42b7b4a6b2a5b685a254b67372634263a6438643a243b342652121707260b840324054bab4a6b4a5b2a551a4a384b674a164a2548493b0737463426351637063a6436543a243614380436043b342a3414031) = box11156_14_gram37_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0x42b7b4a6b2a5b685a254b67372634263a6438643a243b342652121707260b840324054bab4a6b4a5b2a551a4a384b674a164a2548493b0737463426351637063a6436543a243614380436043b342a3414031 box11156_14_gram37_run0_eq (box11156_14_gram37_run32_eq)

def box11156_14_gram37 : Tree 12 := .close 41 0x42b7b4a6b2a5b685a254b67372634263a6438643a243b342652121707260b840324054bab4a6b4a5b2a551a4a384b674a164a2548493b0737463426351637063a6436543a243614380436043b342a3414031
private theorem box11156_14_gram37_checked : box11156_14_gram37.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram37_run (by decide +kernel)

def box11156_14_gram35 : Tree 12 := .split 39 0x54bab4a6b4a5b67454bab4a6b4a5b67454bab4a6b4a5b674a643a3615361326054bab4a651a4a384b674a16484934263a643a361726160313260a398b4a59364a16474635463a643614360436031 3 4 (33577712669033) box11156_14_gram36 box11156_14_gram37
private theorem box11156_14_gram35_checked : box11156_14_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram35_run box11156_14_gram35_left_eq box11156_14_gram35_right_eq box11156_14_gram36_checked box11156_14_gram37_checked

private def box11156_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram34_right.bind (run row11156Orientation.signs 15 0xa16487907063a6439043726190316031b4a5976493647463546361436043))).map Grid.toRows)
private def box11156_14_gram38_run0 : Option (Grid 12) := box11156_14_gram38_run0Rows.map Grid.ofRows
private theorem box11156_14_gram38_run0_eq : (box11156_14_gram34_right.bind (run row11156Orientation.signs 15 0xa16487907063a6439043726190316031b4a5976493647463546361436043)) = box11156_14_gram38_run0 := by decide +kernel

private theorem box11156_14_gram38_run : box11156_14_gram34_right.bind (run row11156Orientation.signs 15 0xa16487907063a6439043726190316031b4a5976493647463546361436043) = box11156_14_gram38_run0 :=
  box11156_14_gram38_run0_eq

private def box11156_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram38_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11156_14_gram38_left : Option (Grid 12) := box11156_14_gram38_leftRows.map Grid.ofRows
private theorem box11156_14_gram38_left_eq : splitChild? row11156Orientation.signs box11156_14_gram38_run0 0 0 3 4 (33577712669033) false = box11156_14_gram38_left := by decide +kernel

private def box11156_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram38_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11156_14_gram38_right : Option (Grid 12) := box11156_14_gram38_rightRows.map Grid.ofRows
private theorem box11156_14_gram38_right_eq : splitChild? row11156Orientation.signs box11156_14_gram38_run0 0 0 3 4 (33577712669033) true = box11156_14_gram38_right := by decide +kernel

private def box11156_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram38_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254b8738763a6438643a243b3426521217051a4a384a1648493726342637063a6437261326160313260a340a384a084936484937463516365438143614360434031))).map Grid.toRows)
private def box11156_14_gram39_run0 : Option (Grid 12) := box11156_14_gram39_run0Rows.map Grid.ofRows
private theorem box11156_14_gram39_run0_eq : (box11156_14_gram38_left.bind (run row11156Orientation.signs 32 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254b8738763a6438643a243b3426521217051a4a384a1648493726342637063a6437261326160313260a340a384a084936484937463516365438143614360434031)) = box11156_14_gram39_run0 := by decide +kernel

private def box11156_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram39_run0.bind (run row11156Orientation.signs 18 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254))).map Grid.toRows)
private def box11156_14_gram39_run32 : Option (Grid 12) := box11156_14_gram39_run32Rows.map Grid.ofRows
private theorem box11156_14_gram39_run32_eq : (box11156_14_gram39_run0.bind (run row11156Orientation.signs 18 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254)) = box11156_14_gram39_run32 := by decide +kernel

private theorem box11156_14_gram39_run : box11156_14_gram38_left.bind (run row11156Orientation.signs 50 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254b8738763a6438643a243b3426521217051a4a384a1648493726342637063a6437261326160313260a340a384a084936484937463516365438143614360434031) = box11156_14_gram39_run32 :=
  run_from_eq row11156Orientation.signs 32 18 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254b8738763a6438643a243b3426521217051a4a384a1648493726342637063a6437261326160313260a340a384a084936484937463516365438143614360434031 box11156_14_gram39_run0_eq (box11156_14_gram39_run32_eq)

def box11156_14_gram39 : Tree 12 := .close 50 0x42b7b476b4a5b2a5b68565a4a254b873b342652154ba5186b476b2a5b68551a4a164a254b8738763a6438643a243b3426521217051a4a384a1648493726342637063a6437261326160313260a340a384a084936484937463516365438143614360434031
private theorem box11156_14_gram39_checked : box11156_14_gram39.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram39_run (by decide +kernel)

private def box11156_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram38_right.bind (run row11156Orientation.signs 32 0x43626342324042b7b476b2a542a5b685a254b8738763726342638643a243b34272616521217072603240b4a551a4a384a16484937463546351637063a643654361436043a3414031))).map Grid.toRows)
private def box11156_14_gram40_run0 : Option (Grid 12) := box11156_14_gram40_run0Rows.map Grid.ofRows
private theorem box11156_14_gram40_run0_eq : (box11156_14_gram38_right.bind (run row11156Orientation.signs 32 0x43626342324042b7b476b2a542a5b685a254b8738763726342638643a243b34272616521217072603240b4a551a4a384a16484937463546351637063a643654361436043a3414031)) = box11156_14_gram40_run0 := by decide +kernel

private def box11156_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram40_run0.bind (run row11156Orientation.signs 4 0x43626342324042b7))).map Grid.toRows)
private def box11156_14_gram40_run32 : Option (Grid 12) := box11156_14_gram40_run32Rows.map Grid.ofRows
private theorem box11156_14_gram40_run32_eq : (box11156_14_gram40_run0.bind (run row11156Orientation.signs 4 0x43626342324042b7)) = box11156_14_gram40_run32 := by decide +kernel

private theorem box11156_14_gram40_run : box11156_14_gram38_right.bind (run row11156Orientation.signs 36 0x43626342324042b7b476b2a542a5b685a254b8738763726342638643a243b34272616521217072603240b4a551a4a384a16484937463546351637063a643654361436043a3414031) = box11156_14_gram40_run32 :=
  run_from_eq row11156Orientation.signs 32 4 0x43626342324042b7b476b2a542a5b685a254b8738763726342638643a243b34272616521217072603240b4a551a4a384a16484937463546351637063a643654361436043a3414031 box11156_14_gram40_run0_eq (box11156_14_gram40_run32_eq)

def box11156_14_gram40 : Tree 12 := .close 36 0x43626342324042b7b476b2a542a5b685a254b8738763726342638643a243b34272616521217072603240b4a551a4a384a16484937463546351637063a643654361436043a3414031
private theorem box11156_14_gram40_checked : box11156_14_gram40.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram40_run (by decide +kernel)

def box11156_14_gram38 : Tree 12 := .split 15 0xa16487907063a6439043726190316031b4a5976493647463546361436043 3 4 (33577712669033) box11156_14_gram39 box11156_14_gram40
private theorem box11156_14_gram38_checked : box11156_14_gram38.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram38_run box11156_14_gram38_left_eq box11156_14_gram38_right_eq box11156_14_gram39_checked box11156_14_gram40_checked

def box11156_14_gram34 : Tree 12 := .split 11 0xa398a364a67493649164746391436143a34174314031 3 6 (86091892362713) box11156_14_gram35 box11156_14_gram38
private theorem box11156_14_gram34_checked : box11156_14_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram34_run box11156_14_gram34_left_eq box11156_14_gram34_right_eq box11156_14_gram35_checked box11156_14_gram38_checked

private def box11156_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram33_right.bind (run row11156Orientation.signs 32 0x436242312130432042b732b7b476b376b2a5a254b67372634263a243b342b6323240b2a542a5a243b3427261a341a140a3986194a084a2548493746342639143a34032407430b4a593645463706360434031))).map Grid.toRows)
private def box11156_14_gram41_run0 : Option (Grid 12) := box11156_14_gram41_run0Rows.map Grid.ofRows
private theorem box11156_14_gram41_run0_eq : (box11156_14_gram33_right.bind (run row11156Orientation.signs 32 0x436242312130432042b732b7b476b376b2a5a254b67372634263a243b342b6323240b2a542a5a243b3427261a341a140a3986194a084a2548493746342639143a34032407430b4a593645463706360434031)) = box11156_14_gram41_run0 := by decide +kernel

private def box11156_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram41_run0.bind (run row11156Orientation.signs 9 0x436242312130432042b732b7b476b376b2a5))).map Grid.toRows)
private def box11156_14_gram41_run32 : Option (Grid 12) := box11156_14_gram41_run32Rows.map Grid.ofRows
private theorem box11156_14_gram41_run32_eq : (box11156_14_gram41_run0.bind (run row11156Orientation.signs 9 0x436242312130432042b732b7b476b376b2a5)) = box11156_14_gram41_run32 := by decide +kernel

private theorem box11156_14_gram41_run : box11156_14_gram33_right.bind (run row11156Orientation.signs 41 0x436242312130432042b732b7b476b376b2a5a254b67372634263a243b342b6323240b2a542a5a243b3427261a341a140a3986194a084a2548493746342639143a34032407430b4a593645463706360434031) = box11156_14_gram41_run32 :=
  run_from_eq row11156Orientation.signs 32 9 0x436242312130432042b732b7b476b376b2a5a254b67372634263a243b342b6323240b2a542a5a243b3427261a341a140a3986194a084a2548493746342639143a34032407430b4a593645463706360434031 box11156_14_gram41_run0_eq (box11156_14_gram41_run32_eq)

def box11156_14_gram41 : Tree 12 := .close 41 0x436242312130432042b732b7b476b376b2a5a254b67372634263a243b342b6323240b2a542a5a243b3427261a341a140a3986194a084a2548493746342639143a34032407430b4a593645463706360434031
private theorem box11156_14_gram41_checked : box11156_14_gram41.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram41_run (by decide +kernel)

def box11156_14_gram33 : Tree 12 := .split 5 0x7163a098904390319364 3 4 (38377063079357) box11156_14_gram34 box11156_14_gram41
private theorem box11156_14_gram33_checked : box11156_14_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram33_run box11156_14_gram33_left_eq box11156_14_gram33_right_eq box11156_14_gram34_checked box11156_14_gram41_checked

def box11156_14_gram29 : Tree 12 := .split 1 0x4031 3 6 (80881571444167) box11156_14_gram30 box11156_14_gram33
private theorem box11156_14_gram29_checked : box11156_14_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram29_run box11156_14_gram29_left_eq box11156_14_gram29_right_eq box11156_14_gram30_checked box11156_14_gram33_checked

private def box11156_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram28_right.bind (run row11156Orientation.signs 5 0x74307063604390414031))).map Grid.toRows)
private def box11156_14_gram42_run0 : Option (Grid 12) := box11156_14_gram42_run0Rows.map Grid.ofRows
private theorem box11156_14_gram42_run0_eq : (box11156_14_gram28_right.bind (run row11156Orientation.signs 5 0x74307063604390414031)) = box11156_14_gram42_run0 := by decide +kernel

private theorem box11156_14_gram42_run : box11156_14_gram28_right.bind (run row11156Orientation.signs 5 0x74307063604390414031) = box11156_14_gram42_run0 :=
  box11156_14_gram42_run0_eq

private def box11156_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram42_run0 0 0 3 6 (80881571444167) false).map Grid.toRows)
private def box11156_14_gram42_left : Option (Grid 12) := box11156_14_gram42_leftRows.map Grid.ofRows
private theorem box11156_14_gram42_left_eq : splitChild? row11156Orientation.signs box11156_14_gram42_run0 0 0 3 6 (80881571444167) false = box11156_14_gram42_left := by decide +kernel

private def box11156_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram42_run0 0 0 3 6 (80881571444167) true).map Grid.toRows)
private def box11156_14_gram42_right : Option (Grid 12) := box11156_14_gram42_rightRows.map Grid.ofRows
private theorem box11156_14_gram42_right_eq : splitChild? row11156Orientation.signs box11156_14_gram42_run0 0 0 3 6 (80881571444167) true = box11156_14_gram42_right := by decide +kernel

private def box11156_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram42_left.bind (run row11156Orientation.signs 14 0xb2a5a243a398a340a098a2548043a341324084939043b4a593645463))).map Grid.toRows)
private def box11156_14_gram43_run0 : Option (Grid 12) := box11156_14_gram43_run0Rows.map Grid.ofRows
private theorem box11156_14_gram43_run0_eq : (box11156_14_gram42_left.bind (run row11156Orientation.signs 14 0xb2a5a243a398a340a098a2548043a341324084939043b4a593645463)) = box11156_14_gram43_run0 := by decide +kernel

private theorem box11156_14_gram43_run : box11156_14_gram42_left.bind (run row11156Orientation.signs 14 0xb2a5a243a398a340a098a2548043a341324084939043b4a593645463) = box11156_14_gram43_run0 :=
  box11156_14_gram43_run0_eq

private def box11156_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram43_run0 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11156_14_gram43_left : Option (Grid 12) := box11156_14_gram43_leftRows.map Grid.ofRows
private theorem box11156_14_gram43_left_eq : splitChild? row11156Orientation.signs box11156_14_gram43_run0 0 0 3 4 (57574464720651) false = box11156_14_gram43_left := by decide +kernel

private def box11156_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram43_run0 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11156_14_gram43_right : Option (Grid 12) := box11156_14_gram43_rightRows.map Grid.ofRows
private theorem box11156_14_gram43_right_eq : splitChild? row11156Orientation.signs box11156_14_gram43_run0 0 0 3 4 (57574464720651) true = box11156_14_gram43_right := by decide +kernel

private def box11156_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram43_left.bind (run row11156Orientation.signs 19 0x42b7b4a5b2a542a5a25472634263a243b432324054baa398936474634263b432a34140313240))).map Grid.toRows)
private def box11156_14_gram44_run0 : Option (Grid 12) := box11156_14_gram44_run0Rows.map Grid.ofRows
private theorem box11156_14_gram44_run0_eq : (box11156_14_gram43_left.bind (run row11156Orientation.signs 19 0x42b7b4a5b2a542a5a25472634263a243b432324054baa398936474634263b432a34140313240)) = box11156_14_gram44_run0 := by decide +kernel

private theorem box11156_14_gram44_run : box11156_14_gram43_left.bind (run row11156Orientation.signs 19 0x42b7b4a5b2a542a5a25472634263a243b432324054baa398936474634263b432a34140313240) = box11156_14_gram44_run0 :=
  box11156_14_gram44_run0_eq

def box11156_14_gram44 : Tree 12 := .close 19 0x42b7b4a5b2a542a5a25472634263a243b432324054baa398936474634263b432a34140313240
private theorem box11156_14_gram44_checked : box11156_14_gram44.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram44_run (by decide +kernel)

private def box11156_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram43_right.bind (run row11156Orientation.signs 17 0x32b7b376b2a5a254b67372634263a243b342b6323240b4a5b2a5a254546342634031))).map Grid.toRows)
private def box11156_14_gram45_run0 : Option (Grid 12) := box11156_14_gram45_run0Rows.map Grid.ofRows
private theorem box11156_14_gram45_run0_eq : (box11156_14_gram43_right.bind (run row11156Orientation.signs 17 0x32b7b376b2a5a254b67372634263a243b342b6323240b4a5b2a5a254546342634031)) = box11156_14_gram45_run0 := by decide +kernel

private theorem box11156_14_gram45_run : box11156_14_gram43_right.bind (run row11156Orientation.signs 17 0x32b7b376b2a5a254b67372634263a243b342b6323240b4a5b2a5a254546342634031) = box11156_14_gram45_run0 :=
  box11156_14_gram45_run0_eq

def box11156_14_gram45 : Tree 12 := .close 17 0x32b7b376b2a5a254b67372634263a243b342b6323240b4a5b2a5a254546342634031
private theorem box11156_14_gram45_checked : box11156_14_gram45.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram45_run (by decide +kernel)

def box11156_14_gram43 : Tree 12 := .split 14 0xb2a5a243a398a340a098a2548043a341324084939043b4a593645463 3 4 (57574464720651) box11156_14_gram44 box11156_14_gram45
private theorem box11156_14_gram43_checked : box11156_14_gram43.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram43_run box11156_14_gram43_left_eq box11156_14_gram43_right_eq box11156_14_gram44_checked box11156_14_gram45_checked

private def box11156_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram42_right.bind (run row11156Orientation.signs 5 0xa34242633240b4a55463))).map Grid.toRows)
private def box11156_14_gram46_run0 : Option (Grid 12) := box11156_14_gram46_run0Rows.map Grid.ofRows
private theorem box11156_14_gram46_run0_eq : (box11156_14_gram42_right.bind (run row11156Orientation.signs 5 0xa34242633240b4a55463)) = box11156_14_gram46_run0 := by decide +kernel

private theorem box11156_14_gram46_run : box11156_14_gram42_right.bind (run row11156Orientation.signs 5 0xa34242633240b4a55463) = box11156_14_gram46_run0 :=
  box11156_14_gram46_run0_eq

private def box11156_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram46_run0 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11156_14_gram46_left : Option (Grid 12) := box11156_14_gram46_leftRows.map Grid.ofRows
private theorem box11156_14_gram46_left_eq : splitChild? row11156Orientation.signs box11156_14_gram46_run0 0 0 3 4 (57574464720651) false = box11156_14_gram46_left := by decide +kernel

private def box11156_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_14_gram46_run0 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11156_14_gram46_right : Option (Grid 12) := box11156_14_gram46_rightRows.map Grid.ofRows
private theorem box11156_14_gram46_right_eq : splitChild? row11156Orientation.signs box11156_14_gram46_run0 0 0 3 4 (57574464720651) true = box11156_14_gram46_right := by decide +kernel

private def box11156_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram46_left.bind (run row11156Orientation.signs 11 0x32b7b2a5a2547263a243b342a3413240a39893644031))).map Grid.toRows)
private def box11156_14_gram47_run0 : Option (Grid 12) := box11156_14_gram47_run0Rows.map Grid.ofRows
private theorem box11156_14_gram47_run0_eq : (box11156_14_gram46_left.bind (run row11156Orientation.signs 11 0x32b7b2a5a2547263a243b342a3413240a39893644031)) = box11156_14_gram47_run0 := by decide +kernel

private theorem box11156_14_gram47_run : box11156_14_gram46_left.bind (run row11156Orientation.signs 11 0x32b7b2a5a2547263a243b342a3413240a39893644031) = box11156_14_gram47_run0 :=
  box11156_14_gram47_run0_eq

def box11156_14_gram47 : Tree 12 := .close 11 0x32b7b2a5a2547263a243b342a3413240a39893644031
private theorem box11156_14_gram47_checked : box11156_14_gram47.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box11156_14_gram47_run (by decide +kernel)

private def box11156_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_14_gram46_right.bind (run row11156Orientation.signs 13 0xa2b5a254b2737263a243b342a3413240a398b4a5936454634031))).map Grid.toRows)
private def box11156_14_gram48_run0 : Option (Grid 12) := box11156_14_gram48_run0Rows.map Grid.ofRows
private theorem box11156_14_gram48_run0_eq : (box11156_14_gram46_right.bind (run row11156Orientation.signs 13 0xa2b5a254b2737263a243b342a3413240a398b4a5936454634031)) = box11156_14_gram48_run0 := by decide +kernel

private theorem box11156_14_gram48_run : box11156_14_gram46_right.bind (run row11156Orientation.signs 13 0xa2b5a254b2737263a243b342a3413240a398b4a5936454634031) = box11156_14_gram48_run0 :=
  box11156_14_gram48_run0_eq

def box11156_14_gram48 : Tree 12 := .close 13 0xa2b5a254b2737263a243b342a3413240a398b4a5936454634031
private theorem box11156_14_gram48_checked : box11156_14_gram48.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11156_14_gram48_run (by decide +kernel)

def box11156_14_gram46 : Tree 12 := .split 5 0xa34242633240b4a55463 3 4 (57574464720651) box11156_14_gram47 box11156_14_gram48
private theorem box11156_14_gram46_checked : box11156_14_gram46.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram46_run box11156_14_gram46_left_eq box11156_14_gram46_right_eq box11156_14_gram47_checked box11156_14_gram48_checked

def box11156_14_gram42 : Tree 12 := .split 5 0x74307063604390414031 3 6 (80881571444167) box11156_14_gram43 box11156_14_gram46
private theorem box11156_14_gram42_checked : box11156_14_gram42.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box11156_14_gram42_run box11156_14_gram42_left_eq box11156_14_gram42_right_eq box11156_14_gram43_checked box11156_14_gram46_checked

def box11156_14_gram28 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11156_14_gram29 box11156_14_gram42
theorem box11156_14_gram28_checked : box11156_14_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box11156_14_gram28_run box11156_14_gram28_left_eq box11156_14_gram28_right_eq box11156_14_gram29_checked box11156_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
