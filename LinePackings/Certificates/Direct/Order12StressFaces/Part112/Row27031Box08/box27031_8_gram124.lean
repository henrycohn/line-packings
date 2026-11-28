module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram123_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_8_gram124_run0 : Option (Grid 12) := box27031_8_gram124_run0Rows.map Grid.ofRows
private theorem box27031_8_gram124_run0_eq : (box27031_8_gram123_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_8_gram124_run0 := by decide +kernel

private theorem box27031_8_gram124_run : box27031_8_gram123_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_8_gram124_run0 :=
  box27031_8_gram124_run0_eq

private def box27031_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram124_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box27031_8_gram124_left : Option (Grid 12) := box27031_8_gram124_leftRows.map Grid.ofRows
private theorem box27031_8_gram124_left_eq : splitChild? row27031Orientation.signs box27031_8_gram124_run0 0 0 4 7 (-114671920349500) false = box27031_8_gram124_left := by decide +kernel

private def box27031_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram124_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box27031_8_gram124_right : Option (Grid 12) := box27031_8_gram124_rightRows.map Grid.ofRows
private theorem box27031_8_gram124_right_eq : splitChild? row27031Orientation.signs box27031_8_gram124_run0 0 0 4 7 (-114671920349500) true = box27031_8_gram124_right := by decide +kernel

private def box27031_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram124_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram125_run0 : Option (Grid 12) := box27031_8_gram125_run0Rows.map Grid.ofRows
private theorem box27031_8_gram125_run0_eq : (box27031_8_gram124_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram125_run0 := by decide +kernel

private theorem box27031_8_gram125_run : box27031_8_gram124_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram125_run0 :=
  box27031_8_gram125_run0_eq

private def box27031_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram125_run0 0 0 0 10 (-65818790487640) false).map Grid.toRows)
private def box27031_8_gram125_left : Option (Grid 12) := box27031_8_gram125_leftRows.map Grid.ofRows
private theorem box27031_8_gram125_left_eq : splitChild? row27031Orientation.signs box27031_8_gram125_run0 0 0 0 10 (-65818790487640) false = box27031_8_gram125_left := by decide +kernel

private def box27031_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram125_run0 0 0 0 10 (-65818790487640) true).map Grid.toRows)
private def box27031_8_gram125_right : Option (Grid 12) := box27031_8_gram125_rightRows.map Grid.ofRows
private theorem box27031_8_gram125_right_eq : splitChild? row27031Orientation.signs box27031_8_gram125_run0 0 0 0 10 (-65818790487640) true = box27031_8_gram125_right := by decide +kernel

private theorem box27031_8_gram126_run : box27031_8_gram125_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram125_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram125_left

private def box27031_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram125_left 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram126_left : Option (Grid 12) := box27031_8_gram126_leftRows.map Grid.ofRows
private theorem box27031_8_gram126_left_eq : splitChild? row27031Orientation.signs box27031_8_gram125_left 0 0 0 7 (68451477373796) false = box27031_8_gram126_left := by decide +kernel

private def box27031_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram125_left 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram126_right : Option (Grid 12) := box27031_8_gram126_rightRows.map Grid.ofRows
private theorem box27031_8_gram126_right_eq : splitChild? row27031Orientation.signs box27031_8_gram125_left 0 0 0 7 (68451477373796) true = box27031_8_gram126_right := by decide +kernel

private theorem box27031_8_gram127_run : box27031_8_gram126_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram126_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram126_left

private def box27031_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram126_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram127_left : Option (Grid 12) := box27031_8_gram127_leftRows.map Grid.ofRows
private theorem box27031_8_gram127_left_eq : splitChild? row27031Orientation.signs box27031_8_gram126_left 0 0 4 7 (-160892363325204) false = box27031_8_gram127_left := by decide +kernel

private def box27031_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram126_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram127_right : Option (Grid 12) := box27031_8_gram127_rightRows.map Grid.ofRows
private theorem box27031_8_gram127_right_eq : splitChild? row27031Orientation.signs box27031_8_gram126_left 0 0 4 7 (-160892363325204) true = box27031_8_gram127_right := by decide +kernel

private def box27031_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram127_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_8_gram128_run0 : Option (Grid 12) := box27031_8_gram128_run0Rows.map Grid.ofRows
private theorem box27031_8_gram128_run0_eq : (box27031_8_gram127_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_8_gram128_run0 := by decide +kernel

private theorem box27031_8_gram128_run : box27031_8_gram127_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_8_gram128_run0 :=
  box27031_8_gram128_run0_eq

private def box27031_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram128_run0 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram128_left : Option (Grid 12) := box27031_8_gram128_leftRows.map Grid.ofRows
private theorem box27031_8_gram128_left_eq : splitChild? row27031Orientation.signs box27031_8_gram128_run0 0 0 0 10 (-89367793123185) false = box27031_8_gram128_left := by decide +kernel

private def box27031_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram128_run0 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram128_right : Option (Grid 12) := box27031_8_gram128_rightRows.map Grid.ofRows
private theorem box27031_8_gram128_right_eq : splitChild? row27031Orientation.signs box27031_8_gram128_run0 0 0 0 10 (-89367793123185) true = box27031_8_gram128_right := by decide +kernel

private def box27031_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram128_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram129_run0 : Option (Grid 12) := box27031_8_gram129_run0Rows.map Grid.ofRows
private theorem box27031_8_gram129_run0_eq : (box27031_8_gram128_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram129_run0 := by decide +kernel

private theorem box27031_8_gram129_run : box27031_8_gram128_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram129_run0 :=
  box27031_8_gram129_run0_eq

private def box27031_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram129_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram129_left : Option (Grid 12) := box27031_8_gram129_leftRows.map Grid.ofRows
private theorem box27031_8_gram129_left_eq : splitChild? row27031Orientation.signs box27031_8_gram129_run0 0 0 0 7 (45341255885944) false = box27031_8_gram129_left := by decide +kernel

private def box27031_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram129_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram129_right : Option (Grid 12) := box27031_8_gram129_rightRows.map Grid.ofRows
private theorem box27031_8_gram129_right_eq : splitChild? row27031Orientation.signs box27031_8_gram129_run0 0 0 0 7 (45341255885944) true = box27031_8_gram129_right := by decide +kernel

private theorem box27031_8_gram130_run : box27031_8_gram129_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram129_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram129_left

private def box27031_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram129_left 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram130_left : Option (Grid 12) := box27031_8_gram130_leftRows.map Grid.ofRows
private theorem box27031_8_gram130_left_eq : splitChild? row27031Orientation.signs box27031_8_gram129_left 0 0 4 7 (-184002584813056) false = box27031_8_gram130_left := by decide +kernel

private def box27031_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram129_left 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram130_right : Option (Grid 12) := box27031_8_gram130_rightRows.map Grid.ofRows
private theorem box27031_8_gram130_right_eq : splitChild? row27031Orientation.signs box27031_8_gram129_left 0 0 4 7 (-184002584813056) true = box27031_8_gram130_right := by decide +kernel

private def box27031_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram130_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_8_gram131_run0 : Option (Grid 12) := box27031_8_gram131_run0Rows.map Grid.ofRows
private theorem box27031_8_gram131_run0_eq : (box27031_8_gram130_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_8_gram131_run0 := by decide +kernel

private theorem box27031_8_gram131_run : box27031_8_gram130_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_8_gram131_run0 :=
  box27031_8_gram131_run0_eq

def box27031_8_gram131 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_8_gram131_checked : box27031_8_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram130_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram131_run (by decide +kernel)

private def box27031_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram130_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_8_gram132_run0 : Option (Grid 12) := box27031_8_gram132_run0Rows.map Grid.ofRows
private theorem box27031_8_gram132_run0_eq : (box27031_8_gram130_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_8_gram132_run0 := by decide +kernel

private theorem box27031_8_gram132_run : box27031_8_gram130_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_8_gram132_run0 :=
  box27031_8_gram132_run0_eq

def box27031_8_gram132 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_8_gram132_checked : box27031_8_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram130_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram132_run (by decide +kernel)

def box27031_8_gram130 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box27031_8_gram131 box27031_8_gram132
private theorem box27031_8_gram130_checked : box27031_8_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram129_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram130_run box27031_8_gram130_left_eq box27031_8_gram130_right_eq box27031_8_gram131_checked box27031_8_gram132_checked

private theorem box27031_8_gram133_run : box27031_8_gram129_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram129_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram129_right

private def box27031_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram129_right 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram133_left : Option (Grid 12) := box27031_8_gram133_leftRows.map Grid.ofRows
private theorem box27031_8_gram133_left_eq : splitChild? row27031Orientation.signs box27031_8_gram129_right 0 0 4 7 (-184002584813056) false = box27031_8_gram133_left := by decide +kernel

private def box27031_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram129_right 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram133_right : Option (Grid 12) := box27031_8_gram133_rightRows.map Grid.ofRows
private theorem box27031_8_gram133_right_eq : splitChild? row27031Orientation.signs box27031_8_gram129_right 0 0 4 7 (-184002584813056) true = box27031_8_gram133_right := by decide +kernel

private def box27031_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram133_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_8_gram134_run0 : Option (Grid 12) := box27031_8_gram134_run0Rows.map Grid.ofRows
private theorem box27031_8_gram134_run0_eq : (box27031_8_gram133_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_8_gram134_run0 := by decide +kernel

private theorem box27031_8_gram134_run : box27031_8_gram133_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_8_gram134_run0 :=
  box27031_8_gram134_run0_eq

def box27031_8_gram134 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_8_gram134_checked : box27031_8_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram133_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram134_run (by decide +kernel)

private def box27031_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram133_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_8_gram135_run0 : Option (Grid 12) := box27031_8_gram135_run0Rows.map Grid.ofRows
private theorem box27031_8_gram135_run0_eq : (box27031_8_gram133_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_8_gram135_run0 := by decide +kernel

private theorem box27031_8_gram135_run : box27031_8_gram133_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_8_gram135_run0 :=
  box27031_8_gram135_run0_eq

def box27031_8_gram135 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_8_gram135_checked : box27031_8_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram133_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram135_run (by decide +kernel)

def box27031_8_gram133 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box27031_8_gram134 box27031_8_gram135
private theorem box27031_8_gram133_checked : box27031_8_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram133_run box27031_8_gram133_left_eq box27031_8_gram133_right_eq box27031_8_gram134_checked box27031_8_gram135_checked

def box27031_8_gram129 : Tree 12 := .split 1 0xa430 0 7 (45341255885944) box27031_8_gram130 box27031_8_gram133
private theorem box27031_8_gram129_checked : box27031_8_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram129_run box27031_8_gram129_left_eq box27031_8_gram129_right_eq box27031_8_gram130_checked box27031_8_gram133_checked

private def box27031_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram128_right.bind (run row27031Orientation.signs 3 0xa13090a7a430))).map Grid.toRows)
private def box27031_8_gram136_run0 : Option (Grid 12) := box27031_8_gram136_run0Rows.map Grid.ofRows
private theorem box27031_8_gram136_run0_eq : (box27031_8_gram128_right.bind (run row27031Orientation.signs 3 0xa13090a7a430)) = box27031_8_gram136_run0 := by decide +kernel

private theorem box27031_8_gram136_run : box27031_8_gram128_right.bind (run row27031Orientation.signs 3 0xa13090a7a430) = box27031_8_gram136_run0 :=
  box27031_8_gram136_run0_eq

private def box27031_8_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram136_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram136_left : Option (Grid 12) := box27031_8_gram136_leftRows.map Grid.ofRows
private theorem box27031_8_gram136_left_eq : splitChild? row27031Orientation.signs box27031_8_gram136_run0 0 0 0 7 (45341255885944) false = box27031_8_gram136_left := by decide +kernel

private def box27031_8_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram136_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram136_right : Option (Grid 12) := box27031_8_gram136_rightRows.map Grid.ofRows
private theorem box27031_8_gram136_right_eq : splitChild? row27031Orientation.signs box27031_8_gram136_run0 0 0 0 7 (45341255885944) true = box27031_8_gram136_right := by decide +kernel

private def box27031_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram136_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470))).map Grid.toRows)
private def box27031_8_gram137_run0 : Option (Grid 12) := box27031_8_gram137_run0Rows.map Grid.ofRows
private theorem box27031_8_gram137_run0_eq : (box27031_8_gram136_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470)) = box27031_8_gram137_run0 := by decide +kernel

private theorem box27031_8_gram137_run : box27031_8_gram136_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470) = box27031_8_gram137_run0 :=
  box27031_8_gram137_run0_eq

def box27031_8_gram137 : Tree 12 := .close 7 0x109791a490a47194a97474a0a470
private theorem box27031_8_gram137_checked : box27031_8_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram136_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram137_run (by decide +kernel)

private def box27031_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram136_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_8_gram138_run0 : Option (Grid 12) := box27031_8_gram138_run0Rows.map Grid.ofRows
private theorem box27031_8_gram138_run0_eq : (box27031_8_gram136_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_8_gram138_run0 := by decide +kernel

private theorem box27031_8_gram138_run : box27031_8_gram136_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_8_gram138_run0 :=
  box27031_8_gram138_run0_eq

def box27031_8_gram138 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_8_gram138_checked : box27031_8_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram136_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram138_run (by decide +kernel)

def box27031_8_gram136 : Tree 12 := .split 3 0xa13090a7a430 0 7 (45341255885944) box27031_8_gram137 box27031_8_gram138
private theorem box27031_8_gram136_checked : box27031_8_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram128_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram136_run box27031_8_gram136_left_eq box27031_8_gram136_right_eq box27031_8_gram137_checked box27031_8_gram138_checked

def box27031_8_gram128 : Tree 12 := .split 1 0xa497 0 10 (-89367793123185) box27031_8_gram129 box27031_8_gram136
private theorem box27031_8_gram128_checked : box27031_8_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram127_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram128_run box27031_8_gram128_left_eq box27031_8_gram128_right_eq box27031_8_gram129_checked box27031_8_gram136_checked

private theorem box27031_8_gram139_run : box27031_8_gram127_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram127_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram127_right

private def box27031_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram127_right 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram139_left : Option (Grid 12) := box27031_8_gram139_leftRows.map Grid.ofRows
private theorem box27031_8_gram139_left_eq : splitChild? row27031Orientation.signs box27031_8_gram127_right 0 0 0 10 (-89367793123185) false = box27031_8_gram139_left := by decide +kernel

private def box27031_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram127_right 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram139_right : Option (Grid 12) := box27031_8_gram139_rightRows.map Grid.ofRows
private theorem box27031_8_gram139_right_eq : splitChild? row27031Orientation.signs box27031_8_gram127_right 0 0 0 10 (-89367793123185) true = box27031_8_gram139_right := by decide +kernel

private def box27031_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram139_left.bind (run row27031Orientation.signs 3 0x80a787a0a430))).map Grid.toRows)
private def box27031_8_gram140_run0 : Option (Grid 12) := box27031_8_gram140_run0Rows.map Grid.ofRows
private theorem box27031_8_gram140_run0_eq : (box27031_8_gram139_left.bind (run row27031Orientation.signs 3 0x80a787a0a430)) = box27031_8_gram140_run0 := by decide +kernel

private theorem box27031_8_gram140_run : box27031_8_gram139_left.bind (run row27031Orientation.signs 3 0x80a787a0a430) = box27031_8_gram140_run0 :=
  box27031_8_gram140_run0_eq

private def box27031_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram140_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram140_left : Option (Grid 12) := box27031_8_gram140_leftRows.map Grid.ofRows
private theorem box27031_8_gram140_left_eq : splitChild? row27031Orientation.signs box27031_8_gram140_run0 0 0 0 7 (45341255885944) false = box27031_8_gram140_left := by decide +kernel

private def box27031_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram140_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram140_right : Option (Grid 12) := box27031_8_gram140_rightRows.map Grid.ofRows
private theorem box27031_8_gram140_right_eq : splitChild? row27031Orientation.signs box27031_8_gram140_run0 0 0 0 7 (45341255885944) true = box27031_8_gram140_right := by decide +kernel

private def box27031_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram140_left.bind (run row27031Orientation.signs 21 0x8740843080a787a0847080438041847080a7804187a08470804187a0847080a7804187a0847080a787a0))).map Grid.toRows)
private def box27031_8_gram141_run0 : Option (Grid 12) := box27031_8_gram141_run0Rows.map Grid.ofRows
private theorem box27031_8_gram141_run0_eq : (box27031_8_gram140_left.bind (run row27031Orientation.signs 21 0x8740843080a787a0847080438041847080a7804187a08470804187a0847080a7804187a0847080a787a0)) = box27031_8_gram141_run0 := by decide +kernel

private theorem box27031_8_gram141_run : box27031_8_gram140_left.bind (run row27031Orientation.signs 21 0x8740843080a787a0847080438041847080a7804187a08470804187a0847080a7804187a0847080a787a0) = box27031_8_gram141_run0 :=
  box27031_8_gram141_run0_eq

def box27031_8_gram141 : Tree 12 := .close 21 0x8740843080a787a0847080438041847080a7804187a08470804187a0847080a7804187a0847080a787a0
private theorem box27031_8_gram141_checked : box27031_8_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram141_run (by decide +kernel)

private theorem box27031_8_gram142_run : box27031_8_gram140_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram140_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram140_right

private def box27031_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram140_right 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram142_left : Option (Grid 12) := box27031_8_gram142_leftRows.map Grid.ofRows
private theorem box27031_8_gram142_left_eq : splitChild? row27031Orientation.signs box27031_8_gram140_right 0 0 4 7 (-137782141837352) false = box27031_8_gram142_left := by decide +kernel

private def box27031_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram140_right 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram142_right : Option (Grid 12) := box27031_8_gram142_rightRows.map Grid.ofRows
private theorem box27031_8_gram142_right_eq : splitChild? row27031Orientation.signs box27031_8_gram140_right 0 0 4 7 (-137782141837352) true = box27031_8_gram142_right := by decide +kernel

private def box27031_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram142_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_8_gram143_run0 : Option (Grid 12) := box27031_8_gram143_run0Rows.map Grid.ofRows
private theorem box27031_8_gram143_run0_eq : (box27031_8_gram142_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_8_gram143_run0 := by decide +kernel

private theorem box27031_8_gram143_run : box27031_8_gram142_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_8_gram143_run0 :=
  box27031_8_gram143_run0_eq

def box27031_8_gram143 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_8_gram143_checked : box27031_8_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram142_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram143_run (by decide +kernel)

private def box27031_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram142_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_8_gram144_run0 : Option (Grid 12) := box27031_8_gram144_run0Rows.map Grid.ofRows
private theorem box27031_8_gram144_run0_eq : (box27031_8_gram142_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_8_gram144_run0 := by decide +kernel

private theorem box27031_8_gram144_run : box27031_8_gram142_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_8_gram144_run0 :=
  box27031_8_gram144_run0_eq

def box27031_8_gram144 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_8_gram144_checked : box27031_8_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram144_run (by decide +kernel)

def box27031_8_gram142 : Tree 12 := .split 0 0x0 4 7 (-137782141837352) box27031_8_gram143 box27031_8_gram144
private theorem box27031_8_gram142_checked : box27031_8_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram140_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram142_run box27031_8_gram142_left_eq box27031_8_gram142_right_eq box27031_8_gram143_checked box27031_8_gram144_checked

def box27031_8_gram140 : Tree 12 := .split 3 0x80a787a0a430 0 7 (45341255885944) box27031_8_gram141 box27031_8_gram142
private theorem box27031_8_gram140_checked : box27031_8_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram139_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram140_run box27031_8_gram140_left_eq box27031_8_gram140_right_eq box27031_8_gram141_checked box27031_8_gram142_checked

private def box27031_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram139_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram145_run0 : Option (Grid 12) := box27031_8_gram145_run0Rows.map Grid.ofRows
private theorem box27031_8_gram145_run0_eq : (box27031_8_gram139_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram145_run0 := by decide +kernel

private theorem box27031_8_gram145_run : box27031_8_gram139_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram145_run0 :=
  box27031_8_gram145_run0_eq

private def box27031_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram145_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram145_left : Option (Grid 12) := box27031_8_gram145_leftRows.map Grid.ofRows
private theorem box27031_8_gram145_left_eq : splitChild? row27031Orientation.signs box27031_8_gram145_run0 0 0 0 7 (45341255885944) false = box27031_8_gram145_left := by decide +kernel

private def box27031_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram145_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram145_right : Option (Grid 12) := box27031_8_gram145_rightRows.map Grid.ofRows
private theorem box27031_8_gram145_right_eq : splitChild? row27031Orientation.signs box27031_8_gram145_run0 0 0 0 7 (45341255885944) true = box27031_8_gram145_right := by decide +kernel

private def box27031_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram145_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_8_gram146_run0 : Option (Grid 12) := box27031_8_gram146_run0Rows.map Grid.ofRows
private theorem box27031_8_gram146_run0_eq : (box27031_8_gram145_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_8_gram146_run0 := by decide +kernel

private theorem box27031_8_gram146_run : box27031_8_gram145_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_8_gram146_run0 :=
  box27031_8_gram146_run0_eq

def box27031_8_gram146 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_8_gram146_checked : box27031_8_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram145_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram146_run (by decide +kernel)

private def box27031_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram145_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_8_gram147_run0 : Option (Grid 12) := box27031_8_gram147_run0Rows.map Grid.ofRows
private theorem box27031_8_gram147_run0_eq : (box27031_8_gram145_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_8_gram147_run0 := by decide +kernel

private theorem box27031_8_gram147_run : box27031_8_gram145_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_8_gram147_run0 :=
  box27031_8_gram147_run0_eq

def box27031_8_gram147 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_8_gram147_checked : box27031_8_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram145_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram147_run (by decide +kernel)

def box27031_8_gram145 : Tree 12 := .split 1 0xa430 0 7 (45341255885944) box27031_8_gram146 box27031_8_gram147
private theorem box27031_8_gram145_checked : box27031_8_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram145_run box27031_8_gram145_left_eq box27031_8_gram145_right_eq box27031_8_gram146_checked box27031_8_gram147_checked

def box27031_8_gram139 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram140 box27031_8_gram145
private theorem box27031_8_gram139_checked : box27031_8_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram127_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram139_run box27031_8_gram139_left_eq box27031_8_gram139_right_eq box27031_8_gram140_checked box27031_8_gram145_checked

def box27031_8_gram127 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27031_8_gram128 box27031_8_gram139
private theorem box27031_8_gram127_checked : box27031_8_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram126_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram127_run box27031_8_gram127_left_eq box27031_8_gram127_right_eq box27031_8_gram128_checked box27031_8_gram139_checked

private theorem box27031_8_gram148_run : box27031_8_gram126_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram126_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram126_right

private def box27031_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram126_right 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram148_left : Option (Grid 12) := box27031_8_gram148_leftRows.map Grid.ofRows
private theorem box27031_8_gram148_left_eq : splitChild? row27031Orientation.signs box27031_8_gram126_right 0 0 4 7 (-160892363325204) false = box27031_8_gram148_left := by decide +kernel

private def box27031_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram126_right 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram148_right : Option (Grid 12) := box27031_8_gram148_rightRows.map Grid.ofRows
private theorem box27031_8_gram148_right_eq : splitChild? row27031Orientation.signs box27031_8_gram126_right 0 0 4 7 (-160892363325204) true = box27031_8_gram148_right := by decide +kernel

private def box27031_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram148_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram149_run0 : Option (Grid 12) := box27031_8_gram149_run0Rows.map Grid.ofRows
private theorem box27031_8_gram149_run0_eq : (box27031_8_gram148_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram149_run0 := by decide +kernel

private theorem box27031_8_gram149_run : box27031_8_gram148_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram149_run0 :=
  box27031_8_gram149_run0_eq

private def box27031_8_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram149_run0 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram149_left : Option (Grid 12) := box27031_8_gram149_leftRows.map Grid.ofRows
private theorem box27031_8_gram149_left_eq : splitChild? row27031Orientation.signs box27031_8_gram149_run0 0 0 0 10 (-89367793123185) false = box27031_8_gram149_left := by decide +kernel

private def box27031_8_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram149_run0 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram149_right : Option (Grid 12) := box27031_8_gram149_rightRows.map Grid.ofRows
private theorem box27031_8_gram149_right_eq : splitChild? row27031Orientation.signs box27031_8_gram149_run0 0 0 0 10 (-89367793123185) true = box27031_8_gram149_right := by decide +kernel

private def box27031_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram149_left.bind (run row27031Orientation.signs 3 0xa340a430a130))).map Grid.toRows)
private def box27031_8_gram150_run0 : Option (Grid 12) := box27031_8_gram150_run0Rows.map Grid.ofRows
private theorem box27031_8_gram150_run0_eq : (box27031_8_gram149_left.bind (run row27031Orientation.signs 3 0xa340a430a130)) = box27031_8_gram150_run0 := by decide +kernel

private theorem box27031_8_gram150_run : box27031_8_gram149_left.bind (run row27031Orientation.signs 3 0xa340a430a130) = box27031_8_gram150_run0 :=
  box27031_8_gram150_run0_eq

private def box27031_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram150_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram150_left : Option (Grid 12) := box27031_8_gram150_leftRows.map Grid.ofRows
private theorem box27031_8_gram150_left_eq : splitChild? row27031Orientation.signs box27031_8_gram150_run0 0 0 0 7 (91561698861648) false = box27031_8_gram150_left := by decide +kernel

private def box27031_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram150_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram150_right : Option (Grid 12) := box27031_8_gram150_rightRows.map Grid.ofRows
private theorem box27031_8_gram150_right_eq : splitChild? row27031Orientation.signs box27031_8_gram150_run0 0 0 0 7 (91561698861648) true = box27031_8_gram150_right := by decide +kernel

private theorem box27031_8_gram151_run : box27031_8_gram150_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram150_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram150_left

private def box27031_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram150_left 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram151_left : Option (Grid 12) := box27031_8_gram151_leftRows.map Grid.ofRows
private theorem box27031_8_gram151_left_eq : splitChild? row27031Orientation.signs box27031_8_gram150_left 0 0 4 7 (-184002584813056) false = box27031_8_gram151_left := by decide +kernel

private def box27031_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram150_left 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram151_right : Option (Grid 12) := box27031_8_gram151_rightRows.map Grid.ofRows
private theorem box27031_8_gram151_right_eq : splitChild? row27031Orientation.signs box27031_8_gram150_left 0 0 4 7 (-184002584813056) true = box27031_8_gram151_right := by decide +kernel

private def box27031_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram151_left.bind (run row27031Orientation.signs 7 0x70949074904190a7917471407194))).map Grid.toRows)
private def box27031_8_gram152_run0 : Option (Grid 12) := box27031_8_gram152_run0Rows.map Grid.ofRows
private theorem box27031_8_gram152_run0_eq : (box27031_8_gram151_left.bind (run row27031Orientation.signs 7 0x70949074904190a7917471407194)) = box27031_8_gram152_run0 := by decide +kernel

private theorem box27031_8_gram152_run : box27031_8_gram151_left.bind (run row27031Orientation.signs 7 0x70949074904190a7917471407194) = box27031_8_gram152_run0 :=
  box27031_8_gram152_run0_eq

def box27031_8_gram152 : Tree 12 := .close 7 0x70949074904190a7917471407194
private theorem box27031_8_gram152_checked : box27031_8_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram152_run (by decide +kernel)

private def box27031_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_8_gram153_run0 : Option (Grid 12) := box27031_8_gram153_run0Rows.map Grid.ofRows
private theorem box27031_8_gram153_run0_eq : (box27031_8_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_8_gram153_run0 := by decide +kernel

private theorem box27031_8_gram153_run : box27031_8_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_8_gram153_run0 :=
  box27031_8_gram153_run0_eq

def box27031_8_gram153 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_8_gram153_checked : box27031_8_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram153_run (by decide +kernel)

def box27031_8_gram151 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box27031_8_gram152 box27031_8_gram153
private theorem box27031_8_gram151_checked : box27031_8_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram150_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram151_run box27031_8_gram151_left_eq box27031_8_gram151_right_eq box27031_8_gram152_checked box27031_8_gram153_checked

private def box27031_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram150_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_8_gram154_run0 : Option (Grid 12) := box27031_8_gram154_run0Rows.map Grid.ofRows
private theorem box27031_8_gram154_run0_eq : (box27031_8_gram150_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_8_gram154_run0 := by decide +kernel

private theorem box27031_8_gram154_run : box27031_8_gram150_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_8_gram154_run0 :=
  box27031_8_gram154_run0_eq

private def box27031_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram154_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram154_left : Option (Grid 12) := box27031_8_gram154_leftRows.map Grid.ofRows
private theorem box27031_8_gram154_left_eq : splitChild? row27031Orientation.signs box27031_8_gram154_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram154_left := by decide +kernel

private def box27031_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram154_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram154_right : Option (Grid 12) := box27031_8_gram154_rightRows.map Grid.ofRows
private theorem box27031_8_gram154_right_eq : splitChild? row27031Orientation.signs box27031_8_gram154_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram154_right := by decide +kernel

private def box27031_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram154_left.bind (run row27031Orientation.signs 10 0x93109074907292a1a97193419041917471407194))).map Grid.toRows)
private def box27031_8_gram155_run0 : Option (Grid 12) := box27031_8_gram155_run0Rows.map Grid.ofRows
private theorem box27031_8_gram155_run0_eq : (box27031_8_gram154_left.bind (run row27031Orientation.signs 10 0x93109074907292a1a97193419041917471407194)) = box27031_8_gram155_run0 := by decide +kernel

private theorem box27031_8_gram155_run : box27031_8_gram154_left.bind (run row27031Orientation.signs 10 0x93109074907292a1a97193419041917471407194) = box27031_8_gram155_run0 :=
  box27031_8_gram155_run0_eq

def box27031_8_gram155 : Tree 12 := .close 10 0x93109074907292a1a97193419041917471407194
private theorem box27031_8_gram155_checked : box27031_8_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram154_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram155_run (by decide +kernel)

private def box27031_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram154_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140))).map Grid.toRows)
private def box27031_8_gram156_run0 : Option (Grid 12) := box27031_8_gram156_run0Rows.map Grid.ofRows
private theorem box27031_8_gram156_run0_eq : (box27031_8_gram154_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140)) = box27031_8_gram156_run0 := by decide +kernel

private theorem box27031_8_gram156_run : box27031_8_gram154_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140) = box27031_8_gram156_run0 :=
  box27031_8_gram156_run0_eq

def box27031_8_gram156 : Tree 12 := .close 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140
private theorem box27031_8_gram156_checked : box27031_8_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram154_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram156_run (by decide +kernel)

def box27031_8_gram154 : Tree 12 := .split 3 0x213032a0a270 4 7 (-184002584813056) box27031_8_gram155 box27031_8_gram156
private theorem box27031_8_gram154_checked : box27031_8_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram150_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram154_run box27031_8_gram154_left_eq box27031_8_gram154_right_eq box27031_8_gram155_checked box27031_8_gram156_checked

def box27031_8_gram150 : Tree 12 := .split 3 0xa340a430a130 0 7 (91561698861648) box27031_8_gram151 box27031_8_gram154
private theorem box27031_8_gram150_checked : box27031_8_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram149_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram150_run box27031_8_gram150_left_eq box27031_8_gram150_right_eq box27031_8_gram151_checked box27031_8_gram154_checked

private def box27031_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram149_right.bind (run row27031Orientation.signs 2 0xa130a430))).map Grid.toRows)
private def box27031_8_gram157_run0 : Option (Grid 12) := box27031_8_gram157_run0Rows.map Grid.ofRows
private theorem box27031_8_gram157_run0_eq : (box27031_8_gram149_right.bind (run row27031Orientation.signs 2 0xa130a430)) = box27031_8_gram157_run0 := by decide +kernel

private theorem box27031_8_gram157_run : box27031_8_gram149_right.bind (run row27031Orientation.signs 2 0xa130a430) = box27031_8_gram157_run0 :=
  box27031_8_gram157_run0_eq

private def box27031_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram157_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram157_left : Option (Grid 12) := box27031_8_gram157_leftRows.map Grid.ofRows
private theorem box27031_8_gram157_left_eq : splitChild? row27031Orientation.signs box27031_8_gram157_run0 0 0 0 7 (91561698861648) false = box27031_8_gram157_left := by decide +kernel

private def box27031_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram157_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram157_right : Option (Grid 12) := box27031_8_gram157_rightRows.map Grid.ofRows
private theorem box27031_8_gram157_right_eq : splitChild? row27031Orientation.signs box27031_8_gram157_run0 0 0 0 7 (91561698861648) true = box27031_8_gram157_right := by decide +kernel

private def box27031_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram157_left.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_8_gram158_run0 : Option (Grid 12) := box27031_8_gram158_run0Rows.map Grid.ofRows
private theorem box27031_8_gram158_run0_eq : (box27031_8_gram157_left.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_8_gram158_run0 := by decide +kernel

private theorem box27031_8_gram158_run : box27031_8_gram157_left.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_8_gram158_run0 :=
  box27031_8_gram158_run0_eq

private def box27031_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram158_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram158_left : Option (Grid 12) := box27031_8_gram158_leftRows.map Grid.ofRows
private theorem box27031_8_gram158_left_eq : splitChild? row27031Orientation.signs box27031_8_gram158_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram158_left := by decide +kernel

private def box27031_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram158_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram158_right : Option (Grid 12) := box27031_8_gram158_rightRows.map Grid.ofRows
private theorem box27031_8_gram158_right_eq : splitChild? row27031Orientation.signs box27031_8_gram158_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram158_right := by decide +kernel

private def box27031_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram158_left.bind (run row27031Orientation.signs 11 0xa971a940a140714074a990a7a49791a47194a974a470))).map Grid.toRows)
private def box27031_8_gram159_run0 : Option (Grid 12) := box27031_8_gram159_run0Rows.map Grid.ofRows
private theorem box27031_8_gram159_run0_eq : (box27031_8_gram158_left.bind (run row27031Orientation.signs 11 0xa971a940a140714074a990a7a49791a47194a974a470)) = box27031_8_gram159_run0 := by decide +kernel

private theorem box27031_8_gram159_run : box27031_8_gram158_left.bind (run row27031Orientation.signs 11 0xa971a940a140714074a990a7a49791a47194a974a470) = box27031_8_gram159_run0 :=
  box27031_8_gram159_run0_eq

def box27031_8_gram159 : Tree 12 := .close 11 0xa971a940a140714074a990a7a49791a47194a974a470
private theorem box27031_8_gram159_checked : box27031_8_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram158_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram159_run (by decide +kernel)

private def box27031_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram158_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_8_gram160_run0 : Option (Grid 12) := box27031_8_gram160_run0Rows.map Grid.ofRows
private theorem box27031_8_gram160_run0_eq : (box27031_8_gram158_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_8_gram160_run0 := by decide +kernel

private theorem box27031_8_gram160_run : box27031_8_gram158_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_8_gram160_run0 :=
  box27031_8_gram160_run0_eq

def box27031_8_gram160 : Tree 12 := .close 2 0xa074a470
private theorem box27031_8_gram160_checked : box27031_8_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram158_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram160_run (by decide +kernel)

def box27031_8_gram158 : Tree 12 := .split 3 0x904191747140 4 7 (-184002584813056) box27031_8_gram159 box27031_8_gram160
private theorem box27031_8_gram158_checked : box27031_8_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram157_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram158_run box27031_8_gram158_left_eq box27031_8_gram158_right_eq box27031_8_gram159_checked box27031_8_gram160_checked

private def box27031_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram157_right.bind (run row27031Orientation.signs 4 0x90a79174a2707140))).map Grid.toRows)
private def box27031_8_gram161_run0 : Option (Grid 12) := box27031_8_gram161_run0Rows.map Grid.ofRows
private theorem box27031_8_gram161_run0_eq : (box27031_8_gram157_right.bind (run row27031Orientation.signs 4 0x90a79174a2707140)) = box27031_8_gram161_run0 := by decide +kernel

private theorem box27031_8_gram161_run : box27031_8_gram157_right.bind (run row27031Orientation.signs 4 0x90a79174a2707140) = box27031_8_gram161_run0 :=
  box27031_8_gram161_run0_eq

private def box27031_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram161_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram161_left : Option (Grid 12) := box27031_8_gram161_leftRows.map Grid.ofRows
private theorem box27031_8_gram161_left_eq : splitChild? row27031Orientation.signs box27031_8_gram161_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram161_left := by decide +kernel

private def box27031_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram161_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram161_right : Option (Grid 12) := box27031_8_gram161_rightRows.map Grid.ofRows
private theorem box27031_8_gram161_right_eq : splitChild? row27031Orientation.signs box27031_8_gram161_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram161_right := by decide +kernel

private def box27031_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram161_left.bind (run row27031Orientation.signs 15 0x93109074907292a1a97193419041a1302130917432a0a3407140a4977194))).map Grid.toRows)
private def box27031_8_gram162_run0 : Option (Grid 12) := box27031_8_gram162_run0Rows.map Grid.ofRows
private theorem box27031_8_gram162_run0_eq : (box27031_8_gram161_left.bind (run row27031Orientation.signs 15 0x93109074907292a1a97193419041a1302130917432a0a3407140a4977194)) = box27031_8_gram162_run0 := by decide +kernel

private theorem box27031_8_gram162_run : box27031_8_gram161_left.bind (run row27031Orientation.signs 15 0x93109074907292a1a97193419041a1302130917432a0a3407140a4977194) = box27031_8_gram162_run0 :=
  box27031_8_gram162_run0_eq

def box27031_8_gram162 : Tree 12 := .close 15 0x93109074907292a1a97193419041a1302130917432a0a3407140a4977194
private theorem box27031_8_gram162_checked : box27031_8_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram161_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram162_run (by decide +kernel)

private def box27031_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram161_right.bind (run row27031Orientation.signs 5 0xa094a9749071a4707140))).map Grid.toRows)
private def box27031_8_gram163_run0 : Option (Grid 12) := box27031_8_gram163_run0Rows.map Grid.ofRows
private theorem box27031_8_gram163_run0_eq : (box27031_8_gram161_right.bind (run row27031Orientation.signs 5 0xa094a9749071a4707140)) = box27031_8_gram163_run0 := by decide +kernel

private theorem box27031_8_gram163_run : box27031_8_gram161_right.bind (run row27031Orientation.signs 5 0xa094a9749071a4707140) = box27031_8_gram163_run0 :=
  box27031_8_gram163_run0_eq

def box27031_8_gram163 : Tree 12 := .close 5 0xa094a9749071a4707140
private theorem box27031_8_gram163_checked : box27031_8_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram161_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram163_run (by decide +kernel)

def box27031_8_gram161 : Tree 12 := .split 4 0x90a79174a2707140 4 7 (-184002584813056) box27031_8_gram162 box27031_8_gram163
private theorem box27031_8_gram161_checked : box27031_8_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram157_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram161_run box27031_8_gram161_left_eq box27031_8_gram161_right_eq box27031_8_gram162_checked box27031_8_gram163_checked

def box27031_8_gram157 : Tree 12 := .split 2 0xa130a430 0 7 (91561698861648) box27031_8_gram158 box27031_8_gram161
private theorem box27031_8_gram157_checked : box27031_8_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram149_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram157_run box27031_8_gram157_left_eq box27031_8_gram157_right_eq box27031_8_gram158_checked box27031_8_gram161_checked

def box27031_8_gram149 : Tree 12 := .split 2 0xa4977194 0 10 (-89367793123185) box27031_8_gram150 box27031_8_gram157
private theorem box27031_8_gram149_checked : box27031_8_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram148_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram149_run box27031_8_gram149_left_eq box27031_8_gram149_right_eq box27031_8_gram150_checked box27031_8_gram157_checked

private theorem box27031_8_gram164_run : box27031_8_gram148_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram148_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram148_right

private def box27031_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram148_right 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram164_left : Option (Grid 12) := box27031_8_gram164_leftRows.map Grid.ofRows
private theorem box27031_8_gram164_left_eq : splitChild? row27031Orientation.signs box27031_8_gram148_right 0 0 0 10 (-89367793123185) false = box27031_8_gram164_left := by decide +kernel

private def box27031_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram148_right 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram164_right : Option (Grid 12) := box27031_8_gram164_rightRows.map Grid.ofRows
private theorem box27031_8_gram164_right_eq : splitChild? row27031Orientation.signs box27031_8_gram148_right 0 0 0 10 (-89367793123185) true = box27031_8_gram164_right := by decide +kernel

private def box27031_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram164_left.bind (run row27031Orientation.signs 6 0x213032a0a270a430a130a310))).map Grid.toRows)
private def box27031_8_gram165_run0 : Option (Grid 12) := box27031_8_gram165_run0Rows.map Grid.ofRows
private theorem box27031_8_gram165_run0_eq : (box27031_8_gram164_left.bind (run row27031Orientation.signs 6 0x213032a0a270a430a130a310)) = box27031_8_gram165_run0 := by decide +kernel

private theorem box27031_8_gram165_run : box27031_8_gram164_left.bind (run row27031Orientation.signs 6 0x213032a0a270a430a130a310) = box27031_8_gram165_run0 :=
  box27031_8_gram165_run0_eq

private def box27031_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram165_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram165_left : Option (Grid 12) := box27031_8_gram165_leftRows.map Grid.ofRows
private theorem box27031_8_gram165_left_eq : splitChild? row27031Orientation.signs box27031_8_gram165_run0 0 0 0 7 (91561698861648) false = box27031_8_gram165_left := by decide +kernel

private def box27031_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram165_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram165_right : Option (Grid 12) := box27031_8_gram165_rightRows.map Grid.ofRows
private theorem box27031_8_gram165_right_eq : splitChild? row27031Orientation.signs box27031_8_gram165_run0 0 0 0 7 (91561698861648) true = box27031_8_gram165_right := by decide +kernel

private def box27031_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram165_left.bind (run row27031Orientation.signs 5 0x42a0423173a0a2704270))).map Grid.toRows)
private def box27031_8_gram166_run0 : Option (Grid 12) := box27031_8_gram166_run0Rows.map Grid.ofRows
private theorem box27031_8_gram166_run0_eq : (box27031_8_gram165_left.bind (run row27031Orientation.signs 5 0x42a0423173a0a2704270)) = box27031_8_gram166_run0 := by decide +kernel

private theorem box27031_8_gram166_run : box27031_8_gram165_left.bind (run row27031Orientation.signs 5 0x42a0423173a0a2704270) = box27031_8_gram166_run0 :=
  box27031_8_gram166_run0_eq

private def box27031_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram166_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram166_left : Option (Grid 12) := box27031_8_gram166_leftRows.map Grid.ofRows
private theorem box27031_8_gram166_left_eq : splitChild? row27031Orientation.signs box27031_8_gram166_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram166_left := by decide +kernel

private def box27031_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram166_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram166_right : Option (Grid 12) := box27031_8_gram166_rightRows.map Grid.ofRows
private theorem box27031_8_gram166_right_eq : splitChild? row27031Orientation.signs box27031_8_gram166_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram166_right := by decide +kernel

private def box27031_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram166_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270))).map Grid.toRows)
private def box27031_8_gram167_run0 : Option (Grid 12) := box27031_8_gram167_run0Rows.map Grid.ofRows
private theorem box27031_8_gram167_run0_eq : (box27031_8_gram166_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270)) = box27031_8_gram167_run0 := by decide +kernel

private theorem box27031_8_gram167_run : box27031_8_gram166_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270) = box27031_8_gram167_run0 :=
  box27031_8_gram167_run0_eq

def box27031_8_gram167 : Tree 12 := .close 5 0xa470742042a7a4974270
private theorem box27031_8_gram167_checked : box27031_8_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram166_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram167_run (by decide +kernel)

private def box27031_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram166_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140))).map Grid.toRows)
private def box27031_8_gram168_run0 : Option (Grid 12) := box27031_8_gram168_run0Rows.map Grid.ofRows
private theorem box27031_8_gram168_run0_eq : (box27031_8_gram166_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140)) = box27031_8_gram168_run0 := by decide +kernel

private theorem box27031_8_gram168_run : box27031_8_gram166_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140) = box27031_8_gram168_run0 :=
  box27031_8_gram168_run0_eq

def box27031_8_gram168 : Tree 12 := .close 6 0xa074a4717140713073417140
private theorem box27031_8_gram168_checked : box27031_8_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram166_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram168_run (by decide +kernel)

def box27031_8_gram166 : Tree 12 := .split 5 0x42a0423173a0a2704270 4 7 (-137782141837352) box27031_8_gram167 box27031_8_gram168
private theorem box27031_8_gram166_checked : box27031_8_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram166_run box27031_8_gram166_left_eq box27031_8_gram166_right_eq box27031_8_gram167_checked box27031_8_gram168_checked

private def box27031_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram165_right.bind (run row27031Orientation.signs 7 0x7130423132a0a270427073407320))).map Grid.toRows)
private def box27031_8_gram169_run0 : Option (Grid 12) := box27031_8_gram169_run0Rows.map Grid.ofRows
private theorem box27031_8_gram169_run0_eq : (box27031_8_gram165_right.bind (run row27031Orientation.signs 7 0x7130423132a0a270427073407320)) = box27031_8_gram169_run0 := by decide +kernel

private theorem box27031_8_gram169_run : box27031_8_gram165_right.bind (run row27031Orientation.signs 7 0x7130423132a0a270427073407320) = box27031_8_gram169_run0 :=
  box27031_8_gram169_run0_eq

private def box27031_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram169_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram169_left : Option (Grid 12) := box27031_8_gram169_leftRows.map Grid.ofRows
private theorem box27031_8_gram169_left_eq : splitChild? row27031Orientation.signs box27031_8_gram169_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram169_left := by decide +kernel

private def box27031_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram169_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram169_right : Option (Grid 12) := box27031_8_gram169_rightRows.map Grid.ofRows
private theorem box27031_8_gram169_right_eq : splitChild? row27031Orientation.signs box27031_8_gram169_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram169_right := by decide +kernel

private def box27031_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram169_left.bind (run row27031Orientation.signs 14 0xa470a4204297a07492a1a971a47171402140a4977194917442707140))).map Grid.toRows)
private def box27031_8_gram170_run0 : Option (Grid 12) := box27031_8_gram170_run0Rows.map Grid.ofRows
private theorem box27031_8_gram170_run0_eq : (box27031_8_gram169_left.bind (run row27031Orientation.signs 14 0xa470a4204297a07492a1a971a47171402140a4977194917442707140)) = box27031_8_gram170_run0 := by decide +kernel

private theorem box27031_8_gram170_run : box27031_8_gram169_left.bind (run row27031Orientation.signs 14 0xa470a4204297a07492a1a971a47171402140a4977194917442707140) = box27031_8_gram170_run0 :=
  box27031_8_gram170_run0_eq

def box27031_8_gram170 : Tree 12 := .close 14 0xa470a4204297a07492a1a971a47171402140a4977194917442707140
private theorem box27031_8_gram170_checked : box27031_8_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram169_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram170_run (by decide +kernel)

private def box27031_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram169_right.bind (run row27031Orientation.signs 13 0x974292a1a97174a042a021a0a470a270a1409174a074a4717140))).map Grid.toRows)
private def box27031_8_gram171_run0 : Option (Grid 12) := box27031_8_gram171_run0Rows.map Grid.ofRows
private theorem box27031_8_gram171_run0_eq : (box27031_8_gram169_right.bind (run row27031Orientation.signs 13 0x974292a1a97174a042a021a0a470a270a1409174a074a4717140)) = box27031_8_gram171_run0 := by decide +kernel

private theorem box27031_8_gram171_run : box27031_8_gram169_right.bind (run row27031Orientation.signs 13 0x974292a1a97174a042a021a0a470a270a1409174a074a4717140) = box27031_8_gram171_run0 :=
  box27031_8_gram171_run0_eq

def box27031_8_gram171 : Tree 12 := .close 13 0x974292a1a97174a042a021a0a470a270a1409174a074a4717140
private theorem box27031_8_gram171_checked : box27031_8_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram169_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram171_run (by decide +kernel)

def box27031_8_gram169 : Tree 12 := .split 7 0x7130423132a0a270427073407320 4 7 (-137782141837352) box27031_8_gram170 box27031_8_gram171
private theorem box27031_8_gram169_checked : box27031_8_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram169_run box27031_8_gram169_left_eq box27031_8_gram169_right_eq box27031_8_gram170_checked box27031_8_gram171_checked

def box27031_8_gram165 : Tree 12 := .split 6 0x213032a0a270a430a130a310 0 7 (91561698861648) box27031_8_gram166 box27031_8_gram169
private theorem box27031_8_gram165_checked : box27031_8_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram164_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram165_run box27031_8_gram165_left_eq box27031_8_gram165_right_eq box27031_8_gram166_checked box27031_8_gram169_checked

private def box27031_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram164_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram172_run0 : Option (Grid 12) := box27031_8_gram172_run0Rows.map Grid.ofRows
private theorem box27031_8_gram172_run0_eq : (box27031_8_gram164_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram172_run0 := by decide +kernel

private theorem box27031_8_gram172_run : box27031_8_gram164_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram172_run0 :=
  box27031_8_gram172_run0_eq

private def box27031_8_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram172_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram172_left : Option (Grid 12) := box27031_8_gram172_leftRows.map Grid.ofRows
private theorem box27031_8_gram172_left_eq : splitChild? row27031Orientation.signs box27031_8_gram172_run0 0 0 0 7 (91561698861648) false = box27031_8_gram172_left := by decide +kernel

private def box27031_8_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram172_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram172_right : Option (Grid 12) := box27031_8_gram172_rightRows.map Grid.ofRows
private theorem box27031_8_gram172_right_eq : splitChild? row27031Orientation.signs box27031_8_gram172_run0 0 0 0 7 (91561698861648) true = box27031_8_gram172_right := by decide +kernel

private def box27031_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram172_left.bind (run row27031Orientation.signs 5 0xa47074a9a49774a0a470))).map Grid.toRows)
private def box27031_8_gram173_run0 : Option (Grid 12) := box27031_8_gram173_run0Rows.map Grid.ofRows
private theorem box27031_8_gram173_run0_eq : (box27031_8_gram172_left.bind (run row27031Orientation.signs 5 0xa47074a9a49774a0a470)) = box27031_8_gram173_run0 := by decide +kernel

private theorem box27031_8_gram173_run : box27031_8_gram172_left.bind (run row27031Orientation.signs 5 0xa47074a9a49774a0a470) = box27031_8_gram173_run0 :=
  box27031_8_gram173_run0_eq

def box27031_8_gram173 : Tree 12 := .close 5 0xa47074a9a49774a0a470
private theorem box27031_8_gram173_checked : box27031_8_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram173_run (by decide +kernel)

private def box27031_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram172_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a174a0a470a940a140214074a990a7a497a974917474a042a0a470a2707140))).map Grid.toRows)
private def box27031_8_gram174_run0 : Option (Grid 12) := box27031_8_gram174_run0Rows.map Grid.ofRows
private theorem box27031_8_gram174_run0_eq : (box27031_8_gram172_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a174a0a470a940a140214074a990a7a497a974917474a042a0a470a2707140)) = box27031_8_gram174_run0 := by decide +kernel

private theorem box27031_8_gram174_run : box27031_8_gram172_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a174a0a470a940a140214074a990a7a497a974917474a042a0a470a2707140) = box27031_8_gram174_run0 :=
  box27031_8_gram174_run0_eq

def box27031_8_gram174 : Tree 12 := .close 20 0xa094a9749074907292a174a0a470a940a140214074a990a7a497a974917474a042a0a470a2707140
private theorem box27031_8_gram174_checked : box27031_8_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram172_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram174_run (by decide +kernel)

def box27031_8_gram172 : Tree 12 := .split 1 0xa430 0 7 (91561698861648) box27031_8_gram173 box27031_8_gram174
private theorem box27031_8_gram172_checked : box27031_8_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram164_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram172_run box27031_8_gram172_left_eq box27031_8_gram172_right_eq box27031_8_gram173_checked box27031_8_gram174_checked

def box27031_8_gram164 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram165 box27031_8_gram172
private theorem box27031_8_gram164_checked : box27031_8_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram148_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram164_run box27031_8_gram164_left_eq box27031_8_gram164_right_eq box27031_8_gram165_checked box27031_8_gram172_checked

def box27031_8_gram148 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27031_8_gram149 box27031_8_gram164
private theorem box27031_8_gram148_checked : box27031_8_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram126_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram148_run box27031_8_gram148_left_eq box27031_8_gram148_right_eq box27031_8_gram149_checked box27031_8_gram164_checked

def box27031_8_gram126 : Tree 12 := .split 0 0x0 0 7 (68451477373796) box27031_8_gram127 box27031_8_gram148
private theorem box27031_8_gram126_checked : box27031_8_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram125_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram126_run box27031_8_gram126_left_eq box27031_8_gram126_right_eq box27031_8_gram127_checked box27031_8_gram148_checked

private def box27031_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram125_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram175_run0 : Option (Grid 12) := box27031_8_gram175_run0Rows.map Grid.ofRows
private theorem box27031_8_gram175_run0_eq : (box27031_8_gram125_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram175_run0 := by decide +kernel

private theorem box27031_8_gram175_run : box27031_8_gram125_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram175_run0 :=
  box27031_8_gram175_run0_eq

private def box27031_8_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram175_run0 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram175_left : Option (Grid 12) := box27031_8_gram175_leftRows.map Grid.ofRows
private theorem box27031_8_gram175_left_eq : splitChild? row27031Orientation.signs box27031_8_gram175_run0 0 0 0 7 (68451477373796) false = box27031_8_gram175_left := by decide +kernel

private def box27031_8_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram175_run0 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram175_right : Option (Grid 12) := box27031_8_gram175_rightRows.map Grid.ofRows
private theorem box27031_8_gram175_right_eq : splitChild? row27031Orientation.signs box27031_8_gram175_run0 0 0 0 7 (68451477373796) true = box27031_8_gram175_right := by decide +kernel

private def box27031_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram175_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_8_gram176_run0 : Option (Grid 12) := box27031_8_gram176_run0Rows.map Grid.ofRows
private theorem box27031_8_gram176_run0_eq : (box27031_8_gram175_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_8_gram176_run0 := by decide +kernel

private theorem box27031_8_gram176_run : box27031_8_gram175_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_8_gram176_run0 :=
  box27031_8_gram176_run0_eq

private def box27031_8_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram176_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram176_left : Option (Grid 12) := box27031_8_gram176_leftRows.map Grid.ofRows
private theorem box27031_8_gram176_left_eq : splitChild? row27031Orientation.signs box27031_8_gram176_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram176_left := by decide +kernel

private def box27031_8_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram176_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram176_right : Option (Grid 12) := box27031_8_gram176_rightRows.map Grid.ofRows
private theorem box27031_8_gram176_right_eq : splitChild? row27031Orientation.signs box27031_8_gram176_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram176_right := by decide +kernel

private def box27031_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram176_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_8_gram177_run0 : Option (Grid 12) := box27031_8_gram177_run0Rows.map Grid.ofRows
private theorem box27031_8_gram177_run0_eq : (box27031_8_gram176_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_8_gram177_run0 := by decide +kernel

private theorem box27031_8_gram177_run : box27031_8_gram176_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_8_gram177_run0 :=
  box27031_8_gram177_run0_eq

def box27031_8_gram177 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_8_gram177_checked : box27031_8_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram176_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram177_run (by decide +kernel)

private def box27031_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram176_right.bind (run row27031Orientation.signs 11 0x10949174907474a0714074a9a49771a4a97474a0a470))).map Grid.toRows)
private def box27031_8_gram178_run0 : Option (Grid 12) := box27031_8_gram178_run0Rows.map Grid.ofRows
private theorem box27031_8_gram178_run0_eq : (box27031_8_gram176_right.bind (run row27031Orientation.signs 11 0x10949174907474a0714074a9a49771a4a97474a0a470)) = box27031_8_gram178_run0 := by decide +kernel

private theorem box27031_8_gram178_run : box27031_8_gram176_right.bind (run row27031Orientation.signs 11 0x10949174907474a0714074a9a49771a4a97474a0a470) = box27031_8_gram178_run0 :=
  box27031_8_gram178_run0_eq

def box27031_8_gram178 : Tree 12 := .close 11 0x10949174907474a0714074a9a49771a4a97474a0a470
private theorem box27031_8_gram178_checked : box27031_8_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram176_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram178_run (by decide +kernel)

def box27031_8_gram176 : Tree 12 := .split 1 0x90a7 4 7 (-160892363325204) box27031_8_gram177 box27031_8_gram178
private theorem box27031_8_gram176_checked : box27031_8_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram175_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram176_run box27031_8_gram176_left_eq box27031_8_gram176_right_eq box27031_8_gram177_checked box27031_8_gram178_checked

private def box27031_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram175_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_8_gram179_run0 : Option (Grid 12) := box27031_8_gram179_run0Rows.map Grid.ofRows
private theorem box27031_8_gram179_run0_eq : (box27031_8_gram175_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_8_gram179_run0 := by decide +kernel

private theorem box27031_8_gram179_run : box27031_8_gram175_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_8_gram179_run0 :=
  box27031_8_gram179_run0_eq

private def box27031_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram179_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram179_left : Option (Grid 12) := box27031_8_gram179_leftRows.map Grid.ofRows
private theorem box27031_8_gram179_left_eq : splitChild? row27031Orientation.signs box27031_8_gram179_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram179_left := by decide +kernel

private def box27031_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram179_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram179_right : Option (Grid 12) := box27031_8_gram179_rightRows.map Grid.ofRows
private theorem box27031_8_gram179_right_eq : splitChild? row27031Orientation.signs box27031_8_gram179_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram179_right := by decide +kernel

private def box27031_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram179_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_8_gram180_run0 : Option (Grid 12) := box27031_8_gram180_run0Rows.map Grid.ofRows
private theorem box27031_8_gram180_run0_eq : (box27031_8_gram179_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_8_gram180_run0 := by decide +kernel

private theorem box27031_8_gram180_run : box27031_8_gram179_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_8_gram180_run0 :=
  box27031_8_gram180_run0_eq

private def box27031_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram180_run0 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram180_left : Option (Grid 12) := box27031_8_gram180_leftRows.map Grid.ofRows
private theorem box27031_8_gram180_left_eq : splitChild? row27031Orientation.signs box27031_8_gram180_run0 0 0 0 10 (-42269787852095) false = box27031_8_gram180_left := by decide +kernel

private def box27031_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram180_run0 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram180_right : Option (Grid 12) := box27031_8_gram180_rightRows.map Grid.ofRows
private theorem box27031_8_gram180_right_eq : splitChild? row27031Orientation.signs box27031_8_gram180_run0 0 0 0 10 (-42269787852095) true = box27031_8_gram180_right := by decide +kernel

private def box27031_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram180_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram181_run0 : Option (Grid 12) := box27031_8_gram181_run0Rows.map Grid.ofRows
private theorem box27031_8_gram181_run0_eq : (box27031_8_gram180_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram181_run0 := by decide +kernel

private theorem box27031_8_gram181_run : box27031_8_gram180_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram181_run0 :=
  box27031_8_gram181_run0_eq

private def box27031_8_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram181_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram181_left : Option (Grid 12) := box27031_8_gram181_leftRows.map Grid.ofRows
private theorem box27031_8_gram181_left_eq : splitChild? row27031Orientation.signs box27031_8_gram181_run0 0 0 0 7 (91561698861648) false = box27031_8_gram181_left := by decide +kernel

private def box27031_8_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram181_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram181_right : Option (Grid 12) := box27031_8_gram181_rightRows.map Grid.ofRows
private theorem box27031_8_gram181_right_eq : splitChild? row27031Orientation.signs box27031_8_gram181_run0 0 0 0 7 (91561698861648) true = box27031_8_gram181_right := by decide +kernel

private def box27031_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram181_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_8_gram182_run0 : Option (Grid 12) := box27031_8_gram182_run0Rows.map Grid.ofRows
private theorem box27031_8_gram182_run0_eq : (box27031_8_gram181_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_8_gram182_run0 := by decide +kernel

private theorem box27031_8_gram182_run : box27031_8_gram181_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_8_gram182_run0 :=
  box27031_8_gram182_run0_eq

def box27031_8_gram182 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_8_gram182_checked : box27031_8_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram181_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram182_run (by decide +kernel)

private def box27031_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram181_right.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_8_gram183_run0 : Option (Grid 12) := box27031_8_gram183_run0Rows.map Grid.ofRows
private theorem box27031_8_gram183_run0_eq : (box27031_8_gram181_right.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_8_gram183_run0 := by decide +kernel

private theorem box27031_8_gram183_run : box27031_8_gram181_right.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_8_gram183_run0 :=
  box27031_8_gram183_run0_eq

private def box27031_8_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram183_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram183_left : Option (Grid 12) := box27031_8_gram183_leftRows.map Grid.ofRows
private theorem box27031_8_gram183_left_eq : splitChild? row27031Orientation.signs box27031_8_gram183_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram183_left := by decide +kernel

private def box27031_8_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram183_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram183_right : Option (Grid 12) := box27031_8_gram183_rightRows.map Grid.ofRows
private theorem box27031_8_gram183_right_eq : splitChild? row27031Orientation.signs box27031_8_gram183_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram183_right := by decide +kernel

private def box27031_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram183_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a497))).map Grid.toRows)
private def box27031_8_gram184_run0 : Option (Grid 12) := box27031_8_gram184_run0Rows.map Grid.ofRows
private theorem box27031_8_gram184_run0_eq : (box27031_8_gram183_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a497)) = box27031_8_gram184_run0 := by decide +kernel

private theorem box27031_8_gram184_run : box27031_8_gram183_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a497) = box27031_8_gram184_run0 :=
  box27031_8_gram184_run0_eq

def box27031_8_gram184 : Tree 12 := .close 6 0xa970a92092a790a4a974a497
private theorem box27031_8_gram184_checked : box27031_8_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram183_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram184_run (by decide +kernel)

private def box27031_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram183_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_8_gram185_run0 : Option (Grid 12) := box27031_8_gram185_run0Rows.map Grid.ofRows
private theorem box27031_8_gram185_run0_eq : (box27031_8_gram183_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_8_gram185_run0 := by decide +kernel

private theorem box27031_8_gram185_run : box27031_8_gram183_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_8_gram185_run0 :=
  box27031_8_gram185_run0_eq

def box27031_8_gram185 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_8_gram185_checked : box27031_8_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram183_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram185_run (by decide +kernel)

def box27031_8_gram183 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-184002584813056) box27031_8_gram184 box27031_8_gram185
private theorem box27031_8_gram183_checked : box27031_8_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram181_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram183_run box27031_8_gram183_left_eq box27031_8_gram183_right_eq box27031_8_gram184_checked box27031_8_gram185_checked

def box27031_8_gram181 : Tree 12 := .split 1 0xa430 0 7 (91561698861648) box27031_8_gram182 box27031_8_gram183
private theorem box27031_8_gram181_checked : box27031_8_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram180_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram181_run box27031_8_gram181_left_eq box27031_8_gram181_right_eq box27031_8_gram182_checked box27031_8_gram183_checked

private theorem box27031_8_gram186_run : box27031_8_gram180_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram180_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram180_right

private def box27031_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram180_right 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram186_left : Option (Grid 12) := box27031_8_gram186_leftRows.map Grid.ofRows
private theorem box27031_8_gram186_left_eq : splitChild? row27031Orientation.signs box27031_8_gram180_right 0 0 0 7 (91561698861648) false = box27031_8_gram186_left := by decide +kernel

private def box27031_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram180_right 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram186_right : Option (Grid 12) := box27031_8_gram186_rightRows.map Grid.ofRows
private theorem box27031_8_gram186_right_eq : splitChild? row27031Orientation.signs box27031_8_gram180_right 0 0 0 7 (91561698861648) true = box27031_8_gram186_right := by decide +kernel

private def box27031_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram186_left.bind (run row27031Orientation.signs 8 0x91747130734073a0a34090a7a470a270))).map Grid.toRows)
private def box27031_8_gram187_run0 : Option (Grid 12) := box27031_8_gram187_run0Rows.map Grid.ofRows
private theorem box27031_8_gram187_run0_eq : (box27031_8_gram186_left.bind (run row27031Orientation.signs 8 0x91747130734073a0a34090a7a470a270)) = box27031_8_gram187_run0 := by decide +kernel

private theorem box27031_8_gram187_run : box27031_8_gram186_left.bind (run row27031Orientation.signs 8 0x91747130734073a0a34090a7a470a270) = box27031_8_gram187_run0 :=
  box27031_8_gram187_run0_eq

private def box27031_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram187_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram187_left : Option (Grid 12) := box27031_8_gram187_leftRows.map Grid.ofRows
private theorem box27031_8_gram187_left_eq : splitChild? row27031Orientation.signs box27031_8_gram187_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram187_left := by decide +kernel

private def box27031_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram187_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram187_right : Option (Grid 12) := box27031_8_gram187_rightRows.map Grid.ofRows
private theorem box27031_8_gram187_right_eq : splitChild? row27031Orientation.signs box27031_8_gram187_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram187_right := by decide +kernel

private def box27031_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram187_left.bind (run row27031Orientation.signs 6 0x907292a090a4a97490717140))).map Grid.toRows)
private def box27031_8_gram188_run0 : Option (Grid 12) := box27031_8_gram188_run0Rows.map Grid.ofRows
private theorem box27031_8_gram188_run0_eq : (box27031_8_gram187_left.bind (run row27031Orientation.signs 6 0x907292a090a4a97490717140)) = box27031_8_gram188_run0 := by decide +kernel

private theorem box27031_8_gram188_run : box27031_8_gram187_left.bind (run row27031Orientation.signs 6 0x907292a090a4a97490717140) = box27031_8_gram188_run0 :=
  box27031_8_gram188_run0_eq

def box27031_8_gram188 : Tree 12 := .close 6 0x907292a090a4a97490717140
private theorem box27031_8_gram188_checked : box27031_8_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram187_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram188_run (by decide +kernel)

private def box27031_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram187_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_8_gram189_run0 : Option (Grid 12) := box27031_8_gram189_run0Rows.map Grid.ofRows
private theorem box27031_8_gram189_run0_eq : (box27031_8_gram187_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_8_gram189_run0 := by decide +kernel

private theorem box27031_8_gram189_run : box27031_8_gram187_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_8_gram189_run0 :=
  box27031_8_gram189_run0_eq

def box27031_8_gram189 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_8_gram189_checked : box27031_8_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram187_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram189_run (by decide +kernel)

def box27031_8_gram187 : Tree 12 := .split 8 0x91747130734073a0a34090a7a470a270 4 7 (-184002584813056) box27031_8_gram188 box27031_8_gram189
private theorem box27031_8_gram187_checked : box27031_8_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram186_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram187_run box27031_8_gram187_left_eq box27031_8_gram187_right_eq box27031_8_gram188_checked box27031_8_gram189_checked

private def box27031_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram186_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_8_gram190_run0 : Option (Grid 12) := box27031_8_gram190_run0Rows.map Grid.ofRows
private theorem box27031_8_gram190_run0_eq : (box27031_8_gram186_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_8_gram190_run0 := by decide +kernel

private theorem box27031_8_gram190_run : box27031_8_gram186_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_8_gram190_run0 :=
  box27031_8_gram190_run0_eq

private def box27031_8_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram190_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram190_left : Option (Grid 12) := box27031_8_gram190_leftRows.map Grid.ofRows
private theorem box27031_8_gram190_left_eq : splitChild? row27031Orientation.signs box27031_8_gram190_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram190_left := by decide +kernel

private def box27031_8_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram190_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram190_right : Option (Grid 12) := box27031_8_gram190_rightRows.map Grid.ofRows
private theorem box27031_8_gram190_right_eq : splitChild? row27031Orientation.signs box27031_8_gram190_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram190_right := by decide +kernel

private def box27031_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram190_left.bind (run row27031Orientation.signs 9 0xa940a92090a4a974907292a7a497a974a470))).map Grid.toRows)
private def box27031_8_gram191_run0 : Option (Grid 12) := box27031_8_gram191_run0Rows.map Grid.ofRows
private theorem box27031_8_gram191_run0_eq : (box27031_8_gram190_left.bind (run row27031Orientation.signs 9 0xa940a92090a4a974907292a7a497a974a470)) = box27031_8_gram191_run0 := by decide +kernel

private theorem box27031_8_gram191_run : box27031_8_gram190_left.bind (run row27031Orientation.signs 9 0xa940a92090a4a974907292a7a497a974a470) = box27031_8_gram191_run0 :=
  box27031_8_gram191_run0_eq

def box27031_8_gram191 : Tree 12 := .close 9 0xa940a92090a4a974907292a7a497a974a470
private theorem box27031_8_gram191_checked : box27031_8_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram190_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram191_run (by decide +kernel)

private def box27031_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram190_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_8_gram192_run0 : Option (Grid 12) := box27031_8_gram192_run0Rows.map Grid.ofRows
private theorem box27031_8_gram192_run0_eq : (box27031_8_gram190_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_8_gram192_run0 := by decide +kernel

private theorem box27031_8_gram192_run : box27031_8_gram190_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_8_gram192_run0 :=
  box27031_8_gram192_run0_eq

def box27031_8_gram192 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_8_gram192_checked : box27031_8_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram190_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram192_run (by decide +kernel)

def box27031_8_gram190 : Tree 12 := .split 2 0x90a7a270 4 7 (-184002584813056) box27031_8_gram191 box27031_8_gram192
private theorem box27031_8_gram190_checked : box27031_8_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram190_run box27031_8_gram190_left_eq box27031_8_gram190_right_eq box27031_8_gram191_checked box27031_8_gram192_checked

def box27031_8_gram186 : Tree 12 := .split 0 0x0 0 7 (91561698861648) box27031_8_gram187 box27031_8_gram190
private theorem box27031_8_gram186_checked : box27031_8_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram180_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram186_run box27031_8_gram186_left_eq box27031_8_gram186_right_eq box27031_8_gram187_checked box27031_8_gram190_checked

def box27031_8_gram180 : Tree 12 := .split 1 0xa497 0 10 (-42269787852095) box27031_8_gram181 box27031_8_gram186
private theorem box27031_8_gram180_checked : box27031_8_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram179_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram180_run box27031_8_gram180_left_eq box27031_8_gram180_right_eq box27031_8_gram181_checked box27031_8_gram186_checked

private theorem box27031_8_gram193_run : box27031_8_gram179_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram179_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram179_right

private def box27031_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram179_right 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram193_left : Option (Grid 12) := box27031_8_gram193_leftRows.map Grid.ofRows
private theorem box27031_8_gram193_left_eq : splitChild? row27031Orientation.signs box27031_8_gram179_right 0 0 0 10 (-42269787852095) false = box27031_8_gram193_left := by decide +kernel

private def box27031_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram179_right 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram193_right : Option (Grid 12) := box27031_8_gram193_rightRows.map Grid.ofRows
private theorem box27031_8_gram193_right_eq : splitChild? row27031Orientation.signs box27031_8_gram179_right 0 0 0 10 (-42269787852095) true = box27031_8_gram193_right := by decide +kernel

private def box27031_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram193_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_8_gram194_run0 : Option (Grid 12) := box27031_8_gram194_run0Rows.map Grid.ofRows
private theorem box27031_8_gram194_run0_eq : (box27031_8_gram193_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_8_gram194_run0 := by decide +kernel

private theorem box27031_8_gram194_run : box27031_8_gram193_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_8_gram194_run0 :=
  box27031_8_gram194_run0_eq

def box27031_8_gram194 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_8_gram194_checked : box27031_8_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram193_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram194_run (by decide +kernel)

private def box27031_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram193_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_8_gram195_run0 : Option (Grid 12) := box27031_8_gram195_run0Rows.map Grid.ofRows
private theorem box27031_8_gram195_run0_eq : (box27031_8_gram193_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_8_gram195_run0 := by decide +kernel

private theorem box27031_8_gram195_run : box27031_8_gram193_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_8_gram195_run0 :=
  box27031_8_gram195_run0_eq

def box27031_8_gram195 : Tree 12 := .close 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_8_gram195_checked : box27031_8_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram193_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram195_run (by decide +kernel)

def box27031_8_gram193 : Tree 12 := .split 0 0x0 0 10 (-42269787852095) box27031_8_gram194 box27031_8_gram195
private theorem box27031_8_gram193_checked : box27031_8_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram179_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram193_run box27031_8_gram193_left_eq box27031_8_gram193_right_eq box27031_8_gram194_checked box27031_8_gram195_checked

def box27031_8_gram179 : Tree 12 := .split 1 0x7340 4 7 (-160892363325204) box27031_8_gram180 box27031_8_gram193
private theorem box27031_8_gram179_checked : box27031_8_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram175_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram179_run box27031_8_gram179_left_eq box27031_8_gram179_right_eq box27031_8_gram180_checked box27031_8_gram193_checked

def box27031_8_gram175 : Tree 12 := .split 1 0xa430 0 7 (68451477373796) box27031_8_gram176 box27031_8_gram179
private theorem box27031_8_gram175_checked : box27031_8_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram125_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram175_run box27031_8_gram175_left_eq box27031_8_gram175_right_eq box27031_8_gram176_checked box27031_8_gram179_checked

def box27031_8_gram125 : Tree 12 := .split 2 0xa4977194 0 10 (-65818790487640) box27031_8_gram126 box27031_8_gram175
private theorem box27031_8_gram125_checked : box27031_8_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram124_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram125_run box27031_8_gram125_left_eq box27031_8_gram125_right_eq box27031_8_gram126_checked box27031_8_gram175_checked

private theorem box27031_8_gram196_run : box27031_8_gram124_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram124_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram124_right

private def box27031_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram124_right 0 0 0 10 (-65818790487640) false).map Grid.toRows)
private def box27031_8_gram196_left : Option (Grid 12) := box27031_8_gram196_leftRows.map Grid.ofRows
private theorem box27031_8_gram196_left_eq : splitChild? row27031Orientation.signs box27031_8_gram124_right 0 0 0 10 (-65818790487640) false = box27031_8_gram196_left := by decide +kernel

private def box27031_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram124_right 0 0 0 10 (-65818790487640) true).map Grid.toRows)
private def box27031_8_gram196_right : Option (Grid 12) := box27031_8_gram196_rightRows.map Grid.ofRows
private theorem box27031_8_gram196_right_eq : splitChild? row27031Orientation.signs box27031_8_gram124_right 0 0 0 10 (-65818790487640) true = box27031_8_gram196_right := by decide +kernel

private def box27031_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram196_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_8_gram197_run0 : Option (Grid 12) := box27031_8_gram197_run0Rows.map Grid.ofRows
private theorem box27031_8_gram197_run0_eq : (box27031_8_gram196_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_8_gram197_run0 := by decide +kernel

private theorem box27031_8_gram197_run : box27031_8_gram196_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_8_gram197_run0 :=
  box27031_8_gram197_run0_eq

private def box27031_8_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram197_run0 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram197_left : Option (Grid 12) := box27031_8_gram197_leftRows.map Grid.ofRows
private theorem box27031_8_gram197_left_eq : splitChild? row27031Orientation.signs box27031_8_gram197_run0 0 0 0 7 (68451477373796) false = box27031_8_gram197_left := by decide +kernel

private def box27031_8_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram197_run0 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram197_right : Option (Grid 12) := box27031_8_gram197_rightRows.map Grid.ofRows
private theorem box27031_8_gram197_right_eq : splitChild? row27031Orientation.signs box27031_8_gram197_run0 0 0 0 7 (68451477373796) true = box27031_8_gram197_right := by decide +kernel

private def box27031_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram197_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120))).map Grid.toRows)
private def box27031_8_gram198_run0 : Option (Grid 12) := box27031_8_gram198_run0Rows.map Grid.ofRows
private theorem box27031_8_gram198_run0_eq : (box27031_8_gram197_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120)) = box27031_8_gram198_run0 := by decide +kernel

private theorem box27031_8_gram198_run : box27031_8_gram197_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120) = box27031_8_gram198_run0 :=
  box27031_8_gram198_run0_eq

def box27031_8_gram198 : Tree 12 := .close 13 0xa074a041a470a430a3707340734171407130734173a071407120
private theorem box27031_8_gram198_checked : box27031_8_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram197_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram198_run (by decide +kernel)

private def box27031_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram197_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_8_gram199_run0 : Option (Grid 12) := box27031_8_gram199_run0Rows.map Grid.ofRows
private theorem box27031_8_gram199_run0_eq : (box27031_8_gram197_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_8_gram199_run0 := by decide +kernel

private theorem box27031_8_gram199_run : box27031_8_gram197_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_8_gram199_run0 :=
  box27031_8_gram199_run0_eq

private def box27031_8_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram199_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram199_left : Option (Grid 12) := box27031_8_gram199_leftRows.map Grid.ofRows
private theorem box27031_8_gram199_left_eq : splitChild? row27031Orientation.signs box27031_8_gram199_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram199_left := by decide +kernel

private def box27031_8_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram199_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram199_right : Option (Grid 12) := box27031_8_gram199_rightRows.map Grid.ofRows
private theorem box27031_8_gram199_right_eq : splitChild? row27031Orientation.signs box27031_8_gram199_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram199_right := by decide +kernel

private theorem box27031_8_gram200_run : box27031_8_gram199_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram199_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram199_left

private def box27031_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram199_left 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram200_left : Option (Grid 12) := box27031_8_gram200_leftRows.map Grid.ofRows
private theorem box27031_8_gram200_left_eq : splitChild? row27031Orientation.signs box27031_8_gram199_left 0 0 0 10 (-89367793123185) false = box27031_8_gram200_left := by decide +kernel

private def box27031_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram199_left 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram200_right : Option (Grid 12) := box27031_8_gram200_rightRows.map Grid.ofRows
private theorem box27031_8_gram200_right_eq : splitChild? row27031Orientation.signs box27031_8_gram199_left 0 0 0 10 (-89367793123185) true = box27031_8_gram200_right := by decide +kernel

private def box27031_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram200_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410))).map Grid.toRows)
private def box27031_8_gram201_run0 : Option (Grid 12) := box27031_8_gram201_run0Rows.map Grid.ofRows
private theorem box27031_8_gram201_run0_eq : (box27031_8_gram200_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410)) = box27031_8_gram201_run0 := by decide +kernel

private theorem box27031_8_gram201_run : box27031_8_gram200_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410) = box27031_8_gram201_run0 :=
  box27031_8_gram201_run0_eq

def box27031_8_gram201 : Tree 12 := .close 9 0x70a47084807487a084a074a0a470a430a410
private theorem box27031_8_gram201_checked : box27031_8_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram201_run (by decide +kernel)

private def box27031_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram200_right.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_8_gram202_run0 : Option (Grid 12) := box27031_8_gram202_run0Rows.map Grid.ofRows
private theorem box27031_8_gram202_run0_eq : (box27031_8_gram200_right.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_8_gram202_run0 := by decide +kernel

private theorem box27031_8_gram202_run : box27031_8_gram200_right.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_8_gram202_run0 :=
  box27031_8_gram202_run0_eq

private def box27031_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram202_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram202_left : Option (Grid 12) := box27031_8_gram202_leftRows.map Grid.ofRows
private theorem box27031_8_gram202_left_eq : splitChild? row27031Orientation.signs box27031_8_gram202_run0 0 0 0 7 (91561698861648) false = box27031_8_gram202_left := by decide +kernel

private def box27031_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram202_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram202_right : Option (Grid 12) := box27031_8_gram202_rightRows.map Grid.ofRows
private theorem box27031_8_gram202_right_eq : splitChild? row27031Orientation.signs box27031_8_gram202_run0 0 0 0 7 (91561698861648) true = box27031_8_gram202_right := by decide +kernel

private def box27031_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram202_left.bind (run row27031Orientation.signs 7 0xa074a47171407130734171407120))).map Grid.toRows)
private def box27031_8_gram203_run0 : Option (Grid 12) := box27031_8_gram203_run0Rows.map Grid.ofRows
private theorem box27031_8_gram203_run0_eq : (box27031_8_gram202_left.bind (run row27031Orientation.signs 7 0xa074a47171407130734171407120)) = box27031_8_gram203_run0 := by decide +kernel

private theorem box27031_8_gram203_run : box27031_8_gram202_left.bind (run row27031Orientation.signs 7 0xa074a47171407130734171407120) = box27031_8_gram203_run0 :=
  box27031_8_gram203_run0_eq

def box27031_8_gram203 : Tree 12 := .close 7 0xa074a47171407130734171407120
private theorem box27031_8_gram203_checked : box27031_8_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram202_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram203_run (by decide +kernel)

private def box27031_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram202_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_8_gram204_run0 : Option (Grid 12) := box27031_8_gram204_run0Rows.map Grid.ofRows
private theorem box27031_8_gram204_run0_eq : (box27031_8_gram202_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_8_gram204_run0 := by decide +kernel

private theorem box27031_8_gram204_run : box27031_8_gram202_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_8_gram204_run0 :=
  box27031_8_gram204_run0_eq

def box27031_8_gram204 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_8_gram204_checked : box27031_8_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram204_run (by decide +kernel)

def box27031_8_gram202 : Tree 12 := .split 3 0x73a0a130a410 0 7 (91561698861648) box27031_8_gram203 box27031_8_gram204
private theorem box27031_8_gram202_checked : box27031_8_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram200_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram202_run box27031_8_gram202_left_eq box27031_8_gram202_right_eq box27031_8_gram203_checked box27031_8_gram204_checked

def box27031_8_gram200 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram201 box27031_8_gram202
private theorem box27031_8_gram200_checked : box27031_8_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram199_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram200_run box27031_8_gram200_left_eq box27031_8_gram200_right_eq box27031_8_gram201_checked box27031_8_gram202_checked

private def box27031_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram199_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140))).map Grid.toRows)
private def box27031_8_gram205_run0 : Option (Grid 12) := box27031_8_gram205_run0Rows.map Grid.ofRows
private theorem box27031_8_gram205_run0_eq : (box27031_8_gram199_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140)) = box27031_8_gram205_run0 := by decide +kernel

private theorem box27031_8_gram205_run : box27031_8_gram199_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140) = box27031_8_gram205_run0 :=
  box27031_8_gram205_run0_eq

def box27031_8_gram205 : Tree 12 := .close 6 0xa370a34073407341a4707140
private theorem box27031_8_gram205_checked : box27031_8_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram199_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram205_run (by decide +kernel)

def box27031_8_gram199 : Tree 12 := .split 1 0x7120 4 7 (-68451477373796) box27031_8_gram200 box27031_8_gram205
private theorem box27031_8_gram199_checked : box27031_8_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram197_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram199_run box27031_8_gram199_left_eq box27031_8_gram199_right_eq box27031_8_gram200_checked box27031_8_gram205_checked

def box27031_8_gram197 : Tree 12 := .split 1 0xa410 0 7 (68451477373796) box27031_8_gram198 box27031_8_gram199
private theorem box27031_8_gram197_checked : box27031_8_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram196_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram197_run box27031_8_gram197_left_eq box27031_8_gram197_right_eq box27031_8_gram198_checked box27031_8_gram199_checked

private def box27031_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram196_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_8_gram206_run0 : Option (Grid 12) := box27031_8_gram206_run0Rows.map Grid.ofRows
private theorem box27031_8_gram206_run0_eq : (box27031_8_gram196_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_8_gram206_run0 := by decide +kernel

private theorem box27031_8_gram206_run : box27031_8_gram196_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_8_gram206_run0 :=
  box27031_8_gram206_run0_eq

private def box27031_8_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram206_run0 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram206_left : Option (Grid 12) := box27031_8_gram206_leftRows.map Grid.ofRows
private theorem box27031_8_gram206_left_eq : splitChild? row27031Orientation.signs box27031_8_gram206_run0 0 0 0 7 (68451477373796) false = box27031_8_gram206_left := by decide +kernel

private def box27031_8_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram206_run0 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram206_right : Option (Grid 12) := box27031_8_gram206_rightRows.map Grid.ofRows
private theorem box27031_8_gram206_right_eq : splitChild? row27031Orientation.signs box27031_8_gram206_run0 0 0 0 7 (68451477373796) true = box27031_8_gram206_right := by decide +kernel

private def box27031_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram206_left.bind (run row27031Orientation.signs 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_8_gram207_run0 : Option (Grid 12) := box27031_8_gram207_run0Rows.map Grid.ofRows
private theorem box27031_8_gram207_run0_eq : (box27031_8_gram206_left.bind (run row27031Orientation.signs 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120)) = box27031_8_gram207_run0 := by decide +kernel

private theorem box27031_8_gram207_run : box27031_8_gram206_left.bind (run row27031Orientation.signs 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120) = box27031_8_gram207_run0 :=
  box27031_8_gram207_run0_eq

def box27031_8_gram207 : Tree 12 := .close 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120
private theorem box27031_8_gram207_checked : box27031_8_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram206_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram207_run (by decide +kernel)

private def box27031_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram206_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_8_gram208_run0 : Option (Grid 12) := box27031_8_gram208_run0Rows.map Grid.ofRows
private theorem box27031_8_gram208_run0_eq : (box27031_8_gram206_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_8_gram208_run0 := by decide +kernel

private theorem box27031_8_gram208_run : box27031_8_gram206_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_8_gram208_run0 :=
  box27031_8_gram208_run0_eq

private def box27031_8_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram208_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram208_left : Option (Grid 12) := box27031_8_gram208_leftRows.map Grid.ofRows
private theorem box27031_8_gram208_left_eq : splitChild? row27031Orientation.signs box27031_8_gram208_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram208_left := by decide +kernel

private def box27031_8_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram208_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram208_right : Option (Grid 12) := box27031_8_gram208_rightRows.map Grid.ofRows
private theorem box27031_8_gram208_right_eq : splitChild? row27031Orientation.signs box27031_8_gram208_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram208_right := by decide +kernel

private def box27031_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram208_left.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_8_gram209_run0 : Option (Grid 12) := box27031_8_gram209_run0Rows.map Grid.ofRows
private theorem box27031_8_gram209_run0_eq : (box27031_8_gram208_left.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_8_gram209_run0 := by decide +kernel

private theorem box27031_8_gram209_run : box27031_8_gram208_left.bind (run row27031Orientation.signs 2 0x91747140) = box27031_8_gram209_run0 :=
  box27031_8_gram209_run0_eq

private def box27031_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram209_run0 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram209_left : Option (Grid 12) := box27031_8_gram209_leftRows.map Grid.ofRows
private theorem box27031_8_gram209_left_eq : splitChild? row27031Orientation.signs box27031_8_gram209_run0 0 0 0 10 (-42269787852095) false = box27031_8_gram209_left := by decide +kernel

private def box27031_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram209_run0 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram209_right : Option (Grid 12) := box27031_8_gram209_rightRows.map Grid.ofRows
private theorem box27031_8_gram209_right_eq : splitChild? row27031Orientation.signs box27031_8_gram209_run0 0 0 0 10 (-42269787852095) true = box27031_8_gram209_right := by decide +kernel

private def box27031_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram209_left.bind (run row27031Orientation.signs 11 0x7420429792a121a0a140a97442a0a470a270a430a410))).map Grid.toRows)
private def box27031_8_gram210_run0 : Option (Grid 12) := box27031_8_gram210_run0Rows.map Grid.ofRows
private theorem box27031_8_gram210_run0_eq : (box27031_8_gram209_left.bind (run row27031Orientation.signs 11 0x7420429792a121a0a140a97442a0a470a270a430a410)) = box27031_8_gram210_run0 := by decide +kernel

private theorem box27031_8_gram210_run : box27031_8_gram209_left.bind (run row27031Orientation.signs 11 0x7420429792a121a0a140a97442a0a470a270a430a410) = box27031_8_gram210_run0 :=
  box27031_8_gram210_run0_eq

def box27031_8_gram210 : Tree 12 := .close 11 0x7420429792a121a0a140a97442a0a470a270a430a410
private theorem box27031_8_gram210_checked : box27031_8_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram209_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram210_run (by decide +kernel)

private def box27031_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram209_right.bind (run row27031Orientation.signs 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430))).map Grid.toRows)
private def box27031_8_gram211_run0 : Option (Grid 12) := box27031_8_gram211_run0Rows.map Grid.ofRows
private theorem box27031_8_gram211_run0_eq : (box27031_8_gram209_right.bind (run row27031Orientation.signs 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430)) = box27031_8_gram211_run0 := by decide +kernel

private theorem box27031_8_gram211_run : box27031_8_gram209_right.bind (run row27031Orientation.signs 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430) = box27031_8_gram211_run0 :=
  box27031_8_gram211_run0_eq

def box27031_8_gram211 : Tree 12 := .close 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430
private theorem box27031_8_gram211_checked : box27031_8_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram209_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram211_run (by decide +kernel)

def box27031_8_gram209 : Tree 12 := .split 2 0x91747140 0 10 (-42269787852095) box27031_8_gram210 box27031_8_gram211
private theorem box27031_8_gram209_checked : box27031_8_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram208_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram209_run box27031_8_gram209_left_eq box27031_8_gram209_right_eq box27031_8_gram210_checked box27031_8_gram211_checked

private def box27031_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram208_right.bind (run row27031Orientation.signs 10 0xa084804184a0a470a43080a3a370734073417140))).map Grid.toRows)
private def box27031_8_gram212_run0 : Option (Grid 12) := box27031_8_gram212_run0Rows.map Grid.ofRows
private theorem box27031_8_gram212_run0_eq : (box27031_8_gram208_right.bind (run row27031Orientation.signs 10 0xa084804184a0a470a43080a3a370734073417140)) = box27031_8_gram212_run0 := by decide +kernel

private theorem box27031_8_gram212_run : box27031_8_gram208_right.bind (run row27031Orientation.signs 10 0xa084804184a0a470a43080a3a370734073417140) = box27031_8_gram212_run0 :=
  box27031_8_gram212_run0_eq

def box27031_8_gram212 : Tree 12 := .close 10 0xa084804184a0a470a43080a3a370734073417140
private theorem box27031_8_gram212_checked : box27031_8_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram208_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram212_run (by decide +kernel)

def box27031_8_gram208 : Tree 12 := .split 1 0x7120 4 7 (-68451477373796) box27031_8_gram209 box27031_8_gram212
private theorem box27031_8_gram208_checked : box27031_8_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram206_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram208_run box27031_8_gram208_left_eq box27031_8_gram208_right_eq box27031_8_gram209_checked box27031_8_gram212_checked

def box27031_8_gram206 : Tree 12 := .split 1 0xa410 0 7 (68451477373796) box27031_8_gram207 box27031_8_gram208
private theorem box27031_8_gram206_checked : box27031_8_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram196_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram206_run box27031_8_gram206_left_eq box27031_8_gram206_right_eq box27031_8_gram207_checked box27031_8_gram208_checked

def box27031_8_gram196 : Tree 12 := .split 0 0x0 0 10 (-65818790487640) box27031_8_gram197 box27031_8_gram206
private theorem box27031_8_gram196_checked : box27031_8_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram124_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram196_run box27031_8_gram196_left_eq box27031_8_gram196_right_eq box27031_8_gram197_checked box27031_8_gram206_checked

def box27031_8_gram124 : Tree 12 := .split 1 0x9072 4 7 (-114671920349500) box27031_8_gram125 box27031_8_gram196
theorem box27031_8_gram124_checked : box27031_8_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram124_run box27031_8_gram124_left_eq box27031_8_gram124_right_eq box27031_8_gram125_checked box27031_8_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
