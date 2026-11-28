module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram97_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_25_gram121_run0 : Option (Grid 12) := box30328_25_gram121_run0Rows.map Grid.ofRows
private theorem box30328_25_gram121_run0_eq : (box30328_25_gram97_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_25_gram121_run0 := by decide +kernel

private theorem box30328_25_gram121_run : box30328_25_gram97_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_25_gram121_run0 :=
  box30328_25_gram121_run0_eq

private def box30328_25_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram121_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram121_left : Option (Grid 12) := box30328_25_gram121_leftRows.map Grid.ofRows
private theorem box30328_25_gram121_left_eq : splitChild? row30328Orientation.signs box30328_25_gram121_run0 0 0 0 5 (95180821442663) false = box30328_25_gram121_left := by decide +kernel

private def box30328_25_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram121_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram121_right : Option (Grid 12) := box30328_25_gram121_rightRows.map Grid.ofRows
private theorem box30328_25_gram121_right_eq : splitChild? row30328Orientation.signs box30328_25_gram121_run0 0 0 0 5 (95180821442663) true = box30328_25_gram121_right := by decide +kernel

private def box30328_25_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram121_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram122_run0 : Option (Grid 12) := box30328_25_gram122_run0Rows.map Grid.ofRows
private theorem box30328_25_gram122_run0_eq : (box30328_25_gram121_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram122_run0 := by decide +kernel

private theorem box30328_25_gram122_run : box30328_25_gram121_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram122_run0 :=
  box30328_25_gram122_run0_eq

private def box30328_25_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram122_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram122_left : Option (Grid 12) := box30328_25_gram122_leftRows.map Grid.ofRows
private theorem box30328_25_gram122_left_eq : splitChild? row30328Orientation.signs box30328_25_gram122_run0 0 0 0 7 (140544712837054) false = box30328_25_gram122_left := by decide +kernel

private def box30328_25_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram122_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram122_right : Option (Grid 12) := box30328_25_gram122_rightRows.map Grid.ofRows
private theorem box30328_25_gram122_right_eq : splitChild? row30328Orientation.signs box30328_25_gram122_run0 0 0 0 7 (140544712837054) true = box30328_25_gram122_right := by decide +kernel

private theorem box30328_25_gram123_run : box30328_25_gram122_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram122_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram122_left

private def box30328_25_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram122_left 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram123_left : Option (Grid 12) := box30328_25_gram123_leftRows.map Grid.ofRows
private theorem box30328_25_gram123_left_eq : splitChild? row30328Orientation.signs box30328_25_gram122_left 0 0 5 7 (-147067109458813) false = box30328_25_gram123_left := by decide +kernel

private def box30328_25_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram122_left 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram123_right : Option (Grid 12) := box30328_25_gram123_rightRows.map Grid.ofRows
private theorem box30328_25_gram123_right_eq : splitChild? row30328Orientation.signs box30328_25_gram122_left 0 0 5 7 (-147067109458813) true = box30328_25_gram123_right := by decide +kernel

private def box30328_25_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram123_left.bind (run row30328Orientation.signs 2 0xba75a072))).map Grid.toRows)
private def box30328_25_gram124_run0 : Option (Grid 12) := box30328_25_gram124_run0Rows.map Grid.ofRows
private theorem box30328_25_gram124_run0_eq : (box30328_25_gram123_left.bind (run row30328Orientation.signs 2 0xba75a072)) = box30328_25_gram124_run0 := by decide +kernel

private theorem box30328_25_gram124_run : box30328_25_gram123_left.bind (run row30328Orientation.signs 2 0xba75a072) = box30328_25_gram124_run0 :=
  box30328_25_gram124_run0_eq

private def box30328_25_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram124_run0 0 0 0 5 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram124_left : Option (Grid 12) := box30328_25_gram124_leftRows.map Grid.ofRows
private theorem box30328_25_gram124_left_eq : splitChild? row30328Orientation.signs box30328_25_gram124_run0 0 0 0 5 (83839848594065) false = box30328_25_gram124_left := by decide +kernel

private def box30328_25_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram124_run0 0 0 0 5 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram124_right : Option (Grid 12) := box30328_25_gram124_rightRows.map Grid.ofRows
private theorem box30328_25_gram124_right_eq : splitChild? row30328Orientation.signs box30328_25_gram124_run0 0 0 0 5 (83839848594065) true = box30328_25_gram124_right := by decide +kernel

private theorem box30328_25_gram125_run : box30328_25_gram124_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram124_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram124_left

private def box30328_25_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram124_left 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram125_left : Option (Grid 12) := box30328_25_gram125_leftRows.map Grid.ofRows
private theorem box30328_25_gram125_left_eq : splitChild? row30328Orientation.signs box30328_25_gram124_left 0 0 0 7 (129203739988456) false = box30328_25_gram125_left := by decide +kernel

private def box30328_25_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram124_left 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram125_right : Option (Grid 12) := box30328_25_gram125_rightRows.map Grid.ofRows
private theorem box30328_25_gram125_right_eq : splitChild? row30328Orientation.signs box30328_25_gram124_left 0 0 0 7 (129203739988456) true = box30328_25_gram125_right := by decide +kernel

private def box30328_25_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram125_left.bind (run row30328Orientation.signs 5 0xa072a05272a0a2707250))).map Grid.toRows)
private def box30328_25_gram126_run0 : Option (Grid 12) := box30328_25_gram126_run0Rows.map Grid.ofRows
private theorem box30328_25_gram126_run0_eq : (box30328_25_gram125_left.bind (run row30328Orientation.signs 5 0xa072a05272a0a2707250)) = box30328_25_gram126_run0 := by decide +kernel

private theorem box30328_25_gram126_run : box30328_25_gram125_left.bind (run row30328Orientation.signs 5 0xa072a05272a0a2707250) = box30328_25_gram126_run0 :=
  box30328_25_gram126_run0_eq

def box30328_25_gram126 : Tree 12 := .close 5 0xa072a05272a0a2707250
private theorem box30328_25_gram126_checked : box30328_25_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram126_run (by decide +kernel)

private def box30328_25_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram125_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230))).map Grid.toRows)
private def box30328_25_gram127_run0 : Option (Grid 12) := box30328_25_gram127_run0Rows.map Grid.ofRows
private theorem box30328_25_gram127_run0_eq : (box30328_25_gram125_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230)) = box30328_25_gram127_run0 := by decide +kernel

private theorem box30328_25_gram127_run : box30328_25_gram125_right.bind (run row30328Orientation.signs 6 0x70a5a075a073a07272507230) = box30328_25_gram127_run0 :=
  box30328_25_gram127_run0_eq

def box30328_25_gram127 : Tree 12 := .close 6 0x70a5a075a073a07272507230
private theorem box30328_25_gram127_checked : box30328_25_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram125_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram127_run (by decide +kernel)

def box30328_25_gram125 : Tree 12 := .split 0 0x0 0 7 (129203739988456) box30328_25_gram126 box30328_25_gram127
private theorem box30328_25_gram125_checked : box30328_25_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram125_run box30328_25_gram125_left_eq box30328_25_gram125_right_eq box30328_25_gram126_checked box30328_25_gram127_checked

private theorem box30328_25_gram128_run : box30328_25_gram124_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram124_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram124_right

private def box30328_25_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram124_right 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram128_left : Option (Grid 12) := box30328_25_gram128_leftRows.map Grid.ofRows
private theorem box30328_25_gram128_left_eq : splitChild? row30328Orientation.signs box30328_25_gram124_right 0 0 0 7 (129203739988456) false = box30328_25_gram128_left := by decide +kernel

private def box30328_25_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram124_right 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram128_right : Option (Grid 12) := box30328_25_gram128_rightRows.map Grid.ofRows
private theorem box30328_25_gram128_right_eq : splitChild? row30328Orientation.signs box30328_25_gram124_right 0 0 0 7 (129203739988456) true = box30328_25_gram128_right := by decide +kernel

private def box30328_25_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram128_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250))).map Grid.toRows)
private def box30328_25_gram129_run0 : Option (Grid 12) := box30328_25_gram129_run0Rows.map Grid.ofRows
private theorem box30328_25_gram129_run0_eq : (box30328_25_gram128_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250)) = box30328_25_gram129_run0 := by decide +kernel

private theorem box30328_25_gram129_run : box30328_25_gram128_left.bind (run row30328Orientation.signs 5 0xa075a072a052a2707250) = box30328_25_gram129_run0 :=
  box30328_25_gram129_run0_eq

def box30328_25_gram129 : Tree 12 := .close 5 0xa075a072a052a2707250
private theorem box30328_25_gram129_checked : box30328_25_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram129_run (by decide +kernel)

private def box30328_25_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram128_right.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075b073a073a07272507230))).map Grid.toRows)
private def box30328_25_gram130_run0 : Option (Grid 12) := box30328_25_gram130_run0Rows.map Grid.ofRows
private theorem box30328_25_gram130_run0_eq : (box30328_25_gram128_right.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075b073a073a07272507230)) = box30328_25_gram130_run0 := by decide +kernel

private theorem box30328_25_gram130_run : box30328_25_gram128_right.bind (run row30328Orientation.signs 10 0xb750b0a750a7b0a5a075b073a073a07272507230) = box30328_25_gram130_run0 :=
  box30328_25_gram130_run0_eq

def box30328_25_gram130 : Tree 12 := .close 10 0xb750b0a750a7b0a5a075b073a073a07272507230
private theorem box30328_25_gram130_checked : box30328_25_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram130_run (by decide +kernel)

def box30328_25_gram128 : Tree 12 := .split 0 0x0 0 7 (129203739988456) box30328_25_gram129 box30328_25_gram130
private theorem box30328_25_gram128_checked : box30328_25_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram128_run box30328_25_gram128_left_eq box30328_25_gram128_right_eq box30328_25_gram129_checked box30328_25_gram130_checked

def box30328_25_gram124 : Tree 12 := .split 2 0xba75a072 0 5 (83839848594065) box30328_25_gram125 box30328_25_gram128
private theorem box30328_25_gram124_checked : box30328_25_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram124_run box30328_25_gram124_left_eq box30328_25_gram124_right_eq box30328_25_gram125_checked box30328_25_gram128_checked

private def box30328_25_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram123_right.bind (run row30328Orientation.signs 14 0xb0a5b075a0727210b0a7a0b571a572a0a1b7b0a771a5ba75a0727120))).map Grid.toRows)
private def box30328_25_gram131_run0 : Option (Grid 12) := box30328_25_gram131_run0Rows.map Grid.ofRows
private theorem box30328_25_gram131_run0_eq : (box30328_25_gram123_right.bind (run row30328Orientation.signs 14 0xb0a5b075a0727210b0a7a0b571a572a0a1b7b0a771a5ba75a0727120)) = box30328_25_gram131_run0 := by decide +kernel

private theorem box30328_25_gram131_run : box30328_25_gram123_right.bind (run row30328Orientation.signs 14 0xb0a5b075a0727210b0a7a0b571a572a0a1b7b0a771a5ba75a0727120) = box30328_25_gram131_run0 :=
  box30328_25_gram131_run0_eq

def box30328_25_gram131 : Tree 12 := .close 14 0xb0a5b075a0727210b0a7a0b571a572a0a1b7b0a771a5ba75a0727120
private theorem box30328_25_gram131_checked : box30328_25_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram131_run (by decide +kernel)

def box30328_25_gram123 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram124 box30328_25_gram131
private theorem box30328_25_gram123_checked : box30328_25_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram122_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram123_run box30328_25_gram123_left_eq box30328_25_gram123_right_eq box30328_25_gram124_checked box30328_25_gram131_checked

private def box30328_25_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram122_right.bind (run row30328Orientation.signs 11 0x6072a13253207120312053a7a372327072a6a6727230))).map Grid.toRows)
private def box30328_25_gram132_run0 : Option (Grid 12) := box30328_25_gram132_run0Rows.map Grid.ofRows
private theorem box30328_25_gram132_run0_eq : (box30328_25_gram122_right.bind (run row30328Orientation.signs 11 0x6072a13253207120312053a7a372327072a6a6727230)) = box30328_25_gram132_run0 := by decide +kernel

private theorem box30328_25_gram132_run : box30328_25_gram122_right.bind (run row30328Orientation.signs 11 0x6072a13253207120312053a7a372327072a6a6727230) = box30328_25_gram132_run0 :=
  box30328_25_gram132_run0_eq

private def box30328_25_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram132_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram132_left : Option (Grid 12) := box30328_25_gram132_leftRows.map Grid.ofRows
private theorem box30328_25_gram132_left_eq : splitChild? row30328Orientation.signs box30328_25_gram132_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram132_left := by decide +kernel

private def box30328_25_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram132_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram132_right : Option (Grid 12) := box30328_25_gram132_rightRows.map Grid.ofRows
private theorem box30328_25_gram132_right_eq : splitChild? row30328Orientation.signs box30328_25_gram132_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram132_right := by decide +kernel

private def box30328_25_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram132_left.bind (run row30328Orientation.signs 17 0x706360727260762063206073637263b8b3a5865053208053325053b7b3a5ba756572))).map Grid.toRows)
private def box30328_25_gram133_run0 : Option (Grid 12) := box30328_25_gram133_run0Rows.map Grid.ofRows
private theorem box30328_25_gram133_run0_eq : (box30328_25_gram132_left.bind (run row30328Orientation.signs 17 0x706360727260762063206073637263b8b3a5865053208053325053b7b3a5ba756572)) = box30328_25_gram133_run0 := by decide +kernel

private theorem box30328_25_gram133_run : box30328_25_gram132_left.bind (run row30328Orientation.signs 17 0x706360727260762063206073637263b8b3a5865053208053325053b7b3a5ba756572) = box30328_25_gram133_run0 :=
  box30328_25_gram133_run0_eq

def box30328_25_gram133 : Tree 12 := .close 17 0x706360727260762063206073637263b8b3a5865053208053325053b7b3a5ba756572
private theorem box30328_25_gram133_checked : box30328_25_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram132_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram133_run (by decide +kernel)

private def box30328_25_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram132_right.bind (run row30328Orientation.signs 11 0x7032325153703120321053b731b7b3a7b3a571a5ba75))).map Grid.toRows)
private def box30328_25_gram134_run0 : Option (Grid 12) := box30328_25_gram134_run0Rows.map Grid.ofRows
private theorem box30328_25_gram134_run0_eq : (box30328_25_gram132_right.bind (run row30328Orientation.signs 11 0x7032325153703120321053b731b7b3a7b3a571a5ba75)) = box30328_25_gram134_run0 := by decide +kernel

private theorem box30328_25_gram134_run : box30328_25_gram132_right.bind (run row30328Orientation.signs 11 0x7032325153703120321053b731b7b3a7b3a571a5ba75) = box30328_25_gram134_run0 :=
  box30328_25_gram134_run0_eq

def box30328_25_gram134 : Tree 12 := .close 11 0x7032325153703120321053b731b7b3a7b3a571a5ba75
private theorem box30328_25_gram134_checked : box30328_25_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram132_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram134_run (by decide +kernel)

def box30328_25_gram132 : Tree 12 := .split 11 0x6072a13253207120312053a7a372327072a6a6727230 5 7 (-147067109458813) box30328_25_gram133 box30328_25_gram134
private theorem box30328_25_gram132_checked : box30328_25_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram132_run box30328_25_gram132_left_eq box30328_25_gram132_right_eq box30328_25_gram133_checked box30328_25_gram134_checked

def box30328_25_gram122 : Tree 12 := .split 1 0x2150 0 7 (140544712837054) box30328_25_gram123 box30328_25_gram132
private theorem box30328_25_gram122_checked : box30328_25_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram121_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram122_run box30328_25_gram122_left_eq box30328_25_gram122_right_eq box30328_25_gram123_checked box30328_25_gram132_checked

private def box30328_25_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram121_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_25_gram135_run0 : Option (Grid 12) := box30328_25_gram135_run0Rows.map Grid.ofRows
private theorem box30328_25_gram135_run0_eq : (box30328_25_gram121_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_25_gram135_run0 := by decide +kernel

private theorem box30328_25_gram135_run : box30328_25_gram121_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_25_gram135_run0 :=
  box30328_25_gram135_run0_eq

private def box30328_25_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram135_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram135_left : Option (Grid 12) := box30328_25_gram135_leftRows.map Grid.ofRows
private theorem box30328_25_gram135_left_eq : splitChild? row30328Orientation.signs box30328_25_gram135_run0 0 0 0 7 (140544712837054) false = box30328_25_gram135_left := by decide +kernel

private def box30328_25_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram135_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram135_right : Option (Grid 12) := box30328_25_gram135_rightRows.map Grid.ofRows
private theorem box30328_25_gram135_right_eq : splitChild? row30328Orientation.signs box30328_25_gram135_run0 0 0 0 7 (140544712837054) true = box30328_25_gram135_right := by decide +kernel

private theorem box30328_25_gram136_run : box30328_25_gram135_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram135_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram135_left

private def box30328_25_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram135_left 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram136_left : Option (Grid 12) := box30328_25_gram136_leftRows.map Grid.ofRows
private theorem box30328_25_gram136_left_eq : splitChild? row30328Orientation.signs box30328_25_gram135_left 0 0 5 7 (-147067109458813) false = box30328_25_gram136_left := by decide +kernel

private def box30328_25_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram135_left 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram136_right : Option (Grid 12) := box30328_25_gram136_rightRows.map Grid.ofRows
private theorem box30328_25_gram136_right_eq : splitChild? row30328Orientation.signs box30328_25_gram135_left 0 0 5 7 (-147067109458813) true = box30328_25_gram136_right := by decide +kernel

private def box30328_25_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram136_left.bind (run row30328Orientation.signs 4 0xa07271a5a1b5ba75))).map Grid.toRows)
private def box30328_25_gram137_run0 : Option (Grid 12) := box30328_25_gram137_run0Rows.map Grid.ofRows
private theorem box30328_25_gram137_run0_eq : (box30328_25_gram136_left.bind (run row30328Orientation.signs 4 0xa07271a5a1b5ba75)) = box30328_25_gram137_run0 := by decide +kernel

private theorem box30328_25_gram137_run : box30328_25_gram136_left.bind (run row30328Orientation.signs 4 0xa07271a5a1b5ba75) = box30328_25_gram137_run0 :=
  box30328_25_gram137_run0_eq

private def box30328_25_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram137_run0 0 0 0 5 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram137_left : Option (Grid 12) := box30328_25_gram137_leftRows.map Grid.ofRows
private theorem box30328_25_gram137_left_eq : splitChild? row30328Orientation.signs box30328_25_gram137_run0 0 0 0 5 (106521794291261) false = box30328_25_gram137_left := by decide +kernel

private def box30328_25_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram137_run0 0 0 0 5 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram137_right : Option (Grid 12) := box30328_25_gram137_rightRows.map Grid.ofRows
private theorem box30328_25_gram137_right_eq : splitChild? row30328Orientation.signs box30328_25_gram137_run0 0 0 0 5 (106521794291261) true = box30328_25_gram137_right := by decide +kernel

private def box30328_25_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram137_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150))).map Grid.toRows)
private def box30328_25_gram138_run0 : Option (Grid 12) := box30328_25_gram138_run0Rows.map Grid.ofRows
private theorem box30328_25_gram138_run0_eq : (box30328_25_gram137_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150)) = box30328_25_gram138_run0 := by decide +kernel

private theorem box30328_25_gram138_run : box30328_25_gram137_left.bind (run row30328Orientation.signs 4 0x71a5a1b771202150) = box30328_25_gram138_run0 :=
  box30328_25_gram138_run0_eq

private def box30328_25_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram138_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram138_left : Option (Grid 12) := box30328_25_gram138_leftRows.map Grid.ofRows
private theorem box30328_25_gram138_left_eq : splitChild? row30328Orientation.signs box30328_25_gram138_run0 0 0 0 7 (129203739988456) false = box30328_25_gram138_left := by decide +kernel

private def box30328_25_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram138_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram138_right : Option (Grid 12) := box30328_25_gram138_rightRows.map Grid.ofRows
private theorem box30328_25_gram138_right_eq : splitChild? row30328Orientation.signs box30328_25_gram138_run0 0 0 0 7 (129203739988456) true = box30328_25_gram138_right := by decide +kernel

private def box30328_25_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram138_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a072b271a27032707250715071207210))).map Grid.toRows)
private def box30328_25_gram139_run0 : Option (Grid 12) := box30328_25_gram139_run0Rows.map Grid.ofRows
private theorem box30328_25_gram139_run0_eq : (box30328_25_gram138_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a072b271a27032707250715071207210)) = box30328_25_gram139_run0 := by decide +kernel

private theorem box30328_25_gram139_run : box30328_25_gram138_left.bind (run row30328Orientation.signs 13 0xb0a5b075b073b3a2a372a072b271a27032707250715071207210) = box30328_25_gram139_run0 :=
  box30328_25_gram139_run0_eq

def box30328_25_gram139 : Tree 12 := .close 13 0xb0a5b075b073b3a2a372a072b271a27032707250715071207210
private theorem box30328_25_gram139_checked : box30328_25_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram139_run (by decide +kernel)

private def box30328_25_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram138_right.bind (run row30328Orientation.signs 32 0x652060b8b08780b660b56583b07387538653805363726072b35272a0537086505320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a26572a372a07272a086505320a120712053a7a0738073a372a0726072327072507230))).map Grid.toRows)
private def box30328_25_gram140_run0 : Option (Grid 12) := box30328_25_gram140_run0Rows.map Grid.ofRows
private theorem box30328_25_gram140_run0_eq : (box30328_25_gram138_right.bind (run row30328Orientation.signs 32 0x652060b8b08780b660b56583b07387538653805363726072b35272a0537086505320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a26572a372a07272a086505320a120712053a7a0738073a372a0726072327072507230)) = box30328_25_gram140_run0 := by decide +kernel

private def box30328_25_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram140_run0.bind (run row30328Orientation.signs 14 0x652060b8b08780b660b56583b07387538653805363726072b35272a0))).map Grid.toRows)
private def box30328_25_gram140_run32 : Option (Grid 12) := box30328_25_gram140_run32Rows.map Grid.ofRows
private theorem box30328_25_gram140_run32_eq : (box30328_25_gram140_run0.bind (run row30328Orientation.signs 14 0x652060b8b08780b660b56583b07387538653805363726072b35272a0)) = box30328_25_gram140_run32 := by decide +kernel

private theorem box30328_25_gram140_run : box30328_25_gram138_right.bind (run row30328Orientation.signs 46 0x652060b8b08780b660b56583b07387538653805363726072b35272a0537086505320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a26572a372a07272a086505320a120712053a7a0738073a372a0726072327072507230) = box30328_25_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x652060b8b08780b660b56583b07387538653805363726072b35272a0537086505320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a26572a372a07272a086505320a120712053a7a0738073a372a0726072327072507230 box30328_25_gram140_run0_eq (box30328_25_gram140_run32_eq)

def box30328_25_gram140 : Tree 12 := .close 46 0x652060b8b08780b660b56583b07387538653805363726072b35272a0537086505320b210321063b853b731b7b3a5b1a571a5b0a5a175b073b3a26572a372a07272a086505320a120712053a7a0738073a372a0726072327072507230
private theorem box30328_25_gram140_checked : box30328_25_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram140_run (by decide +kernel)

def box30328_25_gram138 : Tree 12 := .split 4 0x71a5a1b771202150 0 7 (129203739988456) box30328_25_gram139 box30328_25_gram140
private theorem box30328_25_gram138_checked : box30328_25_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram137_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram138_run box30328_25_gram138_left_eq box30328_25_gram138_right_eq box30328_25_gram139_checked box30328_25_gram140_checked

private def box30328_25_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram137_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram141_run0 : Option (Grid 12) := box30328_25_gram141_run0Rows.map Grid.ofRows
private theorem box30328_25_gram141_run0_eq : (box30328_25_gram137_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram141_run0 := by decide +kernel

private theorem box30328_25_gram141_run : box30328_25_gram137_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram141_run0 :=
  box30328_25_gram141_run0_eq

private def box30328_25_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram141_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram141_left : Option (Grid 12) := box30328_25_gram141_leftRows.map Grid.ofRows
private theorem box30328_25_gram141_left_eq : splitChild? row30328Orientation.signs box30328_25_gram141_run0 0 0 0 7 (129203739988456) false = box30328_25_gram141_left := by decide +kernel

private def box30328_25_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram141_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram141_right : Option (Grid 12) := box30328_25_gram141_rightRows.map Grid.ofRows
private theorem box30328_25_gram141_right_eq : splitChild? row30328Orientation.signs box30328_25_gram141_run0 0 0 0 7 (129203739988456) true = box30328_25_gram141_right := by decide +kernel

private def box30328_25_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram141_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b053705320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120))).map Grid.toRows)
private def box30328_25_gram142_run0 : Option (Grid 12) := box30328_25_gram142_run0Rows.map Grid.ofRows
private theorem box30328_25_gram142_run0_eq : (box30328_25_gram141_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b053705320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120)) = box30328_25_gram142_run0 := by decide +kernel

private def box30328_25_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram142_run0.bind (run row30328Orientation.signs 1 0x3276))).map Grid.toRows)
private def box30328_25_gram142_run32 : Option (Grid 12) := box30328_25_gram142_run32Rows.map Grid.ofRows
private theorem box30328_25_gram142_run32_eq : (box30328_25_gram142_run0.bind (run row30328Orientation.signs 1 0x3276)) = box30328_25_gram142_run32 := by decide +kernel

private theorem box30328_25_gram142_run : box30328_25_gram141_left.bind (run row30328Orientation.signs 33 0x327676b572b56385b26565838653637265b053705320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120) = box30328_25_gram142_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x327676b572b56385b26565838653637265b053705320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120 box30328_25_gram142_run0_eq (box30328_25_gram142_run32_eq)

def box30328_25_gram142 : Tree 12 := .close 33 0x327676b572b56385b26565838653637265b053705320321053b7b073b3a03170a3723172a0726072b052b271327086507210b0a771a5a1756572a172607272a07120
private theorem box30328_25_gram142_checked : box30328_25_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram142_run (by decide +kernel)

private def box30328_25_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram141_right.bind (run row30328Orientation.signs 32 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a053207120b21053a7b2a7b0a7a0738073a372a072327072507230))).map Grid.toRows)
private def box30328_25_gram143_run0 : Option (Grid 12) := box30328_25_gram143_run0Rows.map Grid.ofRows
private theorem box30328_25_gram143_run0_eq : (box30328_25_gram141_right.bind (run row30328Orientation.signs 32 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a053207120b21053a7b2a7b0a7a0738073a372a072327072507230)) = box30328_25_gram143_run0 := by decide +kernel

private def box30328_25_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram143_run0.bind (run row30328Orientation.signs 22 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0))).map Grid.toRows)
private def box30328_25_gram143_run32 : Option (Grid 12) := box30328_25_gram143_run32Rows.map Grid.ofRows
private theorem box30328_25_gram143_run32_eq : (box30328_25_gram143_run0.bind (run row30328Orientation.signs 22 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0)) = box30328_25_gram143_run32 := by decide +kernel

private theorem box30328_25_gram143_run : box30328_25_gram141_right.bind (run row30328Orientation.signs 54 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a053207120b21053a7b2a7b0a7a0738073a372a072327072507230) = box30328_25_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a053207120b21053a7b2a7b0a7a0738073a372a072327072507230 box30328_25_gram143_run0_eq (box30328_25_gram143_run32_eq)

def box30328_25_gram143 : Tree 12 := .close 54 0x52b6b286b265658386538253637265b05320b210321063b853b731b782b6b3a5b073a3726072b052b3a072a0865082305320b210321031b7b3a5b1a571a5a175b073b3a26572a372a172a0726072b05272a053207120b21053a7b2a7b0a7a0738073a372a072327072507230
private theorem box30328_25_gram143_checked : box30328_25_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram143_run (by decide +kernel)

def box30328_25_gram141 : Tree 12 := .split 1 0x2150 0 7 (129203739988456) box30328_25_gram142 box30328_25_gram143
private theorem box30328_25_gram141_checked : box30328_25_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram137_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram141_run box30328_25_gram141_left_eq box30328_25_gram141_right_eq box30328_25_gram142_checked box30328_25_gram143_checked

def box30328_25_gram137 : Tree 12 := .split 4 0xa07271a5a1b5ba75 0 5 (106521794291261) box30328_25_gram138 box30328_25_gram141
private theorem box30328_25_gram137_checked : box30328_25_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram136_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram137_run box30328_25_gram137_left_eq box30328_25_gram137_right_eq box30328_25_gram138_checked box30328_25_gram141_checked

private def box30328_25_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram136_right.bind (run row30328Orientation.signs 20 0x53a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b1a5a1b7b1a5a1b771a5a1b7ba757120))).map Grid.toRows)
private def box30328_25_gram144_run0 : Option (Grid 12) := box30328_25_gram144_run0Rows.map Grid.ofRows
private theorem box30328_25_gram144_run0_eq : (box30328_25_gram136_right.bind (run row30328Orientation.signs 20 0x53a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b1a5a1b7b1a5a1b771a5a1b7ba757120)) = box30328_25_gram144_run0 := by decide +kernel

private theorem box30328_25_gram144_run : box30328_25_gram136_right.bind (run row30328Orientation.signs 20 0x53a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b1a5a1b7b1a5a1b771a5a1b7ba757120) = box30328_25_gram144_run0 :=
  box30328_25_gram144_run0_eq

private def box30328_25_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram144_run0 0 0 0 5 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram144_left : Option (Grid 12) := box30328_25_gram144_leftRows.map Grid.ofRows
private theorem box30328_25_gram144_left_eq : splitChild? row30328Orientation.signs box30328_25_gram144_run0 0 0 0 5 (106521794291261) false = box30328_25_gram144_left := by decide +kernel

private def box30328_25_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram144_run0 0 0 0 5 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram144_right : Option (Grid 12) := box30328_25_gram144_rightRows.map Grid.ofRows
private theorem box30328_25_gram144_right_eq : splitChild? row30328Orientation.signs box30328_25_gram144_run0 0 0 0 5 (106521794291261) true = box30328_25_gram144_right := by decide +kernel

private def box30328_25_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram144_left.bind (run row30328Orientation.signs 13 0x50717150753053207120321053b731b7b3a5a372325021505320))).map Grid.toRows)
private def box30328_25_gram145_run0 : Option (Grid 12) := box30328_25_gram145_run0Rows.map Grid.ofRows
private theorem box30328_25_gram145_run0_eq : (box30328_25_gram144_left.bind (run row30328Orientation.signs 13 0x50717150753053207120321053b731b7b3a5a372325021505320)) = box30328_25_gram145_run0 := by decide +kernel

private theorem box30328_25_gram145_run : box30328_25_gram144_left.bind (run row30328Orientation.signs 13 0x50717150753053207120321053b731b7b3a5a372325021505320) = box30328_25_gram145_run0 :=
  box30328_25_gram145_run0_eq

def box30328_25_gram145 : Tree 12 := .close 13 0x50717150753053207120321053b731b7b3a5a372325021505320
private theorem box30328_25_gram145_checked : box30328_25_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram145_run (by decide +kernel)

private def box30328_25_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram144_right.bind (run row30328Orientation.signs 20 0xa075a0737053a0727251537071507130531053b731b7b3a5a3725320712031207210321031722150))).map Grid.toRows)
private def box30328_25_gram146_run0 : Option (Grid 12) := box30328_25_gram146_run0Rows.map Grid.ofRows
private theorem box30328_25_gram146_run0_eq : (box30328_25_gram144_right.bind (run row30328Orientation.signs 20 0xa075a0737053a0727251537071507130531053b731b7b3a5a3725320712031207210321031722150)) = box30328_25_gram146_run0 := by decide +kernel

private theorem box30328_25_gram146_run : box30328_25_gram144_right.bind (run row30328Orientation.signs 20 0xa075a0737053a0727251537071507130531053b731b7b3a5a3725320712031207210321031722150) = box30328_25_gram146_run0 :=
  box30328_25_gram146_run0_eq

def box30328_25_gram146 : Tree 12 := .close 20 0xa075a0737053a0727251537071507130531053b731b7b3a5a3725320712031207210321031722150
private theorem box30328_25_gram146_checked : box30328_25_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram146_run (by decide +kernel)

def box30328_25_gram144 : Tree 12 := .split 20 0x53a7a37232707210b1a571a5a175a1b7b1a571a5a1b7b3a7b1a5a1b7b1a5a1b771a5a1b7ba757120 0 5 (106521794291261) box30328_25_gram145 box30328_25_gram146
private theorem box30328_25_gram144_checked : box30328_25_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram144_run box30328_25_gram144_left_eq box30328_25_gram144_right_eq box30328_25_gram145_checked box30328_25_gram146_checked

def box30328_25_gram136 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram137 box30328_25_gram144
private theorem box30328_25_gram136_checked : box30328_25_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram136_run box30328_25_gram136_left_eq box30328_25_gram136_right_eq box30328_25_gram137_checked box30328_25_gram144_checked

private def box30328_25_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram135_right.bind (run row30328Orientation.signs 20 0x53a7a3726372a0728230532072a6a67265726072327072a6a67272a6a67272a6a0738073a6727230))).map Grid.toRows)
private def box30328_25_gram147_run0 : Option (Grid 12) := box30328_25_gram147_run0Rows.map Grid.ofRows
private theorem box30328_25_gram147_run0_eq : (box30328_25_gram135_right.bind (run row30328Orientation.signs 20 0x53a7a3726372a0728230532072a6a67265726072327072a6a67272a6a67272a6a0738073a6727230)) = box30328_25_gram147_run0 := by decide +kernel

private theorem box30328_25_gram147_run : box30328_25_gram135_right.bind (run row30328Orientation.signs 20 0x53a7a3726372a0728230532072a6a67265726072327072a6a67272a6a67272a6a0738073a6727230) = box30328_25_gram147_run0 :=
  box30328_25_gram147_run0_eq

private def box30328_25_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram147_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram147_left : Option (Grid 12) := box30328_25_gram147_leftRows.map Grid.ofRows
private theorem box30328_25_gram147_left_eq : splitChild? row30328Orientation.signs box30328_25_gram147_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram147_left := by decide +kernel

private def box30328_25_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram147_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram147_right : Option (Grid 12) := box30328_25_gram147_rightRows.map Grid.ofRows
private theorem box30328_25_gram147_right_eq : splitChild? row30328Orientation.signs box30328_25_gram147_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram147_right := by decide +kernel

private def box30328_25_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram147_left.bind (run row30328Orientation.signs 32 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052b21063b853b782b6b073b3a06370865065206073b052b21063b8b073b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_25_gram148_run0 : Option (Grid 12) := box30328_25_gram148_run0Rows.map Grid.ofRows
private theorem box30328_25_gram148_run0_eq : (box30328_25_gram147_left.bind (run row30328Orientation.signs 32 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052b21063b853b782b6b073b3a06370865065206073b052b21063b8b073b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7b2a5ba756572)) = box30328_25_gram148_run0 := by decide +kernel

private def box30328_25_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram148_run0.bind (run row30328Orientation.signs 32 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052))).map Grid.toRows)
private def box30328_25_gram148_run32 : Option (Grid 12) := box30328_25_gram148_run32Rows.map Grid.ofRows
private theorem box30328_25_gram148_run32_eq : (box30328_25_gram148_run0.bind (run row30328Orientation.signs 32 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052)) = box30328_25_gram148_run32 := by decide +kernel

private def box30328_25_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram148_run32.bind (run row30328Orientation.signs 13 0x6085867565838073876385638653538263726072706232707260))).map Grid.toRows)
private def box30328_25_gram148_run64 : Option (Grid 12) := box30328_25_gram148_run64Rows.map Grid.ofRows
private theorem box30328_25_gram148_run64_eq : (box30328_25_gram148_run32.bind (run row30328Orientation.signs 13 0x6085867565838073876385638653538263726072706232707260)) = box30328_25_gram148_run64 := by decide +kernel

private theorem box30328_25_gram148_run : box30328_25_gram147_left.bind (run row30328Orientation.signs 77 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052b21063b853b782b6b073b3a06370865065206073b052b21063b8b073b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7b2a5ba756572) = box30328_25_gram148_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052b21063b853b782b6b073b3a06370865065206073b052b21063b8b073b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7b2a5ba756572 box30328_25_gram148_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052 box30328_25_gram148_run32_eq (box30328_25_gram148_run64_eq))

def box30328_25_gram148 : Tree 12 := .close 77 0x60858675658380738763856386535382637260727062327072608250873076206520632082b68765b2656073865380538052637082507620652063b853b782b660738052b3a086508230652063b880b6607386538053b0528052b21063b853b782b6b073b3a06370865065206073b052b21063b8b073b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7b2a5ba756572
private theorem box30328_25_gram148_checked : box30328_25_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram148_run (by decide +kernel)

private def box30328_25_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram147_right.bind (run row30328Orientation.signs 26 0x5320321053b73276b3757263315276325320321063b853b7b3a5315286503250a3b753b7b3a58053a3b753b765a7b3a7b3a5ba75))).map Grid.toRows)
private def box30328_25_gram149_run0 : Option (Grid 12) := box30328_25_gram149_run0Rows.map Grid.ofRows
private theorem box30328_25_gram149_run0_eq : (box30328_25_gram147_right.bind (run row30328Orientation.signs 26 0x5320321053b73276b3757263315276325320321063b853b7b3a5315286503250a3b753b7b3a58053a3b753b765a7b3a7b3a5ba75)) = box30328_25_gram149_run0 := by decide +kernel

private theorem box30328_25_gram149_run : box30328_25_gram147_right.bind (run row30328Orientation.signs 26 0x5320321053b73276b3757263315276325320321063b853b7b3a5315286503250a3b753b7b3a58053a3b753b765a7b3a7b3a5ba75) = box30328_25_gram149_run0 :=
  box30328_25_gram149_run0_eq

def box30328_25_gram149 : Tree 12 := .close 26 0x5320321053b73276b3757263315276325320321063b853b7b3a5315286503250a3b753b7b3a58053a3b753b765a7b3a7b3a5ba75
private theorem box30328_25_gram149_checked : box30328_25_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram149_run (by decide +kernel)

def box30328_25_gram147 : Tree 12 := .split 20 0x53a7a3726372a0728230532072a6a67265726072327072a6a67272a6a67272a6a0738073a6727230 5 7 (-147067109458813) box30328_25_gram148 box30328_25_gram149
private theorem box30328_25_gram147_checked : box30328_25_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram147_run box30328_25_gram147_left_eq box30328_25_gram147_right_eq box30328_25_gram148_checked box30328_25_gram149_checked

def box30328_25_gram135 : Tree 12 := .split 2 0x31202150 0 7 (140544712837054) box30328_25_gram136 box30328_25_gram147
private theorem box30328_25_gram135_checked : box30328_25_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram135_run box30328_25_gram135_left_eq box30328_25_gram135_right_eq box30328_25_gram136_checked box30328_25_gram147_checked

def box30328_25_gram121 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (95180821442663) box30328_25_gram122 box30328_25_gram135
theorem box30328_25_gram121_checked : box30328_25_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram121_run box30328_25_gram121_left_eq box30328_25_gram121_right_eq box30328_25_gram122_checked box30328_25_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
