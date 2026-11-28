module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_0_gram318_run : box36647_0_gram208_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram208_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram208_right

private def box36647_0_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram208_right 0 0 5 6 (90596547554787) false).map Grid.toRows)
private def box36647_0_gram318_left : Option (Grid 11) := box36647_0_gram318_leftRows.map Grid.ofRows
private theorem box36647_0_gram318_left_eq : splitChild? row36647Orientation.signs box36647_0_gram208_right 0 0 5 6 (90596547554787) false = box36647_0_gram318_left := by decide +kernel

private def box36647_0_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram208_right 0 0 5 6 (90596547554787) true).map Grid.toRows)
private def box36647_0_gram318_right : Option (Grid 11) := box36647_0_gram318_rightRows.map Grid.ofRows
private theorem box36647_0_gram318_right_eq : splitChild? row36647Orientation.signs box36647_0_gram208_right 0 0 5 6 (90596547554787) true = box36647_0_gram318_right := by decide +kernel

private def box36647_0_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram318_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_0_gram319_run0 : Option (Grid 11) := box36647_0_gram319_run0Rows.map Grid.ofRows
private theorem box36647_0_gram319_run0_eq : (box36647_0_gram318_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_0_gram319_run0 := by decide +kernel

private theorem box36647_0_gram319_run : box36647_0_gram318_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_0_gram319_run0 :=
  box36647_0_gram319_run0_eq

private def box36647_0_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram319_run0 0 0 4 5 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram319_left : Option (Grid 11) := box36647_0_gram319_leftRows.map Grid.ofRows
private theorem box36647_0_gram319_left_eq : splitChild? row36647Orientation.signs box36647_0_gram319_run0 0 0 4 5 (142622073275567) false = box36647_0_gram319_left := by decide +kernel

private def box36647_0_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram319_run0 0 0 4 5 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram319_right : Option (Grid 11) := box36647_0_gram319_rightRows.map Grid.ofRows
private theorem box36647_0_gram319_right_eq : splitChild? row36647Orientation.signs box36647_0_gram319_run0 0 0 4 5 (142622073275567) true = box36647_0_gram319_right := by decide +kernel

private def box36647_0_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram319_left.bind (run row36647Orientation.signs 8 0x9164915461545461645161546152654121a661949154))).map Grid.toRows)
private def box36647_0_gram320_run0 : Option (Grid 11) := box36647_0_gram320_run0Rows.map Grid.ofRows
private theorem box36647_0_gram320_run0_eq : (box36647_0_gram319_left.bind (run row36647Orientation.signs 8 0x9164915461545461645161546152654121a661949154)) = box36647_0_gram320_run0 := by decide +kernel

private def box36647_0_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram320_run0.bind (run row36647Orientation.signs 3 0x916491546154))).map Grid.toRows)
private def box36647_0_gram320_run8 : Option (Grid 11) := box36647_0_gram320_run8Rows.map Grid.ofRows
private theorem box36647_0_gram320_run8_eq : (box36647_0_gram320_run0.bind (run row36647Orientation.signs 3 0x916491546154)) = box36647_0_gram320_run8 := by decide +kernel

private theorem box36647_0_gram320_run : box36647_0_gram319_left.bind (run row36647Orientation.signs 11 0x9164915461545461645161546152654121a661949154) = box36647_0_gram320_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x9164915461545461645161546152654121a661949154 box36647_0_gram320_run0_eq (box36647_0_gram320_run8_eq)

def box36647_0_gram320 : Tree 11 := .close 11 0x9164915461545461645161546152654121a661949154
private theorem box36647_0_gram320_checked : box36647_0_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram319_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram320_run (by decide +kernel)

private def box36647_0_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram319_right.bind (run row36647Orientation.signs 8 0x425121a66194915495419154954142a69154a4519541))).map Grid.toRows)
private def box36647_0_gram321_run0 : Option (Grid 11) := box36647_0_gram321_run0Rows.map Grid.ofRows
private theorem box36647_0_gram321_run0_eq : (box36647_0_gram319_right.bind (run row36647Orientation.signs 8 0x425121a66194915495419154954142a69154a4519541)) = box36647_0_gram321_run0 := by decide +kernel

private def box36647_0_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram321_run0.bind (run row36647Orientation.signs 3 0x425121a66194))).map Grid.toRows)
private def box36647_0_gram321_run8 : Option (Grid 11) := box36647_0_gram321_run8Rows.map Grid.ofRows
private theorem box36647_0_gram321_run8_eq : (box36647_0_gram321_run0.bind (run row36647Orientation.signs 3 0x425121a66194)) = box36647_0_gram321_run8 := by decide +kernel

private theorem box36647_0_gram321_run : box36647_0_gram319_right.bind (run row36647Orientation.signs 11 0x425121a66194915495419154954142a69154a4519541) = box36647_0_gram321_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121a66194915495419154954142a69154a4519541 box36647_0_gram321_run0_eq (box36647_0_gram321_run8_eq)

private def box36647_0_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram321_run8 0 0 4 6 (-38571021834008) false).map Grid.toRows)
private def box36647_0_gram321_left : Option (Grid 11) := box36647_0_gram321_leftRows.map Grid.ofRows
private theorem box36647_0_gram321_left_eq : splitChild? row36647Orientation.signs box36647_0_gram321_run8 0 0 4 6 (-38571021834008) false = box36647_0_gram321_left := by decide +kernel

private def box36647_0_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram321_run8 0 0 4 6 (-38571021834008) true).map Grid.toRows)
private def box36647_0_gram321_right : Option (Grid 11) := box36647_0_gram321_rightRows.map Grid.ofRows
private theorem box36647_0_gram321_right_eq : splitChild? row36647Orientation.signs box36647_0_gram321_run8 0 0 4 6 (-38571021834008) true = box36647_0_gram321_right := by decide +kernel

private def box36647_0_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram321_left.bind (run row36647Orientation.signs 8 0x6452654254614251654121a661a56542425142a621a66194))).map Grid.toRows)
private def box36647_0_gram322_run0 : Option (Grid 11) := box36647_0_gram322_run0Rows.map Grid.ofRows
private theorem box36647_0_gram322_run0_eq : (box36647_0_gram321_left.bind (run row36647Orientation.signs 8 0x6452654254614251654121a661a56542425142a621a66194)) = box36647_0_gram322_run0 := by decide +kernel

private def box36647_0_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram322_run0.bind (run row36647Orientation.signs 4 0x6452654254614251))).map Grid.toRows)
private def box36647_0_gram322_run8 : Option (Grid 11) := box36647_0_gram322_run8Rows.map Grid.ofRows
private theorem box36647_0_gram322_run8_eq : (box36647_0_gram322_run0.bind (run row36647Orientation.signs 4 0x6452654254614251)) = box36647_0_gram322_run8 := by decide +kernel

private theorem box36647_0_gram322_run : box36647_0_gram321_left.bind (run row36647Orientation.signs 12 0x6452654254614251654121a661a56542425142a621a66194) = box36647_0_gram322_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6452654254614251654121a661a56542425142a621a66194 box36647_0_gram322_run0_eq (box36647_0_gram322_run8_eq)

def box36647_0_gram322 : Tree 11 := .close 12 0x6452654254614251654121a661a56542425142a621a66194
private theorem box36647_0_gram322_checked : box36647_0_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram321_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram322_run (by decide +kernel)

private def box36647_0_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram321_right.bind (run row36647Orientation.signs 4 0xa054a46254626541))).map Grid.toRows)
private def box36647_0_gram323_run0 : Option (Grid 11) := box36647_0_gram323_run0Rows.map Grid.ofRows
private theorem box36647_0_gram323_run0_eq : (box36647_0_gram321_right.bind (run row36647Orientation.signs 4 0xa054a46254626541)) = box36647_0_gram323_run0 := by decide +kernel

private theorem box36647_0_gram323_run : box36647_0_gram321_right.bind (run row36647Orientation.signs 4 0xa054a46254626541) = box36647_0_gram323_run0 :=
  box36647_0_gram323_run0_eq

def box36647_0_gram323 : Tree 11 := .close 4 0xa054a46254626541
private theorem box36647_0_gram323_checked : box36647_0_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram321_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram323_run (by decide +kernel)

def box36647_0_gram321 : Tree 11 := .split 11 0x425121a66194915495419154954142a69154a4519541 4 6 (-38571021834008) box36647_0_gram322 box36647_0_gram323
private theorem box36647_0_gram321_checked : box36647_0_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram319_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram321_run box36647_0_gram321_left_eq box36647_0_gram321_right_eq box36647_0_gram322_checked box36647_0_gram323_checked

def box36647_0_gram319 : Tree 11 := .split 2 0x61a5a265 4 5 (142622073275567) box36647_0_gram320 box36647_0_gram321
private theorem box36647_0_gram319_checked : box36647_0_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram318_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram319_run box36647_0_gram319_left_eq box36647_0_gram319_right_eq box36647_0_gram320_checked box36647_0_gram321_checked

private theorem box36647_0_gram324_run : box36647_0_gram318_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram318_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram318_right

private def box36647_0_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram318_right 0 0 4 5 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram324_left : Option (Grid 11) := box36647_0_gram324_leftRows.map Grid.ofRows
private theorem box36647_0_gram324_left_eq : splitChild? row36647Orientation.signs box36647_0_gram318_right 0 0 4 5 (142622073275567) false = box36647_0_gram324_left := by decide +kernel

private def box36647_0_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram318_right 0 0 4 5 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram324_right : Option (Grid 11) := box36647_0_gram324_rightRows.map Grid.ofRows
private theorem box36647_0_gram324_right_eq : splitChild? row36647Orientation.signs box36647_0_gram318_right 0 0 4 5 (142622073275567) true = box36647_0_gram324_right := by decide +kernel

private theorem box36647_0_gram325_run : box36647_0_gram324_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram324_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram324_left

private def box36647_0_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram324_left 0 0 4 6 (-38571021834008) false).map Grid.toRows)
private def box36647_0_gram325_left : Option (Grid 11) := box36647_0_gram325_leftRows.map Grid.ofRows
private theorem box36647_0_gram325_left_eq : splitChild? row36647Orientation.signs box36647_0_gram324_left 0 0 4 6 (-38571021834008) false = box36647_0_gram325_left := by decide +kernel

private def box36647_0_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram324_left 0 0 4 6 (-38571021834008) true).map Grid.toRows)
private def box36647_0_gram325_right : Option (Grid 11) := box36647_0_gram325_rightRows.map Grid.ofRows
private theorem box36647_0_gram325_right_eq : splitChild? row36647Orientation.signs box36647_0_gram324_left 0 0 4 6 (-38571021834008) true = box36647_0_gram325_right := by decide +kernel

private def box36647_0_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram325_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_0_gram326_run0 : Option (Grid 11) := box36647_0_gram326_run0Rows.map Grid.ofRows
private theorem box36647_0_gram326_run0_eq : (box36647_0_gram325_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_0_gram326_run0 := by decide +kernel

private theorem box36647_0_gram326_run : box36647_0_gram325_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_0_gram326_run0 :=
  box36647_0_gram326_run0_eq

private def box36647_0_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram326_run0 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram326_left : Option (Grid 11) := box36647_0_gram326_leftRows.map Grid.ofRows
private theorem box36647_0_gram326_left_eq : splitChild? row36647Orientation.signs box36647_0_gram326_run0 0 0 5 6 (142622073275567) false = box36647_0_gram326_left := by decide +kernel

private def box36647_0_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram326_run0 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram326_right : Option (Grid 11) := box36647_0_gram326_rightRows.map Grid.ofRows
private theorem box36647_0_gram326_right_eq : splitChild? row36647Orientation.signs box36647_0_gram326_run0 0 0 5 6 (142622073275567) true = box36647_0_gram326_right := by decide +kernel

private def box36647_0_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram326_left.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a621a5a2656152))).map Grid.toRows)
private def box36647_0_gram327_run0 : Option (Grid 11) := box36647_0_gram327_run0Rows.map Grid.ofRows
private theorem box36647_0_gram327_run0_eq : (box36647_0_gram326_left.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a621a5a2656152)) = box36647_0_gram327_run0 := by decide +kernel

private def box36647_0_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram327_run0.bind (run row36647Orientation.signs 5 0x61949164615454626452))).map Grid.toRows)
private def box36647_0_gram327_run8 : Option (Grid 11) := box36647_0_gram327_run8Rows.map Grid.ofRows
private theorem box36647_0_gram327_run8_eq : (box36647_0_gram327_run0.bind (run row36647Orientation.signs 5 0x61949164615454626452)) = box36647_0_gram327_run8 := by decide +kernel

private theorem box36647_0_gram327_run : box36647_0_gram326_left.bind (run row36647Orientation.signs 13 0x6194916461545462645261526542425142a621a621a5a2656152) = box36647_0_gram327_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6194916461545462645261526542425142a621a621a5a2656152 box36647_0_gram327_run0_eq (box36647_0_gram327_run8_eq)

def box36647_0_gram327 : Tree 11 := .close 13 0x6194916461545462645261526542425142a621a621a5a2656152
private theorem box36647_0_gram327_checked : box36647_0_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram326_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram327_run (by decide +kernel)

private def box36647_0_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram326_right.bind (run row36647Orientation.signs 8 0x726464727462429792767694746242514296927621a5a2657652))).map Grid.toRows)
private def box36647_0_gram328_run0 : Option (Grid 11) := box36647_0_gram328_run0Rows.map Grid.ofRows
private theorem box36647_0_gram328_run0_eq : (box36647_0_gram326_right.bind (run row36647Orientation.signs 8 0x726464727462429792767694746242514296927621a5a2657652)) = box36647_0_gram328_run0 := by decide +kernel

private def box36647_0_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram328_run0.bind (run row36647Orientation.signs 5 0x72646472746242979276))).map Grid.toRows)
private def box36647_0_gram328_run8 : Option (Grid 11) := box36647_0_gram328_run8Rows.map Grid.ofRows
private theorem box36647_0_gram328_run8_eq : (box36647_0_gram328_run0.bind (run row36647Orientation.signs 5 0x72646472746242979276)) = box36647_0_gram328_run8 := by decide +kernel

private theorem box36647_0_gram328_run : box36647_0_gram326_right.bind (run row36647Orientation.signs 13 0x726464727462429792767694746242514296927621a5a2657652) = box36647_0_gram328_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x726464727462429792767694746242514296927621a5a2657652 box36647_0_gram328_run0_eq (box36647_0_gram328_run8_eq)

def box36647_0_gram328 : Tree 11 := .close 13 0x726464727462429792767694746242514296927621a5a2657652
private theorem box36647_0_gram328_checked : box36647_0_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram326_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram328_run (by decide +kernel)

def box36647_0_gram326 : Tree 11 := .split 3 0x619491549564 5 6 (142622073275567) box36647_0_gram327 box36647_0_gram328
private theorem box36647_0_gram326_checked : box36647_0_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram325_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram326_run box36647_0_gram326_left_eq box36647_0_gram326_right_eq box36647_0_gram327_checked box36647_0_gram328_checked

private def box36647_0_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram325_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_0_gram329_run0 : Option (Grid 11) := box36647_0_gram329_run0Rows.map Grid.ofRows
private theorem box36647_0_gram329_run0_eq : (box36647_0_gram325_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_0_gram329_run0 := by decide +kernel

private theorem box36647_0_gram329_run : box36647_0_gram325_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_0_gram329_run0 :=
  box36647_0_gram329_run0_eq

private def box36647_0_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram329_run0 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram329_left : Option (Grid 11) := box36647_0_gram329_leftRows.map Grid.ofRows
private theorem box36647_0_gram329_left_eq : splitChild? row36647Orientation.signs box36647_0_gram329_run0 0 0 5 6 (142622073275567) false = box36647_0_gram329_left := by decide +kernel

private def box36647_0_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram329_run0 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram329_right : Option (Grid 11) := box36647_0_gram329_rightRows.map Grid.ofRows
private theorem box36647_0_gram329_right_eq : splitChild? row36647Orientation.signs box36647_0_gram329_run0 0 0 5 6 (142622073275567) true = box36647_0_gram329_right := by decide +kernel

private def box36647_0_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram329_left.bind (run row36647Orientation.signs 2 0x64516152))).map Grid.toRows)
private def box36647_0_gram330_run0 : Option (Grid 11) := box36647_0_gram330_run0Rows.map Grid.ofRows
private theorem box36647_0_gram330_run0_eq : (box36647_0_gram329_left.bind (run row36647Orientation.signs 2 0x64516152)) = box36647_0_gram330_run0 := by decide +kernel

private theorem box36647_0_gram330_run : box36647_0_gram329_left.bind (run row36647Orientation.signs 2 0x64516152) = box36647_0_gram330_run0 :=
  box36647_0_gram330_run0_eq

def box36647_0_gram330 : Tree 11 := .close 2 0x64516152
private theorem box36647_0_gram330_checked : box36647_0_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram329_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram330_run (by decide +kernel)

private def box36647_0_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram329_right.bind (run row36647Orientation.signs 8 0x71647154615471a265726472a76274625462765261527642425142a621a5a265))).map Grid.toRows)
private def box36647_0_gram331_run0 : Option (Grid 11) := box36647_0_gram331_run0Rows.map Grid.ofRows
private theorem box36647_0_gram331_run0_eq : (box36647_0_gram329_right.bind (run row36647Orientation.signs 8 0x71647154615471a265726472a76274625462765261527642425142a621a5a265)) = box36647_0_gram331_run0 := by decide +kernel

private def box36647_0_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram331_run0.bind (run row36647Orientation.signs 8 0x71647154615471a265726472a7627462))).map Grid.toRows)
private def box36647_0_gram331_run8 : Option (Grid 11) := box36647_0_gram331_run8Rows.map Grid.ofRows
private theorem box36647_0_gram331_run8_eq : (box36647_0_gram331_run0.bind (run row36647Orientation.signs 8 0x71647154615471a265726472a7627462)) = box36647_0_gram331_run8 := by decide +kernel

private theorem box36647_0_gram331_run : box36647_0_gram329_right.bind (run row36647Orientation.signs 16 0x71647154615471a265726472a76274625462765261527642425142a621a5a265) = box36647_0_gram331_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x71647154615471a265726472a76274625462765261527642425142a621a5a265 box36647_0_gram331_run0_eq (box36647_0_gram331_run8_eq)

def box36647_0_gram331 : Tree 11 := .close 16 0x71647154615471a265726472a76274625462765261527642425142a621a5a265
private theorem box36647_0_gram331_checked : box36647_0_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram329_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram331_run (by decide +kernel)

def box36647_0_gram329 : Tree 11 := .split 3 0x619491549564 5 6 (142622073275567) box36647_0_gram330 box36647_0_gram331
private theorem box36647_0_gram329_checked : box36647_0_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram325_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram329_run box36647_0_gram329_left_eq box36647_0_gram329_right_eq box36647_0_gram330_checked box36647_0_gram331_checked

def box36647_0_gram325 : Tree 11 := .split 0 0x0 4 6 (-38571021834008) box36647_0_gram326 box36647_0_gram329
private theorem box36647_0_gram325_checked : box36647_0_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram324_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram325_run box36647_0_gram325_left_eq box36647_0_gram325_right_eq box36647_0_gram326_checked box36647_0_gram329_checked

private def box36647_0_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram324_right.bind (run row36647Orientation.signs 8 0x91546152425121509541504140515041a4514051))).map Grid.toRows)
private def box36647_0_gram332_run0 : Option (Grid 11) := box36647_0_gram332_run0Rows.map Grid.ofRows
private theorem box36647_0_gram332_run0_eq : (box36647_0_gram324_right.bind (run row36647Orientation.signs 8 0x91546152425121509541504140515041a4514051)) = box36647_0_gram332_run0 := by decide +kernel

private def box36647_0_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram332_run0.bind (run row36647Orientation.signs 2 0x91546152))).map Grid.toRows)
private def box36647_0_gram332_run8 : Option (Grid 11) := box36647_0_gram332_run8Rows.map Grid.ofRows
private theorem box36647_0_gram332_run8_eq : (box36647_0_gram332_run0.bind (run row36647Orientation.signs 2 0x91546152)) = box36647_0_gram332_run8 := by decide +kernel

private theorem box36647_0_gram332_run : box36647_0_gram324_right.bind (run row36647Orientation.signs 10 0x91546152425121509541504140515041a4514051) = box36647_0_gram332_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x91546152425121509541504140515041a4514051 box36647_0_gram332_run0_eq (box36647_0_gram332_run8_eq)

private def box36647_0_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram332_run8 0 0 4 6 (-38571021834008) false).map Grid.toRows)
private def box36647_0_gram332_left : Option (Grid 11) := box36647_0_gram332_leftRows.map Grid.ofRows
private theorem box36647_0_gram332_left_eq : splitChild? row36647Orientation.signs box36647_0_gram332_run8 0 0 4 6 (-38571021834008) false = box36647_0_gram332_left := by decide +kernel

private def box36647_0_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram332_run8 0 0 4 6 (-38571021834008) true).map Grid.toRows)
private def box36647_0_gram332_right : Option (Grid 11) := box36647_0_gram332_rightRows.map Grid.ofRows
private theorem box36647_0_gram332_right_eq : splitChild? row36647Orientation.signs box36647_0_gram332_run8 0 0 4 6 (-38571021834008) true = box36647_0_gram332_right := by decide +kernel

private def box36647_0_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram332_left.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_0_gram333_run0 : Option (Grid 11) := box36647_0_gram333_run0Rows.map Grid.ofRows
private theorem box36647_0_gram333_run0_eq : (box36647_0_gram332_left.bind (run row36647Orientation.signs 1 0x6194)) = box36647_0_gram333_run0 := by decide +kernel

private theorem box36647_0_gram333_run : box36647_0_gram332_left.bind (run row36647Orientation.signs 1 0x6194) = box36647_0_gram333_run0 :=
  box36647_0_gram333_run0_eq

private def box36647_0_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram333_run0 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram333_left : Option (Grid 11) := box36647_0_gram333_leftRows.map Grid.ofRows
private theorem box36647_0_gram333_left_eq : splitChild? row36647Orientation.signs box36647_0_gram333_run0 0 0 5 6 (142622073275567) false = box36647_0_gram333_left := by decide +kernel

private def box36647_0_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram333_run0 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram333_right : Option (Grid 11) := box36647_0_gram333_rightRows.map Grid.ofRows
private theorem box36647_0_gram333_right_eq : splitChild? row36647Orientation.signs box36647_0_gram333_run0 0 0 5 6 (142622073275567) true = box36647_0_gram333_right := by decide +kernel

private def box36647_0_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram333_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_0_gram334_run0 : Option (Grid 11) := box36647_0_gram334_run0Rows.map Grid.ofRows
private theorem box36647_0_gram334_run0_eq : (box36647_0_gram333_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_0_gram334_run0 := by decide +kernel

private theorem box36647_0_gram334_run : box36647_0_gram333_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_0_gram334_run0 :=
  box36647_0_gram334_run0_eq

private def box36647_0_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram334_run0 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram334_left : Option (Grid 11) := box36647_0_gram334_leftRows.map Grid.ofRows
private theorem box36647_0_gram334_left_eq : splitChild? row36647Orientation.signs box36647_0_gram334_run0 0 0 4 5 (168634836135957) false = box36647_0_gram334_left := by decide +kernel

private def box36647_0_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram334_run0 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram334_right : Option (Grid 11) := box36647_0_gram334_rightRows.map Grid.ofRows
private theorem box36647_0_gram334_right_eq : splitChild? row36647Orientation.signs box36647_0_gram334_run0 0 0 4 5 (168634836135957) true = box36647_0_gram334_right := by decide +kernel

private def box36647_0_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram334_left.bind (run row36647Orientation.signs 4 0xa164a46264524251))).map Grid.toRows)
private def box36647_0_gram335_run0 : Option (Grid 11) := box36647_0_gram335_run0Rows.map Grid.ofRows
private theorem box36647_0_gram335_run0_eq : (box36647_0_gram334_left.bind (run row36647Orientation.signs 4 0xa164a46264524251)) = box36647_0_gram335_run0 := by decide +kernel

private theorem box36647_0_gram335_run : box36647_0_gram334_left.bind (run row36647Orientation.signs 4 0xa164a46264524251) = box36647_0_gram335_run0 :=
  box36647_0_gram335_run0_eq

def box36647_0_gram335 : Tree 11 := .close 4 0xa164a46264524251
private theorem box36647_0_gram335_checked : box36647_0_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram334_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram335_run (by decide +kernel)

private def box36647_0_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram334_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_0_gram336_run0 : Option (Grid 11) := box36647_0_gram336_run0Rows.map Grid.ofRows
private theorem box36647_0_gram336_run0_eq : (box36647_0_gram334_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_0_gram336_run0 := by decide +kernel

private theorem box36647_0_gram336_run : box36647_0_gram334_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_0_gram336_run0 :=
  box36647_0_gram336_run0_eq

def box36647_0_gram336 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_0_gram336_checked : box36647_0_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram334_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram336_run (by decide +kernel)

def box36647_0_gram334 : Tree 11 := .split 3 0x42a6a2656152 4 5 (168634836135957) box36647_0_gram335 box36647_0_gram336
private theorem box36647_0_gram334_checked : box36647_0_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram333_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram334_run box36647_0_gram334_left_eq box36647_0_gram334_right_eq box36647_0_gram335_checked box36647_0_gram336_checked

private def box36647_0_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram333_right.bind (run row36647Orientation.signs 4 0x71a242a5a2657652))).map Grid.toRows)
private def box36647_0_gram337_run0 : Option (Grid 11) := box36647_0_gram337_run0Rows.map Grid.ofRows
private theorem box36647_0_gram337_run0_eq : (box36647_0_gram333_right.bind (run row36647Orientation.signs 4 0x71a242a5a2657652)) = box36647_0_gram337_run0 := by decide +kernel

private theorem box36647_0_gram337_run : box36647_0_gram333_right.bind (run row36647Orientation.signs 4 0x71a242a5a2657652) = box36647_0_gram337_run0 :=
  box36647_0_gram337_run0_eq

private def box36647_0_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram337_run0 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram337_left : Option (Grid 11) := box36647_0_gram337_leftRows.map Grid.ofRows
private theorem box36647_0_gram337_left_eq : splitChild? row36647Orientation.signs box36647_0_gram337_run0 0 0 4 5 (168634836135957) false = box36647_0_gram337_left := by decide +kernel

private def box36647_0_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram337_run0 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram337_right : Option (Grid 11) := box36647_0_gram337_rightRows.map Grid.ofRows
private theorem box36647_0_gram337_right_eq : splitChild? row36647Orientation.signs box36647_0_gram337_run0 0 0 4 5 (168634836135957) true = box36647_0_gram337_right := by decide +kernel

private def box36647_0_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram337_left.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a264746274514251))).map Grid.toRows)
private def box36647_0_gram338_run0 : Option (Grid 11) := box36647_0_gram338_run0Rows.map Grid.ofRows
private theorem box36647_0_gram338_run0_eq : (box36647_0_gram337_left.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a264746274514251)) = box36647_0_gram338_run0 := by decide +kernel

private def box36647_0_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram338_run0.bind (run row36647Orientation.signs 2 0x76424251))).map Grid.toRows)
private def box36647_0_gram338_run8 : Option (Grid 11) := box36647_0_gram338_run8Rows.map Grid.ofRows
private theorem box36647_0_gram338_run8_eq : (box36647_0_gram338_run0.bind (run row36647Orientation.signs 2 0x76424251)) = box36647_0_gram338_run8 := by decide +kernel

private theorem box36647_0_gram338_run : box36647_0_gram337_left.bind (run row36647Orientation.signs 10 0x76424251427642a521a47694a264746274514251) = box36647_0_gram338_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x76424251427642a521a47694a264746274514251 box36647_0_gram338_run0_eq (box36647_0_gram338_run8_eq)

def box36647_0_gram338 : Tree 11 := .close 10 0x76424251427642a521a47694a264746274514251
private theorem box36647_0_gram338_checked : box36647_0_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram337_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram338_run (by decide +kernel)

private def box36647_0_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram337_right.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a271217642a591a461a421a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_0_gram339_run0 : Option (Grid 11) := box36647_0_gram339_run0Rows.map Grid.ofRows
private theorem box36647_0_gram339_run0_eq : (box36647_0_gram337_right.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a271217642a591a461a421a46194a96491547154a45174519541)) = box36647_0_gram339_run0 := by decide +kernel

private def box36647_0_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram339_run0.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a271217642a591a461a4))).map Grid.toRows)
private def box36647_0_gram339_run8 : Option (Grid 11) := box36647_0_gram339_run8Rows.map Grid.ofRows
private theorem box36647_0_gram339_run8_eq : (box36647_0_gram339_run0.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a271217642a591a461a4)) = box36647_0_gram339_run8 := by decide +kernel

private def box36647_0_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram339_run8.bind (run row36647Orientation.signs 3 0x715474627162))).map Grid.toRows)
private def box36647_0_gram339_run16 : Option (Grid 11) := box36647_0_gram339_run16Rows.map Grid.ofRows
private theorem box36647_0_gram339_run16_eq : (box36647_0_gram339_run8.bind (run row36647Orientation.signs 3 0x715474627162)) = box36647_0_gram339_run16 := by decide +kernel

private theorem box36647_0_gram339_run : box36647_0_gram337_right.bind (run row36647Orientation.signs 19 0x715474627162764242a17691a271217642a591a461a421a46194a96491547154a45174519541) = box36647_0_gram339_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x715474627162764242a17691a271217642a591a461a421a46194a96491547154a45174519541 box36647_0_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x715474627162764242a17691a271217642a591a461a4 box36647_0_gram339_run8_eq (box36647_0_gram339_run16_eq))

def box36647_0_gram339 : Tree 11 := .close 19 0x715474627162764242a17691a271217642a591a461a421a46194a96491547154a45174519541
private theorem box36647_0_gram339_checked : box36647_0_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram337_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram339_run (by decide +kernel)

def box36647_0_gram337 : Tree 11 := .split 4 0x71a242a5a2657652 4 5 (168634836135957) box36647_0_gram338 box36647_0_gram339
private theorem box36647_0_gram337_checked : box36647_0_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram333_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram337_run box36647_0_gram337_left_eq box36647_0_gram337_right_eq box36647_0_gram338_checked box36647_0_gram339_checked

def box36647_0_gram333 : Tree 11 := .split 1 0x6194 5 6 (142622073275567) box36647_0_gram334 box36647_0_gram337
private theorem box36647_0_gram333_checked : box36647_0_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram332_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram333_run box36647_0_gram333_left_eq box36647_0_gram333_right_eq box36647_0_gram334_checked box36647_0_gram337_checked

private def box36647_0_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram332_right.bind (run row36647Orientation.signs 5 0x619491549541a9649564))).map Grid.toRows)
private def box36647_0_gram340_run0 : Option (Grid 11) := box36647_0_gram340_run0Rows.map Grid.ofRows
private theorem box36647_0_gram340_run0_eq : (box36647_0_gram332_right.bind (run row36647Orientation.signs 5 0x619491549541a9649564)) = box36647_0_gram340_run0 := by decide +kernel

private theorem box36647_0_gram340_run : box36647_0_gram332_right.bind (run row36647Orientation.signs 5 0x619491549541a9649564) = box36647_0_gram340_run0 :=
  box36647_0_gram340_run0_eq

private def box36647_0_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram340_run0 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram340_left : Option (Grid 11) := box36647_0_gram340_leftRows.map Grid.ofRows
private theorem box36647_0_gram340_left_eq : splitChild? row36647Orientation.signs box36647_0_gram340_run0 0 0 5 6 (142622073275567) false = box36647_0_gram340_left := by decide +kernel

private def box36647_0_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram340_run0 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram340_right : Option (Grid 11) := box36647_0_gram340_rightRows.map Grid.ofRows
private theorem box36647_0_gram340_right_eq : splitChild? row36647Orientation.signs box36647_0_gram340_run0 0 0 5 6 (142622073275567) true = box36647_0_gram340_right := by decide +kernel

private def box36647_0_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram340_left.bind (run row36647Orientation.signs 7 0x9651954191a661a4916461546152))).map Grid.toRows)
private def box36647_0_gram341_run0 : Option (Grid 11) := box36647_0_gram341_run0Rows.map Grid.ofRows
private theorem box36647_0_gram341_run0_eq : (box36647_0_gram340_left.bind (run row36647Orientation.signs 7 0x9651954191a661a4916461546152)) = box36647_0_gram341_run0 := by decide +kernel

private theorem box36647_0_gram341_run : box36647_0_gram340_left.bind (run row36647Orientation.signs 7 0x9651954191a661a4916461546152) = box36647_0_gram341_run0 :=
  box36647_0_gram341_run0_eq

def box36647_0_gram341 : Tree 11 := .close 7 0x9651954191a661a4916461546152
private theorem box36647_0_gram341_checked : box36647_0_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram340_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram341_run (by decide +kernel)

private def box36647_0_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram340_right.bind (run row36647Orientation.signs 8 0xa172a762764242a142a521a4a2647154746242a6a2657652))).map Grid.toRows)
private def box36647_0_gram342_run0 : Option (Grid 11) := box36647_0_gram342_run0Rows.map Grid.ofRows
private theorem box36647_0_gram342_run0_eq : (box36647_0_gram340_right.bind (run row36647Orientation.signs 8 0xa172a762764242a142a521a4a2647154746242a6a2657652)) = box36647_0_gram342_run0 := by decide +kernel

private def box36647_0_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram342_run0.bind (run row36647Orientation.signs 4 0xa172a762764242a1))).map Grid.toRows)
private def box36647_0_gram342_run8 : Option (Grid 11) := box36647_0_gram342_run8Rows.map Grid.ofRows
private theorem box36647_0_gram342_run8_eq : (box36647_0_gram342_run0.bind (run row36647Orientation.signs 4 0xa172a762764242a1)) = box36647_0_gram342_run8 := by decide +kernel

private theorem box36647_0_gram342_run : box36647_0_gram340_right.bind (run row36647Orientation.signs 12 0xa172a762764242a142a521a4a2647154746242a6a2657652) = box36647_0_gram342_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa172a762764242a142a521a4a2647154746242a6a2657652 box36647_0_gram342_run0_eq (box36647_0_gram342_run8_eq)

def box36647_0_gram342 : Tree 11 := .close 12 0xa172a762764242a142a521a4a2647154746242a6a2657652
private theorem box36647_0_gram342_checked : box36647_0_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram340_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram342_run (by decide +kernel)

def box36647_0_gram340 : Tree 11 := .split 5 0x619491549541a9649564 5 6 (142622073275567) box36647_0_gram341 box36647_0_gram342
private theorem box36647_0_gram340_checked : box36647_0_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram332_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram340_run box36647_0_gram340_left_eq box36647_0_gram340_right_eq box36647_0_gram341_checked box36647_0_gram342_checked

def box36647_0_gram332 : Tree 11 := .split 10 0x91546152425121509541504140515041a4514051 4 6 (-38571021834008) box36647_0_gram333 box36647_0_gram340
private theorem box36647_0_gram332_checked : box36647_0_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram324_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram332_run box36647_0_gram332_left_eq box36647_0_gram332_right_eq box36647_0_gram333_checked box36647_0_gram340_checked

def box36647_0_gram324 : Tree 11 := .split 0 0x0 4 5 (142622073275567) box36647_0_gram325 box36647_0_gram332
private theorem box36647_0_gram324_checked : box36647_0_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram318_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram324_run box36647_0_gram324_left_eq box36647_0_gram324_right_eq box36647_0_gram325_checked box36647_0_gram332_checked

def box36647_0_gram318 : Tree 11 := .split 0 0x0 5 6 (90596547554787) box36647_0_gram319 box36647_0_gram324
theorem box36647_0_gram318_checked : box36647_0_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram208_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram318_run box36647_0_gram318_left_eq box36647_0_gram318_right_eq box36647_0_gram319_checked box36647_0_gram324_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
