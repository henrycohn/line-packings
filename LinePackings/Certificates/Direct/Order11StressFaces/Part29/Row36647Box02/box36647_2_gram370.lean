module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_2_gram370_run : box36647_2_gram254_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram254_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram254_right

private def box36647_2_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram254_right 0 0 5 6 (92215466141150) false).map Grid.toRows)
private def box36647_2_gram370_left : Option (Grid 11) := box36647_2_gram370_leftRows.map Grid.ofRows
private theorem box36647_2_gram370_left_eq : splitChild? row36647Orientation.signs box36647_2_gram254_right 0 0 5 6 (92215466141150) false = box36647_2_gram370_left := by decide +kernel

private def box36647_2_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram254_right 0 0 5 6 (92215466141150) true).map Grid.toRows)
private def box36647_2_gram370_right : Option (Grid 11) := box36647_2_gram370_rightRows.map Grid.ofRows
private theorem box36647_2_gram370_right_eq : splitChild? row36647Orientation.signs box36647_2_gram254_right 0 0 5 6 (92215466141150) true = box36647_2_gram370_right := by decide +kernel

private def box36647_2_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram370_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_2_gram371_run0 : Option (Grid 11) := box36647_2_gram371_run0Rows.map Grid.ofRows
private theorem box36647_2_gram371_run0_eq : (box36647_2_gram370_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_2_gram371_run0 := by decide +kernel

private theorem box36647_2_gram371_run : box36647_2_gram370_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_2_gram371_run0 :=
  box36647_2_gram371_run0_eq

private def box36647_2_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram371_run0 0 0 4 5 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram371_left : Option (Grid 11) := box36647_2_gram371_leftRows.map Grid.ofRows
private theorem box36647_2_gram371_left_eq : splitChild? row36647Orientation.signs box36647_2_gram371_run0 0 0 4 5 (143861397634743) false = box36647_2_gram371_left := by decide +kernel

private def box36647_2_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram371_run0 0 0 4 5 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram371_right : Option (Grid 11) := box36647_2_gram371_rightRows.map Grid.ofRows
private theorem box36647_2_gram371_right_eq : splitChild? row36647Orientation.signs box36647_2_gram371_run0 0 0 4 5 (143861397634743) true = box36647_2_gram371_right := by decide +kernel

private def box36647_2_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram371_left.bind (run row36647Orientation.signs 8 0x654254616451654142a6a4656154425165416152654121a661949154))).map Grid.toRows)
private def box36647_2_gram372_run0 : Option (Grid 11) := box36647_2_gram372_run0Rows.map Grid.ofRows
private theorem box36647_2_gram372_run0_eq : (box36647_2_gram371_left.bind (run row36647Orientation.signs 8 0x654254616451654142a6a4656154425165416152654121a661949154)) = box36647_2_gram372_run0 := by decide +kernel

private def box36647_2_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram372_run0.bind (run row36647Orientation.signs 6 0x654254616451654142a6a465))).map Grid.toRows)
private def box36647_2_gram372_run8 : Option (Grid 11) := box36647_2_gram372_run8Rows.map Grid.ofRows
private theorem box36647_2_gram372_run8_eq : (box36647_2_gram372_run0.bind (run row36647Orientation.signs 6 0x654254616451654142a6a465)) = box36647_2_gram372_run8 := by decide +kernel

private theorem box36647_2_gram372_run : box36647_2_gram371_left.bind (run row36647Orientation.signs 14 0x654254616451654142a6a4656154425165416152654121a661949154) = box36647_2_gram372_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x654254616451654142a6a4656154425165416152654121a661949154 box36647_2_gram372_run0_eq (box36647_2_gram372_run8_eq)

def box36647_2_gram372 : Tree 11 := .close 14 0x654254616451654142a6a4656154425165416152654121a661949154
private theorem box36647_2_gram372_checked : box36647_2_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram371_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram372_run (by decide +kernel)

private def box36647_2_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram371_right.bind (run row36647Orientation.signs 8 0x915442514051954121509154954150414051504142a6a45140515041))).map Grid.toRows)
private def box36647_2_gram373_run0 : Option (Grid 11) := box36647_2_gram373_run0Rows.map Grid.ofRows
private theorem box36647_2_gram373_run0_eq : (box36647_2_gram371_right.bind (run row36647Orientation.signs 8 0x915442514051954121509154954150414051504142a6a45140515041)) = box36647_2_gram373_run0 := by decide +kernel

private def box36647_2_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram373_run0.bind (run row36647Orientation.signs 6 0x915442514051954121509154))).map Grid.toRows)
private def box36647_2_gram373_run8 : Option (Grid 11) := box36647_2_gram373_run8Rows.map Grid.ofRows
private theorem box36647_2_gram373_run8_eq : (box36647_2_gram373_run0.bind (run row36647Orientation.signs 6 0x915442514051954121509154)) = box36647_2_gram373_run8 := by decide +kernel

private theorem box36647_2_gram373_run : box36647_2_gram371_right.bind (run row36647Orientation.signs 14 0x915442514051954121509154954150414051504142a6a45140515041) = box36647_2_gram373_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x915442514051954121509154954150414051504142a6a45140515041 box36647_2_gram373_run0_eq (box36647_2_gram373_run8_eq)

private def box36647_2_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram373_run8 0 0 4 6 (-40569534647558) false).map Grid.toRows)
private def box36647_2_gram373_left : Option (Grid 11) := box36647_2_gram373_leftRows.map Grid.ofRows
private theorem box36647_2_gram373_left_eq : splitChild? row36647Orientation.signs box36647_2_gram373_run8 0 0 4 6 (-40569534647558) false = box36647_2_gram373_left := by decide +kernel

private def box36647_2_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram373_run8 0 0 4 6 (-40569534647558) true).map Grid.toRows)
private def box36647_2_gram373_right : Option (Grid 11) := box36647_2_gram373_rightRows.map Grid.ofRows
private theorem box36647_2_gram373_right_eq : splitChild? row36647Orientation.signs box36647_2_gram373_run8 0 0 4 6 (-40569534647558) true = box36647_2_gram373_right := by decide +kernel

private def box36647_2_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram373_left.bind (run row36647Orientation.signs 8 0x546264526542546142516541215061a565425042425121505042425142a621a66194))).map Grid.toRows)
private def box36647_2_gram374_run0 : Option (Grid 11) := box36647_2_gram374_run0Rows.map Grid.ofRows
private theorem box36647_2_gram374_run0_eq : (box36647_2_gram373_left.bind (run row36647Orientation.signs 8 0x546264526542546142516541215061a565425042425121505042425142a621a66194)) = box36647_2_gram374_run0 := by decide +kernel

private def box36647_2_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram374_run0.bind (run row36647Orientation.signs 8 0x546264526542546142516541215061a56542))).map Grid.toRows)
private def box36647_2_gram374_run8 : Option (Grid 11) := box36647_2_gram374_run8Rows.map Grid.ofRows
private theorem box36647_2_gram374_run8_eq : (box36647_2_gram374_run0.bind (run row36647Orientation.signs 8 0x546264526542546142516541215061a56542)) = box36647_2_gram374_run8 := by decide +kernel

private def box36647_2_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram374_run8.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_2_gram374_run16 : Option (Grid 11) := box36647_2_gram374_run16Rows.map Grid.ofRows
private theorem box36647_2_gram374_run16_eq : (box36647_2_gram374_run8.bind (run row36647Orientation.signs 1 0x5462)) = box36647_2_gram374_run16 := by decide +kernel

private theorem box36647_2_gram374_run : box36647_2_gram373_left.bind (run row36647Orientation.signs 17 0x546264526542546142516541215061a565425042425121505042425142a621a66194) = box36647_2_gram374_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x546264526542546142516541215061a565425042425121505042425142a621a66194 box36647_2_gram374_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x546264526542546142516541215061a56542 box36647_2_gram374_run8_eq (box36647_2_gram374_run16_eq))

def box36647_2_gram374 : Tree 11 := .close 17 0x546264526542546142516541215061a565425042425121505042425142a621a66194
private theorem box36647_2_gram374_checked : box36647_2_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram373_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram374_run (by decide +kernel)

private def box36647_2_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram373_right.bind (run row36647Orientation.signs 4 0xa26565a4a264a462))).map Grid.toRows)
private def box36647_2_gram375_run0 : Option (Grid 11) := box36647_2_gram375_run0Rows.map Grid.ofRows
private theorem box36647_2_gram375_run0_eq : (box36647_2_gram373_right.bind (run row36647Orientation.signs 4 0xa26565a4a264a462)) = box36647_2_gram375_run0 := by decide +kernel

private theorem box36647_2_gram375_run : box36647_2_gram373_right.bind (run row36647Orientation.signs 4 0xa26565a4a264a462) = box36647_2_gram375_run0 :=
  box36647_2_gram375_run0_eq

def box36647_2_gram375 : Tree 11 := .close 4 0xa26565a4a264a462
private theorem box36647_2_gram375_checked : box36647_2_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram373_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram375_run (by decide +kernel)

def box36647_2_gram373 : Tree 11 := .split 14 0x915442514051954121509154954150414051504142a6a45140515041 4 6 (-40569534647558) box36647_2_gram374 box36647_2_gram375
private theorem box36647_2_gram373_checked : box36647_2_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram371_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram373_run box36647_2_gram373_left_eq box36647_2_gram373_right_eq box36647_2_gram374_checked box36647_2_gram375_checked

def box36647_2_gram371 : Tree 11 := .split 2 0x61a5a265 4 5 (143861397634743) box36647_2_gram372 box36647_2_gram373
private theorem box36647_2_gram371_checked : box36647_2_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram370_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram371_run box36647_2_gram371_left_eq box36647_2_gram371_right_eq box36647_2_gram372_checked box36647_2_gram373_checked

private theorem box36647_2_gram376_run : box36647_2_gram370_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram370_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram370_right

private def box36647_2_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram370_right 0 0 4 5 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram376_left : Option (Grid 11) := box36647_2_gram376_leftRows.map Grid.ofRows
private theorem box36647_2_gram376_left_eq : splitChild? row36647Orientation.signs box36647_2_gram370_right 0 0 4 5 (143861397634743) false = box36647_2_gram376_left := by decide +kernel

private def box36647_2_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram370_right 0 0 4 5 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram376_right : Option (Grid 11) := box36647_2_gram376_rightRows.map Grid.ofRows
private theorem box36647_2_gram376_right_eq : splitChild? row36647Orientation.signs box36647_2_gram370_right 0 0 4 5 (143861397634743) true = box36647_2_gram376_right := by decide +kernel

private theorem box36647_2_gram377_run : box36647_2_gram376_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram376_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram376_left

private def box36647_2_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram376_left 0 0 4 6 (-40569534647558) false).map Grid.toRows)
private def box36647_2_gram377_left : Option (Grid 11) := box36647_2_gram377_leftRows.map Grid.ofRows
private theorem box36647_2_gram377_left_eq : splitChild? row36647Orientation.signs box36647_2_gram376_left 0 0 4 6 (-40569534647558) false = box36647_2_gram377_left := by decide +kernel

private def box36647_2_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram376_left 0 0 4 6 (-40569534647558) true).map Grid.toRows)
private def box36647_2_gram377_right : Option (Grid 11) := box36647_2_gram377_rightRows.map Grid.ofRows
private theorem box36647_2_gram377_right_eq : splitChild? row36647Orientation.signs box36647_2_gram376_left 0 0 4 6 (-40569534647558) true = box36647_2_gram377_right := by decide +kernel

private def box36647_2_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram377_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_2_gram378_run0 : Option (Grid 11) := box36647_2_gram378_run0Rows.map Grid.ofRows
private theorem box36647_2_gram378_run0_eq : (box36647_2_gram377_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_2_gram378_run0 := by decide +kernel

private theorem box36647_2_gram378_run : box36647_2_gram377_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_2_gram378_run0 :=
  box36647_2_gram378_run0_eq

private def box36647_2_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram378_run0 0 0 5 6 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram378_left : Option (Grid 11) := box36647_2_gram378_leftRows.map Grid.ofRows
private theorem box36647_2_gram378_left_eq : splitChild? row36647Orientation.signs box36647_2_gram378_run0 0 0 5 6 (143861397634743) false = box36647_2_gram378_left := by decide +kernel

private def box36647_2_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram378_run0 0 0 5 6 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram378_right : Option (Grid 11) := box36647_2_gram378_rightRows.map Grid.ofRows
private theorem box36647_2_gram378_right_eq : splitChild? row36647Orientation.signs box36647_2_gram378_run0 0 0 5 6 (143861397634743) true = box36647_2_gram378_right := by decide +kernel

private def box36647_2_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram378_left.bind (run row36647Orientation.signs 8 0x6542425142a621a66194915454626452425142a621a621a5a2656152))).map Grid.toRows)
private def box36647_2_gram379_run0 : Option (Grid 11) := box36647_2_gram379_run0Rows.map Grid.ofRows
private theorem box36647_2_gram379_run0_eq : (box36647_2_gram378_left.bind (run row36647Orientation.signs 8 0x6542425142a621a66194915454626452425142a621a621a5a2656152)) = box36647_2_gram379_run0 := by decide +kernel

private def box36647_2_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram379_run0.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154))).map Grid.toRows)
private def box36647_2_gram379_run8 : Option (Grid 11) := box36647_2_gram379_run8Rows.map Grid.ofRows
private theorem box36647_2_gram379_run8_eq : (box36647_2_gram379_run0.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154)) = box36647_2_gram379_run8 := by decide +kernel

private theorem box36647_2_gram379_run : box36647_2_gram378_left.bind (run row36647Orientation.signs 14 0x6542425142a621a66194915454626452425142a621a621a5a2656152) = box36647_2_gram379_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x6542425142a621a66194915454626452425142a621a621a5a2656152 box36647_2_gram379_run0_eq (box36647_2_gram379_run8_eq)

def box36647_2_gram379 : Tree 11 := .close 14 0x6542425142a621a66194915454626452425142a621a621a5a2656152
private theorem box36647_2_gram379_checked : box36647_2_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram378_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram379_run (by decide +kernel)

private def box36647_2_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram378_right.bind (run row36647Orientation.signs 8 0x4276769472646472425121504297769474625062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_2_gram380_run0 : Option (Grid 11) := box36647_2_gram380_run0Rows.map Grid.ofRows
private theorem box36647_2_gram380_run0_eq : (box36647_2_gram378_right.bind (run row36647Orientation.signs 8 0x4276769472646472425121504297769474625062605242514296927621a5a265506276526052)) = box36647_2_gram380_run0 := by decide +kernel

private def box36647_2_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram380_run0.bind (run row36647Orientation.signs 8 0x42767694726464724251215042977694746250626052))).map Grid.toRows)
private def box36647_2_gram380_run8 : Option (Grid 11) := box36647_2_gram380_run8Rows.map Grid.ofRows
private theorem box36647_2_gram380_run8_eq : (box36647_2_gram380_run0.bind (run row36647Orientation.signs 8 0x42767694726464724251215042977694746250626052)) = box36647_2_gram380_run8 := by decide +kernel

private def box36647_2_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram380_run8.bind (run row36647Orientation.signs 3 0x427676947264))).map Grid.toRows)
private def box36647_2_gram380_run16 : Option (Grid 11) := box36647_2_gram380_run16Rows.map Grid.ofRows
private theorem box36647_2_gram380_run16_eq : (box36647_2_gram380_run8.bind (run row36647Orientation.signs 3 0x427676947264)) = box36647_2_gram380_run16 := by decide +kernel

private theorem box36647_2_gram380_run : box36647_2_gram378_right.bind (run row36647Orientation.signs 19 0x4276769472646472425121504297769474625062605242514296927621a5a265506276526052) = box36647_2_gram380_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x4276769472646472425121504297769474625062605242514296927621a5a265506276526052 box36647_2_gram380_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x42767694726464724251215042977694746250626052 box36647_2_gram380_run8_eq (box36647_2_gram380_run16_eq))

def box36647_2_gram380 : Tree 11 := .close 19 0x4276769472646472425121504297769474625062605242514296927621a5a265506276526052
private theorem box36647_2_gram380_checked : box36647_2_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram380_run (by decide +kernel)

def box36647_2_gram378 : Tree 11 := .split 3 0x619491549564 5 6 (143861397634743) box36647_2_gram379 box36647_2_gram380
private theorem box36647_2_gram378_checked : box36647_2_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram377_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram378_run box36647_2_gram378_left_eq box36647_2_gram378_right_eq box36647_2_gram379_checked box36647_2_gram380_checked

private def box36647_2_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram377_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_2_gram381_run0 : Option (Grid 11) := box36647_2_gram381_run0Rows.map Grid.ofRows
private theorem box36647_2_gram381_run0_eq : (box36647_2_gram377_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_2_gram381_run0 := by decide +kernel

private theorem box36647_2_gram381_run : box36647_2_gram377_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_2_gram381_run0 :=
  box36647_2_gram381_run0_eq

private def box36647_2_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram381_run0 0 0 5 6 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram381_left : Option (Grid 11) := box36647_2_gram381_leftRows.map Grid.ofRows
private theorem box36647_2_gram381_left_eq : splitChild? row36647Orientation.signs box36647_2_gram381_run0 0 0 5 6 (143861397634743) false = box36647_2_gram381_left := by decide +kernel

private def box36647_2_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram381_run0 0 0 5 6 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram381_right : Option (Grid 11) := box36647_2_gram381_rightRows.map Grid.ofRows
private theorem box36647_2_gram381_right_eq : splitChild? row36647Orientation.signs box36647_2_gram381_run0 0 0 5 6 (143861397634743) true = box36647_2_gram381_right := by decide +kernel

private def box36647_2_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram381_left.bind (run row36647Orientation.signs 2 0x64516152))).map Grid.toRows)
private def box36647_2_gram382_run0 : Option (Grid 11) := box36647_2_gram382_run0Rows.map Grid.ofRows
private theorem box36647_2_gram382_run0_eq : (box36647_2_gram381_left.bind (run row36647Orientation.signs 2 0x64516152)) = box36647_2_gram382_run0 := by decide +kernel

private theorem box36647_2_gram382_run : box36647_2_gram381_left.bind (run row36647Orientation.signs 2 0x64516152) = box36647_2_gram382_run0 :=
  box36647_2_gram382_run0_eq

def box36647_2_gram382 : Tree 11 := .close 2 0x64516152
private theorem box36647_2_gram382_checked : box36647_2_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram381_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram382_run (by decide +kernel)

private def box36647_2_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram381_right.bind (run row36647Orientation.signs 8 0x7164615471a265726472a76274627652615276426542425142a621a5a265))).map Grid.toRows)
private def box36647_2_gram383_run0 : Option (Grid 11) := box36647_2_gram383_run0Rows.map Grid.ofRows
private theorem box36647_2_gram383_run0_eq : (box36647_2_gram381_right.bind (run row36647Orientation.signs 8 0x7164615471a265726472a76274627652615276426542425142a621a5a265)) = box36647_2_gram383_run0 := by decide +kernel

private def box36647_2_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram383_run0.bind (run row36647Orientation.signs 7 0x7164615471a265726472a7627462))).map Grid.toRows)
private def box36647_2_gram383_run8 : Option (Grid 11) := box36647_2_gram383_run8Rows.map Grid.ofRows
private theorem box36647_2_gram383_run8_eq : (box36647_2_gram383_run0.bind (run row36647Orientation.signs 7 0x7164615471a265726472a7627462)) = box36647_2_gram383_run8 := by decide +kernel

private theorem box36647_2_gram383_run : box36647_2_gram381_right.bind (run row36647Orientation.signs 15 0x7164615471a265726472a76274627652615276426542425142a621a5a265) = box36647_2_gram383_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x7164615471a265726472a76274627652615276426542425142a621a5a265 box36647_2_gram383_run0_eq (box36647_2_gram383_run8_eq)

def box36647_2_gram383 : Tree 11 := .close 15 0x7164615471a265726472a76274627652615276426542425142a621a5a265
private theorem box36647_2_gram383_checked : box36647_2_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram381_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram383_run (by decide +kernel)

def box36647_2_gram381 : Tree 11 := .split 3 0x619491549564 5 6 (143861397634743) box36647_2_gram382 box36647_2_gram383
private theorem box36647_2_gram381_checked : box36647_2_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram377_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram381_run box36647_2_gram381_left_eq box36647_2_gram381_right_eq box36647_2_gram382_checked box36647_2_gram383_checked

def box36647_2_gram377 : Tree 11 := .split 0 0x0 4 6 (-40569534647558) box36647_2_gram378 box36647_2_gram381
private theorem box36647_2_gram377_checked : box36647_2_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram376_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram377_run box36647_2_gram377_left_eq box36647_2_gram377_right_eq box36647_2_gram378_checked box36647_2_gram381_checked

private def box36647_2_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram376_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051))).map Grid.toRows)
private def box36647_2_gram384_run0 : Option (Grid 11) := box36647_2_gram384_run0Rows.map Grid.ofRows
private theorem box36647_2_gram384_run0_eq : (box36647_2_gram376_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051)) = box36647_2_gram384_run0 := by decide +kernel

private def box36647_2_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram384_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_2_gram384_run8 : Option (Grid 11) := box36647_2_gram384_run8Rows.map Grid.ofRows
private theorem box36647_2_gram384_run8_eq : (box36647_2_gram384_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram384_run8 := by decide +kernel

private theorem box36647_2_gram384_run : box36647_2_gram376_right.bind (run row36647Orientation.signs 9 0x4251215050414051504140515041a4514051) = box36647_2_gram384_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4251215050414051504140515041a4514051 box36647_2_gram384_run0_eq (box36647_2_gram384_run8_eq)

private def box36647_2_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram384_run8 0 0 4 6 (-40569534647558) false).map Grid.toRows)
private def box36647_2_gram384_left : Option (Grid 11) := box36647_2_gram384_leftRows.map Grid.ofRows
private theorem box36647_2_gram384_left_eq : splitChild? row36647Orientation.signs box36647_2_gram384_run8 0 0 4 6 (-40569534647558) false = box36647_2_gram384_left := by decide +kernel

private def box36647_2_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram384_run8 0 0 4 6 (-40569534647558) true).map Grid.toRows)
private def box36647_2_gram384_right : Option (Grid 11) := box36647_2_gram384_rightRows.map Grid.ofRows
private theorem box36647_2_gram384_right_eq : splitChild? row36647Orientation.signs box36647_2_gram384_run8 0 0 4 6 (-40569534647558) true = box36647_2_gram384_right := by decide +kernel

private theorem box36647_2_gram385_run : box36647_2_gram384_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram384_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram384_left

private def box36647_2_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram384_left 0 0 5 6 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram385_left : Option (Grid 11) := box36647_2_gram385_leftRows.map Grid.ofRows
private theorem box36647_2_gram385_left_eq : splitChild? row36647Orientation.signs box36647_2_gram384_left 0 0 5 6 (143861397634743) false = box36647_2_gram385_left := by decide +kernel

private def box36647_2_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram384_left 0 0 5 6 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram385_right : Option (Grid 11) := box36647_2_gram385_rightRows.map Grid.ofRows
private theorem box36647_2_gram385_right_eq : splitChild? row36647Orientation.signs box36647_2_gram384_left 0 0 5 6 (143861397634743) true = box36647_2_gram385_right := by decide +kernel

private def box36647_2_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram385_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_2_gram386_run0 : Option (Grid 11) := box36647_2_gram386_run0Rows.map Grid.ofRows
private theorem box36647_2_gram386_run0_eq : (box36647_2_gram385_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_2_gram386_run0 := by decide +kernel

private theorem box36647_2_gram386_run : box36647_2_gram385_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_2_gram386_run0 :=
  box36647_2_gram386_run0_eq

private def box36647_2_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram386_run0 0 0 4 5 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram386_left : Option (Grid 11) := box36647_2_gram386_leftRows.map Grid.ofRows
private theorem box36647_2_gram386_left_eq : splitChild? row36647Orientation.signs box36647_2_gram386_run0 0 0 4 5 (169684363381540) false = box36647_2_gram386_left := by decide +kernel

private def box36647_2_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram386_run0 0 0 4 5 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram386_right : Option (Grid 11) := box36647_2_gram386_rightRows.map Grid.ofRows
private theorem box36647_2_gram386_right_eq : splitChild? row36647Orientation.signs box36647_2_gram386_run0 0 0 4 5 (169684363381540) true = box36647_2_gram386_right := by decide +kernel

private def box36647_2_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram386_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a4626452615265424251))).map Grid.toRows)
private def box36647_2_gram387_run0 : Option (Grid 11) := box36647_2_gram387_run0Rows.map Grid.ofRows
private theorem box36647_2_gram387_run0_eq : (box36647_2_gram386_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a4626452615265424251)) = box36647_2_gram387_run0 := by decide +kernel

private def box36647_2_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram387_run0.bind (run row36647Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box36647_2_gram387_run8 : Option (Grid 11) := box36647_2_gram387_run8Rows.map Grid.ofRows
private theorem box36647_2_gram387_run8_eq : (box36647_2_gram387_run0.bind (run row36647Orientation.signs 1 0x61a4)) = box36647_2_gram387_run8 := by decide +kernel

private theorem box36647_2_gram387_run : box36647_2_gram386_left.bind (run row36647Orientation.signs 9 0x61a46194a1649154a4626452615265424251) = box36647_2_gram387_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x61a46194a1649154a4626452615265424251 box36647_2_gram387_run0_eq (box36647_2_gram387_run8_eq)

def box36647_2_gram387 : Tree 11 := .close 9 0x61a46194a1649154a4626452615265424251
private theorem box36647_2_gram387_checked : box36647_2_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram386_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram387_run (by decide +kernel)

private def box36647_2_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram386_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_2_gram388_run0 : Option (Grid 11) := box36647_2_gram388_run0Rows.map Grid.ofRows
private theorem box36647_2_gram388_run0_eq : (box36647_2_gram386_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_2_gram388_run0 := by decide +kernel

private theorem box36647_2_gram388_run : box36647_2_gram386_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_2_gram388_run0 :=
  box36647_2_gram388_run0_eq

def box36647_2_gram388 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_2_gram388_checked : box36647_2_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram386_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram388_run (by decide +kernel)

def box36647_2_gram386 : Tree 11 := .split 3 0x42a6a2656152 4 5 (169684363381540) box36647_2_gram387 box36647_2_gram388
private theorem box36647_2_gram386_checked : box36647_2_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram385_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram386_run box36647_2_gram386_left_eq box36647_2_gram386_right_eq box36647_2_gram387_checked box36647_2_gram388_checked

private def box36647_2_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram385_right.bind (run row36647Orientation.signs 3 0x42a5a2657652))).map Grid.toRows)
private def box36647_2_gram389_run0 : Option (Grid 11) := box36647_2_gram389_run0Rows.map Grid.ofRows
private theorem box36647_2_gram389_run0_eq : (box36647_2_gram385_right.bind (run row36647Orientation.signs 3 0x42a5a2657652)) = box36647_2_gram389_run0 := by decide +kernel

private theorem box36647_2_gram389_run : box36647_2_gram385_right.bind (run row36647Orientation.signs 3 0x42a5a2657652) = box36647_2_gram389_run0 :=
  box36647_2_gram389_run0_eq

private def box36647_2_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram389_run0 0 0 4 5 (169684363381540) false).map Grid.toRows)
private def box36647_2_gram389_left : Option (Grid 11) := box36647_2_gram389_leftRows.map Grid.ofRows
private theorem box36647_2_gram389_left_eq : splitChild? row36647Orientation.signs box36647_2_gram389_run0 0 0 4 5 (169684363381540) false = box36647_2_gram389_left := by decide +kernel

private def box36647_2_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram389_run0 0 0 4 5 (169684363381540) true).map Grid.toRows)
private def box36647_2_gram389_right : Option (Grid 11) := box36647_2_gram389_rightRows.map Grid.ofRows
private theorem box36647_2_gram389_right_eq : splitChild? row36647Orientation.signs box36647_2_gram389_run0 0 0 4 5 (169684363381540) true = box36647_2_gram389_right := by decide +kernel

private def box36647_2_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram389_left.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a264746274514251))).map Grid.toRows)
private def box36647_2_gram390_run0 : Option (Grid 11) := box36647_2_gram390_run0Rows.map Grid.ofRows
private theorem box36647_2_gram390_run0_eq : (box36647_2_gram389_left.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a264746274514251)) = box36647_2_gram390_run0 := by decide +kernel

private def box36647_2_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram390_run0.bind (run row36647Orientation.signs 2 0x76424251))).map Grid.toRows)
private def box36647_2_gram390_run8 : Option (Grid 11) := box36647_2_gram390_run8Rows.map Grid.ofRows
private theorem box36647_2_gram390_run8_eq : (box36647_2_gram390_run0.bind (run row36647Orientation.signs 2 0x76424251)) = box36647_2_gram390_run8 := by decide +kernel

private theorem box36647_2_gram390_run : box36647_2_gram389_left.bind (run row36647Orientation.signs 10 0x76424251427642a521a47694a264746274514251) = box36647_2_gram390_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x76424251427642a521a47694a264746274514251 box36647_2_gram390_run0_eq (box36647_2_gram390_run8_eq)

def box36647_2_gram390 : Tree 11 := .close 10 0x76424251427642a521a47694a264746274514251
private theorem box36647_2_gram390_checked : box36647_2_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram389_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram390_run (by decide +kernel)

private def box36647_2_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram389_right.bind (run row36647Orientation.signs 7 0x42a5a26442a1425142a521a4a451))).map Grid.toRows)
private def box36647_2_gram391_run0 : Option (Grid 11) := box36647_2_gram391_run0Rows.map Grid.ofRows
private theorem box36647_2_gram391_run0_eq : (box36647_2_gram389_right.bind (run row36647Orientation.signs 7 0x42a5a26442a1425142a521a4a451)) = box36647_2_gram391_run0 := by decide +kernel

private theorem box36647_2_gram391_run : box36647_2_gram389_right.bind (run row36647Orientation.signs 7 0x42a5a26442a1425142a521a4a451) = box36647_2_gram391_run0 :=
  box36647_2_gram391_run0_eq

def box36647_2_gram391 : Tree 11 := .close 7 0x42a5a26442a1425142a521a4a451
private theorem box36647_2_gram391_checked : box36647_2_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram389_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram391_run (by decide +kernel)

def box36647_2_gram389 : Tree 11 := .split 3 0x42a5a2657652 4 5 (169684363381540) box36647_2_gram390 box36647_2_gram391
private theorem box36647_2_gram389_checked : box36647_2_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram385_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram389_run box36647_2_gram389_left_eq box36647_2_gram389_right_eq box36647_2_gram390_checked box36647_2_gram391_checked

def box36647_2_gram385 : Tree 11 := .split 0 0x0 5 6 (143861397634743) box36647_2_gram386 box36647_2_gram389
private theorem box36647_2_gram385_checked : box36647_2_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram384_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram385_run box36647_2_gram385_left_eq box36647_2_gram385_right_eq box36647_2_gram386_checked box36647_2_gram389_checked

private def box36647_2_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram384_right.bind (run row36647Orientation.signs 4 0x6194915495419564))).map Grid.toRows)
private def box36647_2_gram392_run0 : Option (Grid 11) := box36647_2_gram392_run0Rows.map Grid.ofRows
private theorem box36647_2_gram392_run0_eq : (box36647_2_gram384_right.bind (run row36647Orientation.signs 4 0x6194915495419564)) = box36647_2_gram392_run0 := by decide +kernel

private theorem box36647_2_gram392_run : box36647_2_gram384_right.bind (run row36647Orientation.signs 4 0x6194915495419564) = box36647_2_gram392_run0 :=
  box36647_2_gram392_run0_eq

private def box36647_2_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram392_run0 0 0 5 6 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram392_left : Option (Grid 11) := box36647_2_gram392_leftRows.map Grid.ofRows
private theorem box36647_2_gram392_left_eq : splitChild? row36647Orientation.signs box36647_2_gram392_run0 0 0 5 6 (143861397634743) false = box36647_2_gram392_left := by decide +kernel

private def box36647_2_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram392_run0 0 0 5 6 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram392_right : Option (Grid 11) := box36647_2_gram392_rightRows.map Grid.ofRows
private theorem box36647_2_gram392_right_eq : splitChild? row36647Orientation.signs box36647_2_gram392_run0 0 0 5 6 (143861397634743) true = box36647_2_gram392_right := by decide +kernel

private def box36647_2_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram392_left.bind (run row36647Orientation.signs 6 0x654254a1a46142a6a2656152))).map Grid.toRows)
private def box36647_2_gram393_run0 : Option (Grid 11) := box36647_2_gram393_run0Rows.map Grid.ofRows
private theorem box36647_2_gram393_run0_eq : (box36647_2_gram392_left.bind (run row36647Orientation.signs 6 0x654254a1a46142a6a2656152)) = box36647_2_gram393_run0 := by decide +kernel

private theorem box36647_2_gram393_run : box36647_2_gram392_left.bind (run row36647Orientation.signs 6 0x654254a1a46142a6a2656152) = box36647_2_gram393_run0 :=
  box36647_2_gram393_run0_eq

def box36647_2_gram393 : Tree 11 := .close 6 0x654254a1a46142a6a2656152
private theorem box36647_2_gram393_checked : box36647_2_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram392_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram393_run (by decide +kernel)

private def box36647_2_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram392_right.bind (run row36647Orientation.signs 8 0xa172a762764242a142a521a4a2647154746242a6a2657652))).map Grid.toRows)
private def box36647_2_gram394_run0 : Option (Grid 11) := box36647_2_gram394_run0Rows.map Grid.ofRows
private theorem box36647_2_gram394_run0_eq : (box36647_2_gram392_right.bind (run row36647Orientation.signs 8 0xa172a762764242a142a521a4a2647154746242a6a2657652)) = box36647_2_gram394_run0 := by decide +kernel

private def box36647_2_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram394_run0.bind (run row36647Orientation.signs 4 0xa172a762764242a1))).map Grid.toRows)
private def box36647_2_gram394_run8 : Option (Grid 11) := box36647_2_gram394_run8Rows.map Grid.ofRows
private theorem box36647_2_gram394_run8_eq : (box36647_2_gram394_run0.bind (run row36647Orientation.signs 4 0xa172a762764242a1)) = box36647_2_gram394_run8 := by decide +kernel

private theorem box36647_2_gram394_run : box36647_2_gram392_right.bind (run row36647Orientation.signs 12 0xa172a762764242a142a521a4a2647154746242a6a2657652) = box36647_2_gram394_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa172a762764242a142a521a4a2647154746242a6a2657652 box36647_2_gram394_run0_eq (box36647_2_gram394_run8_eq)

def box36647_2_gram394 : Tree 11 := .close 12 0xa172a762764242a142a521a4a2647154746242a6a2657652
private theorem box36647_2_gram394_checked : box36647_2_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram392_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram394_run (by decide +kernel)

def box36647_2_gram392 : Tree 11 := .split 4 0x6194915495419564 5 6 (143861397634743) box36647_2_gram393 box36647_2_gram394
private theorem box36647_2_gram392_checked : box36647_2_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram384_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram392_run box36647_2_gram392_left_eq box36647_2_gram392_right_eq box36647_2_gram393_checked box36647_2_gram394_checked

def box36647_2_gram384 : Tree 11 := .split 9 0x4251215050414051504140515041a4514051 4 6 (-40569534647558) box36647_2_gram385 box36647_2_gram392
private theorem box36647_2_gram384_checked : box36647_2_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram376_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram384_run box36647_2_gram384_left_eq box36647_2_gram384_right_eq box36647_2_gram385_checked box36647_2_gram392_checked

def box36647_2_gram376 : Tree 11 := .split 0 0x0 4 5 (143861397634743) box36647_2_gram377 box36647_2_gram384
private theorem box36647_2_gram376_checked : box36647_2_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram370_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram376_run box36647_2_gram376_left_eq box36647_2_gram376_right_eq box36647_2_gram377_checked box36647_2_gram384_checked

def box36647_2_gram370 : Tree 11 := .split 0 0x0 5 6 (92215466141150) box36647_2_gram371 box36647_2_gram376
theorem box36647_2_gram370_checked : box36647_2_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram254_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram370_run box36647_2_gram370_left_eq box36647_2_gram370_right_eq box36647_2_gram371_checked box36647_2_gram376_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
