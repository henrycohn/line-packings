module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram71_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_6_gram115_run0 : Option (Grid 12) := box12133_6_gram115_run0Rows.map Grid.ofRows
private theorem box12133_6_gram115_run0_eq : (box12133_6_gram71_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_6_gram115_run0 := by decide +kernel

private theorem box12133_6_gram115_run : box12133_6_gram71_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_6_gram115_run0 :=
  box12133_6_gram115_run0_eq

private def box12133_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram115_run0 0 0 4 8 (62993160844604) false).map Grid.toRows)
private def box12133_6_gram115_left : Option (Grid 12) := box12133_6_gram115_leftRows.map Grid.ofRows
private theorem box12133_6_gram115_left_eq : splitChild? row12133Orientation.signs box12133_6_gram115_run0 0 0 4 8 (62993160844604) false = box12133_6_gram115_left := by decide +kernel

private def box12133_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram115_run0 0 0 4 8 (62993160844604) true).map Grid.toRows)
private def box12133_6_gram115_right : Option (Grid 12) := box12133_6_gram115_rightRows.map Grid.ofRows
private theorem box12133_6_gram115_right_eq : splitChild? row12133Orientation.signs box12133_6_gram115_run0 0 0 4 8 (62993160844604) true = box12133_6_gram115_right := by decide +kernel

private def box12133_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram115_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381))).map Grid.toRows)
private def box12133_6_gram116_run0 : Option (Grid 12) := box12133_6_gram116_run0Rows.map Grid.ofRows
private theorem box12133_6_gram116_run0_eq : (box12133_6_gram115_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381)) = box12133_6_gram116_run0 := by decide +kernel

private theorem box12133_6_gram116_run : box12133_6_gram115_left.bind (run row12133Orientation.signs 9 0xb580b0318031b19881434381918481434381) = box12133_6_gram116_run0 :=
  box12133_6_gram116_run0_eq

private def box12133_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram116_run0 0 0 1 10 (43352836386111) false).map Grid.toRows)
private def box12133_6_gram116_left : Option (Grid 12) := box12133_6_gram116_leftRows.map Grid.ofRows
private theorem box12133_6_gram116_left_eq : splitChild? row12133Orientation.signs box12133_6_gram116_run0 0 0 1 10 (43352836386111) false = box12133_6_gram116_left := by decide +kernel

private def box12133_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram116_run0 0 0 1 10 (43352836386111) true).map Grid.toRows)
private def box12133_6_gram116_right : Option (Grid 12) := box12133_6_gram116_rightRows.map Grid.ofRows
private theorem box12133_6_gram116_right_eq : splitChild? row12133Orientation.signs box12133_6_gram116_run0 0 0 1 10 (43352836386111) true = box12133_6_gram116_right := by decide +kernel

private def box12133_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram116_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_6_gram117_run0 : Option (Grid 12) := box12133_6_gram117_run0Rows.map Grid.ofRows
private theorem box12133_6_gram117_run0_eq : (box12133_6_gram116_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_6_gram117_run0 := by decide +kernel

private theorem box12133_6_gram117_run : box12133_6_gram116_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_6_gram117_run0 :=
  box12133_6_gram117_run0_eq

private def box12133_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram117_run0 0 0 4 8 (45707654670002) false).map Grid.toRows)
private def box12133_6_gram117_left : Option (Grid 12) := box12133_6_gram117_leftRows.map Grid.ofRows
private theorem box12133_6_gram117_left_eq : splitChild? row12133Orientation.signs box12133_6_gram117_run0 0 0 4 8 (45707654670002) false = box12133_6_gram117_left := by decide +kernel

private def box12133_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram117_run0 0 0 4 8 (45707654670002) true).map Grid.toRows)
private def box12133_6_gram117_right : Option (Grid 12) := box12133_6_gram117_rightRows.map Grid.ofRows
private theorem box12133_6_gram117_right_eq : splitChild? row12133Orientation.signs box12133_6_gram117_run0 0 0 4 8 (45707654670002) true = box12133_6_gram117_right := by decide +kernel

private def box12133_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram117_left.bind (run row12133Orientation.signs 29 0xb32121303210b19821b3814343b132402130b198b38442b3b493814343b132404210b198b384938440818031403193814381b498918481434381))).map Grid.toRows)
private def box12133_6_gram118_run0 : Option (Grid 12) := box12133_6_gram118_run0Rows.map Grid.ofRows
private theorem box12133_6_gram118_run0_eq : (box12133_6_gram117_left.bind (run row12133Orientation.signs 29 0xb32121303210b19821b3814343b132402130b198b38442b3b493814343b132404210b198b384938440818031403193814381b498918481434381)) = box12133_6_gram118_run0 := by decide +kernel

private theorem box12133_6_gram118_run : box12133_6_gram117_left.bind (run row12133Orientation.signs 29 0xb32121303210b19821b3814343b132402130b198b38442b3b493814343b132404210b198b384938440818031403193814381b498918481434381) = box12133_6_gram118_run0 :=
  box12133_6_gram118_run0_eq

def box12133_6_gram118 : Tree 12 := .close 29 0xb32121303210b19821b3814343b132402130b198b38442b3b493814343b132404210b198b384938440818031403193814381b498918481434381
private theorem box12133_6_gram118_checked : box12133_6_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram117_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram118_run (by decide +kernel)

private def box12133_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram117_right.bind (run row12133Orientation.signs 11 0x814343b14031b384b18443b1b498b198918481434381))).map Grid.toRows)
private def box12133_6_gram119_run0 : Option (Grid 12) := box12133_6_gram119_run0Rows.map Grid.ofRows
private theorem box12133_6_gram119_run0_eq : (box12133_6_gram117_right.bind (run row12133Orientation.signs 11 0x814343b14031b384b18443b1b498b198918481434381)) = box12133_6_gram119_run0 := by decide +kernel

private theorem box12133_6_gram119_run : box12133_6_gram117_right.bind (run row12133Orientation.signs 11 0x814343b14031b384b18443b1b498b198918481434381) = box12133_6_gram119_run0 :=
  box12133_6_gram119_run0_eq

private def box12133_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram119_run0 0 0 1 8 (173027989136573) false).map Grid.toRows)
private def box12133_6_gram119_left : Option (Grid 12) := box12133_6_gram119_leftRows.map Grid.ofRows
private theorem box12133_6_gram119_left_eq : splitChild? row12133Orientation.signs box12133_6_gram119_run0 0 0 1 8 (173027989136573) false = box12133_6_gram119_left := by decide +kernel

private def box12133_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram119_run0 0 0 1 8 (173027989136573) true).map Grid.toRows)
private def box12133_6_gram119_right : Option (Grid 12) := box12133_6_gram119_rightRows.map Grid.ofRows
private theorem box12133_6_gram119_right_eq : splitChild? row12133Orientation.signs box12133_6_gram119_run0 0 0 1 8 (173027989136573) true = box12133_6_gram119_right := by decide +kernel

private def box12133_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram119_left.bind (run row12133Orientation.signs 24 0xb062b032603232b1b2312130321021b33240421042b332402130421040313240421043b14031b198b384438140818031))).map Grid.toRows)
private def box12133_6_gram120_run0 : Option (Grid 12) := box12133_6_gram120_run0Rows.map Grid.ofRows
private theorem box12133_6_gram120_run0_eq : (box12133_6_gram119_left.bind (run row12133Orientation.signs 24 0xb062b032603232b1b2312130321021b33240421042b332402130421040313240421043b14031b198b384438140818031)) = box12133_6_gram120_run0 := by decide +kernel

private theorem box12133_6_gram120_run : box12133_6_gram119_left.bind (run row12133Orientation.signs 24 0xb062b032603232b1b2312130321021b33240421042b332402130421040313240421043b14031b198b384438140818031) = box12133_6_gram120_run0 :=
  box12133_6_gram120_run0_eq

def box12133_6_gram120 : Tree 12 := .close 24 0xb062b032603232b1b2312130321021b33240421042b332402130421040313240421043b14031b198b384438140818031
private theorem box12133_6_gram120_checked : box12133_6_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram120_run (by decide +kernel)

private def box12133_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram119_right.bind (run row12133Orientation.signs 17 0xb0626032b2312130321021b3b043324042b343b1b2313240b198b384918440838031))).map Grid.toRows)
private def box12133_6_gram121_run0 : Option (Grid 12) := box12133_6_gram121_run0Rows.map Grid.ofRows
private theorem box12133_6_gram121_run0_eq : (box12133_6_gram119_right.bind (run row12133Orientation.signs 17 0xb0626032b2312130321021b3b043324042b343b1b2313240b198b384918440838031)) = box12133_6_gram121_run0 := by decide +kernel

private theorem box12133_6_gram121_run : box12133_6_gram119_right.bind (run row12133Orientation.signs 17 0xb0626032b2312130321021b3b043324042b343b1b2313240b198b384918440838031) = box12133_6_gram121_run0 :=
  box12133_6_gram121_run0_eq

def box12133_6_gram121 : Tree 12 := .close 17 0xb0626032b2312130321021b3b043324042b343b1b2313240b198b384918440838031
private theorem box12133_6_gram121_checked : box12133_6_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram121_run (by decide +kernel)

def box12133_6_gram119 : Tree 12 := .split 11 0x814343b14031b384b18443b1b498b198918481434381 1 8 (173027989136573) box12133_6_gram120 box12133_6_gram121
private theorem box12133_6_gram119_checked : box12133_6_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram119_run box12133_6_gram119_left_eq box12133_6_gram119_right_eq box12133_6_gram120_checked box12133_6_gram121_checked

def box12133_6_gram117 : Tree 12 := .split 1 0x42a1 4 8 (45707654670002) box12133_6_gram118 box12133_6_gram119
private theorem box12133_6_gram117_checked : box12133_6_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram116_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram117_run box12133_6_gram117_left_eq box12133_6_gram117_right_eq box12133_6_gram118_checked box12133_6_gram119_checked

private theorem box12133_6_gram122_run : box12133_6_gram116_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram116_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram116_right

private def box12133_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram116_right 0 0 4 8 (45707654670002) false).map Grid.toRows)
private def box12133_6_gram122_left : Option (Grid 12) := box12133_6_gram122_leftRows.map Grid.ofRows
private theorem box12133_6_gram122_left_eq : splitChild? row12133Orientation.signs box12133_6_gram116_right 0 0 4 8 (45707654670002) false = box12133_6_gram122_left := by decide +kernel

private def box12133_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram116_right 0 0 4 8 (45707654670002) true).map Grid.toRows)
private def box12133_6_gram122_right : Option (Grid 12) := box12133_6_gram122_rightRows.map Grid.ofRows
private theorem box12133_6_gram122_right_eq : splitChild? row12133Orientation.signs box12133_6_gram116_right 0 0 4 8 (45707654670002) true = box12133_6_gram122_right := by decide +kernel

private def box12133_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram122_left.bind (run row12133Orientation.signs 24 0xb052b2a150a1b581ba51a251a051ba41a04151a9b198b098509851a490814081a9419031803154b851b8b49891848143))).map Grid.toRows)
private def box12133_6_gram123_run0 : Option (Grid 12) := box12133_6_gram123_run0Rows.map Grid.ofRows
private theorem box12133_6_gram123_run0_eq : (box12133_6_gram122_left.bind (run row12133Orientation.signs 24 0xb052b2a150a1b581ba51a251a051ba41a04151a9b198b098509851a490814081a9419031803154b851b8b49891848143)) = box12133_6_gram123_run0 := by decide +kernel

private theorem box12133_6_gram123_run : box12133_6_gram122_left.bind (run row12133Orientation.signs 24 0xb052b2a150a1b581ba51a251a051ba41a04151a9b198b098509851a490814081a9419031803154b851b8b49891848143) = box12133_6_gram123_run0 :=
  box12133_6_gram123_run0_eq

def box12133_6_gram123 : Tree 12 := .close 24 0xb052b2a150a1b581ba51a251a051ba41a04151a9b198b098509851a490814081a9419031803154b851b8b49891848143
private theorem box12133_6_gram123_checked : box12133_6_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram123_run (by decide +kernel)

private def box12133_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram122_right.bind (run row12133Orientation.signs 20 0x108551a454b8b5a1ba41ba8551a4ba94b1845183a94154b8b4985398b1989384918481434381a841))).map Grid.toRows)
private def box12133_6_gram124_run0 : Option (Grid 12) := box12133_6_gram124_run0Rows.map Grid.ofRows
private theorem box12133_6_gram124_run0_eq : (box12133_6_gram122_right.bind (run row12133Orientation.signs 20 0x108551a454b8b5a1ba41ba8551a4ba94b1845183a94154b8b4985398b1989384918481434381a841)) = box12133_6_gram124_run0 := by decide +kernel

private theorem box12133_6_gram124_run : box12133_6_gram122_right.bind (run row12133Orientation.signs 20 0x108551a454b8b5a1ba41ba8551a4ba94b1845183a94154b8b4985398b1989384918481434381a841) = box12133_6_gram124_run0 :=
  box12133_6_gram124_run0_eq

def box12133_6_gram124 : Tree 12 := .close 20 0x108551a454b8b5a1ba41ba8551a4ba94b1845183a94154b8b4985398b1989384918481434381a841
private theorem box12133_6_gram124_checked : box12133_6_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram124_run (by decide +kernel)

def box12133_6_gram122 : Tree 12 := .split 0 0x0 4 8 (45707654670002) box12133_6_gram123 box12133_6_gram124
private theorem box12133_6_gram122_checked : box12133_6_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram116_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram122_run box12133_6_gram122_left_eq box12133_6_gram122_right_eq box12133_6_gram123_checked box12133_6_gram124_checked

def box12133_6_gram116 : Tree 12 := .split 9 0xb580b0318031b19881434381918481434381 1 10 (43352836386111) box12133_6_gram117 box12133_6_gram122
private theorem box12133_6_gram116_checked : box12133_6_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram115_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram116_run box12133_6_gram116_left_eq box12133_6_gram116_right_eq box12133_6_gram117_checked box12133_6_gram122_checked

private def box12133_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram115_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_6_gram125_run0 : Option (Grid 12) := box12133_6_gram125_run0Rows.map Grid.ofRows
private theorem box12133_6_gram125_run0_eq : (box12133_6_gram115_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_6_gram125_run0 := by decide +kernel

private theorem box12133_6_gram125_run : box12133_6_gram115_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_6_gram125_run0 :=
  box12133_6_gram125_run0_eq

private def box12133_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram125_run0 0 0 1 10 (43352836386111) false).map Grid.toRows)
private def box12133_6_gram125_left : Option (Grid 12) := box12133_6_gram125_leftRows.map Grid.ofRows
private theorem box12133_6_gram125_left_eq : splitChild? row12133Orientation.signs box12133_6_gram125_run0 0 0 1 10 (43352836386111) false = box12133_6_gram125_left := by decide +kernel

private def box12133_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram125_run0 0 0 1 10 (43352836386111) true).map Grid.toRows)
private def box12133_6_gram125_right : Option (Grid 12) := box12133_6_gram125_rightRows.map Grid.ofRows
private theorem box12133_6_gram125_right_eq : splitChild? row12133Orientation.signs box12133_6_gram125_run0 0 0 1 10 (43352836386111) true = box12133_6_gram125_right := by decide +kernel

private def box12133_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram125_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_6_gram126_run0 : Option (Grid 12) := box12133_6_gram126_run0Rows.map Grid.ofRows
private theorem box12133_6_gram126_run0_eq : (box12133_6_gram125_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_6_gram126_run0 := by decide +kernel

private theorem box12133_6_gram126_run : box12133_6_gram125_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_6_gram126_run0 :=
  box12133_6_gram126_run0_eq

private def box12133_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram126_run0 0 0 1 8 (183642296086521) false).map Grid.toRows)
private def box12133_6_gram126_left : Option (Grid 12) := box12133_6_gram126_leftRows.map Grid.ofRows
private theorem box12133_6_gram126_left_eq : splitChild? row12133Orientation.signs box12133_6_gram126_run0 0 0 1 8 (183642296086521) false = box12133_6_gram126_left := by decide +kernel

private def box12133_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram126_run0 0 0 1 8 (183642296086521) true).map Grid.toRows)
private def box12133_6_gram126_right : Option (Grid 12) := box12133_6_gram126_rightRows.map Grid.ofRows
private theorem box12133_6_gram126_right_eq : splitChild? row12133Orientation.signs box12133_6_gram126_run0 0 0 1 8 (183642296086521) true = box12133_6_gram126_right := by decide +kernel

private def box12133_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram126_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_6_gram127_run0 : Option (Grid 12) := box12133_6_gram127_run0Rows.map Grid.ofRows
private theorem box12133_6_gram127_run0_eq : (box12133_6_gram126_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_6_gram127_run0 := by decide +kernel

private theorem box12133_6_gram127_run : box12133_6_gram126_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_6_gram127_run0 :=
  box12133_6_gram127_run0_eq

private def box12133_6_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram127_run0 0 0 4 8 (80278667019206) false).map Grid.toRows)
private def box12133_6_gram127_left : Option (Grid 12) := box12133_6_gram127_leftRows.map Grid.ofRows
private theorem box12133_6_gram127_left_eq : splitChild? row12133Orientation.signs box12133_6_gram127_run0 0 0 4 8 (80278667019206) false = box12133_6_gram127_left := by decide +kernel

private def box12133_6_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram127_run0 0 0 4 8 (80278667019206) true).map Grid.toRows)
private def box12133_6_gram127_right : Option (Grid 12) := box12133_6_gram127_rightRows.map Grid.ofRows
private theorem box12133_6_gram127_right_eq : splitChild? row12133Orientation.signs box12133_6_gram127_run0 0 0 4 8 (80278667019206) true = box12133_6_gram127_right := by decide +kernel

private def box12133_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram127_left.bind (run row12133Orientation.signs 22 0x5183b243421054b85398b38493844031b580b04343b1b7314031ba84b384b18443b1b498b198b38491844381))).map Grid.toRows)
private def box12133_6_gram128_run0 : Option (Grid 12) := box12133_6_gram128_run0Rows.map Grid.ofRows
private theorem box12133_6_gram128_run0_eq : (box12133_6_gram127_left.bind (run row12133Orientation.signs 22 0x5183b243421054b85398b38493844031b580b04343b1b7314031ba84b384b18443b1b498b198b38491844381)) = box12133_6_gram128_run0 := by decide +kernel

private theorem box12133_6_gram128_run : box12133_6_gram127_left.bind (run row12133Orientation.signs 22 0x5183b243421054b85398b38493844031b580b04343b1b7314031ba84b384b18443b1b498b198b38491844381) = box12133_6_gram128_run0 :=
  box12133_6_gram128_run0_eq

private def box12133_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram128_run0 0 0 1 10 (31708472236044) false).map Grid.toRows)
private def box12133_6_gram128_left : Option (Grid 12) := box12133_6_gram128_leftRows.map Grid.ofRows
private theorem box12133_6_gram128_left_eq : splitChild? row12133Orientation.signs box12133_6_gram128_run0 0 0 1 10 (31708472236044) false = box12133_6_gram128_left := by decide +kernel

private def box12133_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram128_run0 0 0 1 10 (31708472236044) true).map Grid.toRows)
private def box12133_6_gram128_right : Option (Grid 12) := box12133_6_gram128_rightRows.map Grid.ofRows
private theorem box12133_6_gram128_right_eq : splitChild? row12133Orientation.signs box12133_6_gram128_run0 0 0 1 10 (31708472236044) true = box12133_6_gram128_right := by decide +kernel

private def box12133_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram128_left.bind (run row12133Orientation.signs 26 0xb08440b3b062b27172b66072b7a170a1b27172b6ba85a073a871b27172b6a3b487b370b3a3b1b7a1b5a1ba71ba51ba41a841a041))).map Grid.toRows)
private def box12133_6_gram129_run0 : Option (Grid 12) := box12133_6_gram129_run0Rows.map Grid.ofRows
private theorem box12133_6_gram129_run0_eq : (box12133_6_gram128_left.bind (run row12133Orientation.signs 26 0xb08440b3b062b27172b66072b7a170a1b27172b6ba85a073a871b27172b6a3b487b370b3a3b1b7a1b5a1ba71ba51ba41a841a041)) = box12133_6_gram129_run0 := by decide +kernel

private theorem box12133_6_gram129_run : box12133_6_gram128_left.bind (run row12133Orientation.signs 26 0xb08440b3b062b27172b66072b7a170a1b27172b6ba85a073a871b27172b6a3b487b370b3a3b1b7a1b5a1ba71ba51ba41a841a041) = box12133_6_gram129_run0 :=
  box12133_6_gram129_run0_eq

def box12133_6_gram129 : Tree 12 := .close 26 0xb08440b3b062b27172b66072b7a170a1b27172b6ba85a073a871b27172b6a3b487b370b3a3b1b7a1b5a1ba71ba51ba41a841a041
private theorem box12133_6_gram129_checked : box12133_6_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram128_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram129_run (by decide +kernel)

private def box12133_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram128_right.bind (run row12133Orientation.signs 19 0x31202175517275a172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a1ba51ba8551a4ba84a841))).map Grid.toRows)
private def box12133_6_gram130_run0 : Option (Grid 12) := box12133_6_gram130_run0Rows.map Grid.ofRows
private theorem box12133_6_gram130_run0_eq : (box12133_6_gram128_right.bind (run row12133Orientation.signs 19 0x31202175517275a172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a1ba51ba8551a4ba84a841)) = box12133_6_gram130_run0 := by decide +kernel

private theorem box12133_6_gram130_run : box12133_6_gram128_right.bind (run row12133Orientation.signs 19 0x31202175517275a172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a1ba51ba8551a4ba84a841) = box12133_6_gram130_run0 :=
  box12133_6_gram130_run0_eq

def box12133_6_gram130 : Tree 12 := .close 19 0x31202175517275a172b651a4b7a1b27154b872b6ba85a8b4b7a1b5a1ba51ba8551a4ba84a841
private theorem box12133_6_gram130_checked : box12133_6_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram128_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram130_run (by decide +kernel)

def box12133_6_gram128 : Tree 12 := .split 22 0x5183b243421054b85398b38493844031b580b04343b1b7314031ba84b384b18443b1b498b198b38491844381 1 10 (31708472236044) box12133_6_gram129 box12133_6_gram130
private theorem box12133_6_gram128_checked : box12133_6_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram127_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram128_run box12133_6_gram128_left_eq box12133_6_gram128_right_eq box12133_6_gram129_checked box12133_6_gram130_checked

private def box12133_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram127_right.bind (run row12133Orientation.signs 32 0x32b12130321021b7b7a6b7a1ba71ba51b2312130321021b7518772b6b7a687b4b38474b1b7a175a1b2a1ba71ba51a6b7b7a65183ba71ba41b731b580b4985398b198ba8493849184b08443814081))).map Grid.toRows)
private def box12133_6_gram131_run0 : Option (Grid 12) := box12133_6_gram131_run0Rows.map Grid.ofRows
private theorem box12133_6_gram131_run0_eq : (box12133_6_gram127_right.bind (run row12133Orientation.signs 32 0x32b12130321021b7b7a6b7a1ba71ba51b2312130321021b7518772b6b7a687b4b38474b1b7a175a1b2a1ba71ba51a6b7b7a65183ba71ba41b731b580b4985398b198ba8493849184b08443814081)) = box12133_6_gram131_run0 := by decide +kernel

private def box12133_6_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram131_run0.bind (run row12133Orientation.signs 7 0x32b12130321021b7b7a6b7a1ba71))).map Grid.toRows)
private def box12133_6_gram131_run32 : Option (Grid 12) := box12133_6_gram131_run32Rows.map Grid.ofRows
private theorem box12133_6_gram131_run32_eq : (box12133_6_gram131_run0.bind (run row12133Orientation.signs 7 0x32b12130321021b7b7a6b7a1ba71)) = box12133_6_gram131_run32 := by decide +kernel

private theorem box12133_6_gram131_run : box12133_6_gram127_right.bind (run row12133Orientation.signs 39 0x32b12130321021b7b7a6b7a1ba71ba51b2312130321021b7518772b6b7a687b4b38474b1b7a175a1b2a1ba71ba51a6b7b7a65183ba71ba41b731b580b4985398b198ba8493849184b08443814081) = box12133_6_gram131_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0x32b12130321021b7b7a6b7a1ba71ba51b2312130321021b7518772b6b7a687b4b38474b1b7a175a1b2a1ba71ba51a6b7b7a65183ba71ba41b731b580b4985398b198ba8493849184b08443814081 box12133_6_gram131_run0_eq (box12133_6_gram131_run32_eq)

def box12133_6_gram131 : Tree 12 := .close 39 0x32b12130321021b7b7a6b7a1ba71ba51b2312130321021b7518772b6b7a687b4b38474b1b7a175a1b2a1ba71ba51a6b7b7a65183ba71ba41b731b580b4985398b198ba8493849184b08443814081
private theorem box12133_6_gram131_checked : box12133_6_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram127_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram131_run (by decide +kernel)

def box12133_6_gram127 : Tree 12 := .split 1 0x8031 4 8 (80278667019206) box12133_6_gram128 box12133_6_gram131
private theorem box12133_6_gram127_checked : box12133_6_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram126_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram127_run box12133_6_gram127_left_eq box12133_6_gram127_right_eq box12133_6_gram128_checked box12133_6_gram131_checked

private def box12133_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram126_right.bind (run row12133Orientation.signs 3 0x408343818031))).map Grid.toRows)
private def box12133_6_gram132_run0 : Option (Grid 12) := box12133_6_gram132_run0Rows.map Grid.ofRows
private theorem box12133_6_gram132_run0_eq : (box12133_6_gram126_right.bind (run row12133Orientation.signs 3 0x408343818031)) = box12133_6_gram132_run0 := by decide +kernel

private theorem box12133_6_gram132_run : box12133_6_gram126_right.bind (run row12133Orientation.signs 3 0x408343818031) = box12133_6_gram132_run0 :=
  box12133_6_gram132_run0_eq

private def box12133_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram132_run0 0 0 4 8 (80278667019206) false).map Grid.toRows)
private def box12133_6_gram132_left : Option (Grid 12) := box12133_6_gram132_leftRows.map Grid.ofRows
private theorem box12133_6_gram132_left_eq : splitChild? row12133Orientation.signs box12133_6_gram132_run0 0 0 4 8 (80278667019206) false = box12133_6_gram132_left := by decide +kernel

private def box12133_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram132_run0 0 0 4 8 (80278667019206) true).map Grid.toRows)
private def box12133_6_gram132_right : Option (Grid 12) := box12133_6_gram132_rightRows.map Grid.ofRows
private theorem box12133_6_gram132_right_eq : splitChild? row12133Orientation.signs box12133_6_gram132_run0 0 0 4 8 (80278667019206) true = box12133_6_gram132_right := by decide +kernel

private def box12133_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram132_left.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b3b0433240b38442b3324042104031408343b18031b498b198b38491848143))).map Grid.toRows)
private def box12133_6_gram133_run0 : Option (Grid 12) := box12133_6_gram133_run0Rows.map Grid.ofRows
private theorem box12133_6_gram133_run0_eq : (box12133_6_gram132_left.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b3b0433240b38442b3324042104031408343b18031b498b198b38491848143)) = box12133_6_gram133_run0 := by decide +kernel

private theorem box12133_6_gram133_run : box12133_6_gram132_left.bind (run row12133Orientation.signs 21 0xb0626032b2312130321021b3b0433240b38442b3324042104031408343b18031b498b198b38491848143) = box12133_6_gram133_run0 :=
  box12133_6_gram133_run0_eq

def box12133_6_gram133 : Tree 12 := .close 21 0xb0626032b2312130321021b3b0433240b38442b3324042104031408343b18031b498b198b38491848143
private theorem box12133_6_gram133_checked : box12133_6_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram132_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram133_run (by decide +kernel)

private def box12133_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram132_right.bind (run row12133Orientation.signs 29 0xb243213054b8329551834031b58095809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184))).map Grid.toRows)
private def box12133_6_gram134_run0 : Option (Grid 12) := box12133_6_gram134_run0Rows.map Grid.ofRows
private theorem box12133_6_gram134_run0_eq : (box12133_6_gram132_right.bind (run row12133Orientation.signs 29 0xb243213054b8329551834031b58095809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184)) = box12133_6_gram134_run0 := by decide +kernel

private theorem box12133_6_gram134_run : box12133_6_gram132_right.bind (run row12133Orientation.signs 29 0xb243213054b8329551834031b58095809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184) = box12133_6_gram134_run0 :=
  box12133_6_gram134_run0_eq

private def box12133_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram134_run0 0 0 1 10 (31708472236044) false).map Grid.toRows)
private def box12133_6_gram134_left : Option (Grid 12) := box12133_6_gram134_leftRows.map Grid.ofRows
private theorem box12133_6_gram134_left_eq : splitChild? row12133Orientation.signs box12133_6_gram134_run0 0 0 1 10 (31708472236044) false = box12133_6_gram134_left := by decide +kernel

private def box12133_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram134_run0 0 0 1 10 (31708472236044) true).map Grid.toRows)
private def box12133_6_gram134_right : Option (Grid 12) := box12133_6_gram134_rightRows.map Grid.ofRows
private theorem box12133_6_gram134_right_eq : splitChild? row12133Orientation.signs box12133_6_gram134_run0 0 0 1 10 (31708472236044) true = box12133_6_gram134_right := by decide +kernel

private def box12133_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram134_left.bind (run row12133Orientation.signs 21 0x607363b464a787b47430b78470a1a07370a1a3b470b3a073b7a1ba51ba8574a142a1ba41a841a341a041))).map Grid.toRows)
private def box12133_6_gram135_run0 : Option (Grid 12) := box12133_6_gram135_run0Rows.map Grid.ofRows
private theorem box12133_6_gram135_run0_eq : (box12133_6_gram134_left.bind (run row12133Orientation.signs 21 0x607363b464a787b47430b78470a1a07370a1a3b470b3a073b7a1ba51ba8574a142a1ba41a841a341a041)) = box12133_6_gram135_run0 := by decide +kernel

private theorem box12133_6_gram135_run : box12133_6_gram134_left.bind (run row12133Orientation.signs 21 0x607363b464a787b47430b78470a1a07370a1a3b470b3a073b7a1ba51ba8574a142a1ba41a841a341a041) = box12133_6_gram135_run0 :=
  box12133_6_gram135_run0_eq

private def box12133_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram135_run0 0 0 1 8 (195008115286782) false).map Grid.toRows)
private def box12133_6_gram135_left : Option (Grid 12) := box12133_6_gram135_leftRows.map Grid.ofRows
private theorem box12133_6_gram135_left_eq : splitChild? row12133Orientation.signs box12133_6_gram135_run0 0 0 1 8 (195008115286782) false = box12133_6_gram135_left := by decide +kernel

private def box12133_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram135_run0 0 0 1 8 (195008115286782) true).map Grid.toRows)
private def box12133_6_gram135_right : Option (Grid 12) := box12133_6_gram135_rightRows.map Grid.ofRows
private theorem box12133_6_gram135_right_eq : splitChild? row12133Orientation.signs box12133_6_gram135_run0 0 0 1 8 (195008115286782) true = box12133_6_gram135_right := by decide +kernel

private def box12133_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram135_left.bind (run row12133Orientation.signs 32 0xb07660b470b340b3b0436072b062b7a170a1b271ba51a041403164a7518772b6b7a687b4b38474b143b1b7a175a1b2a1ba71ba51b731a250b19851985098a6b7ba84918490845183a8718031))).map Grid.toRows)
private def box12133_6_gram136_run0 : Option (Grid 12) := box12133_6_gram136_run0Rows.map Grid.ofRows
private theorem box12133_6_gram136_run0_eq : (box12133_6_gram135_left.bind (run row12133Orientation.signs 32 0xb07660b470b340b3b0436072b062b7a170a1b271ba51a041403164a7518772b6b7a687b4b38474b143b1b7a175a1b2a1ba71ba51b731a250b19851985098a6b7ba84918490845183a8718031)) = box12133_6_gram136_run0 := by decide +kernel

private def box12133_6_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram136_run0.bind (run row12133Orientation.signs 6 0xb07660b470b340b3b0436072))).map Grid.toRows)
private def box12133_6_gram136_run32 : Option (Grid 12) := box12133_6_gram136_run32Rows.map Grid.ofRows
private theorem box12133_6_gram136_run32_eq : (box12133_6_gram136_run0.bind (run row12133Orientation.signs 6 0xb07660b470b340b3b0436072)) = box12133_6_gram136_run32 := by decide +kernel

private theorem box12133_6_gram136_run : box12133_6_gram135_left.bind (run row12133Orientation.signs 38 0xb07660b470b340b3b0436072b062b7a170a1b271ba51a041403164a7518772b6b7a687b4b38474b143b1b7a175a1b2a1ba71ba51b731a250b19851985098a6b7ba84918490845183a8718031) = box12133_6_gram136_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb07660b470b340b3b0436072b062b7a170a1b271ba51a041403164a7518772b6b7a687b4b38474b143b1b7a175a1b2a1ba71ba51b731a250b19851985098a6b7ba84918490845183a8718031 box12133_6_gram136_run0_eq (box12133_6_gram136_run32_eq)

def box12133_6_gram136 : Tree 12 := .close 38 0xb07660b470b340b3b0436072b062b7a170a1b271ba51a041403164a7518772b6b7a687b4b38474b143b1b7a175a1b2a1ba71ba51b731a250b19851985098a6b7ba84918490845183a8718031
private theorem box12133_6_gram136_checked : box12133_6_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram135_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram136_run (by decide +kernel)

private def box12133_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram135_right.bind (run row12133Orientation.signs 25 0x9380934080b990b840b8908490b340b3b0439043b062b2314031324021402130b38442b343b132404210b198918440838031))).map Grid.toRows)
private def box12133_6_gram137_run0 : Option (Grid 12) := box12133_6_gram137_run0Rows.map Grid.ofRows
private theorem box12133_6_gram137_run0_eq : (box12133_6_gram135_right.bind (run row12133Orientation.signs 25 0x9380934080b990b840b8908490b340b3b0439043b062b2314031324021402130b38442b343b132404210b198918440838031)) = box12133_6_gram137_run0 := by decide +kernel

private theorem box12133_6_gram137_run : box12133_6_gram135_right.bind (run row12133Orientation.signs 25 0x9380934080b990b840b8908490b340b3b0439043b062b2314031324021402130b38442b343b132404210b198918440838031) = box12133_6_gram137_run0 :=
  box12133_6_gram137_run0_eq

def box12133_6_gram137 : Tree 12 := .close 25 0x9380934080b990b840b8908490b340b3b0439043b062b2314031324021402130b38442b343b132404210b198918440838031
private theorem box12133_6_gram137_checked : box12133_6_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram135_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram137_run (by decide +kernel)

def box12133_6_gram135 : Tree 12 := .split 21 0x607363b464a787b47430b78470a1a07370a1a3b470b3a073b7a1ba51ba8574a142a1ba41a841a341a041 1 8 (195008115286782) box12133_6_gram136 box12133_6_gram137
private theorem box12133_6_gram135_checked : box12133_6_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram134_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram135_run box12133_6_gram135_left_eq box12133_6_gram135_right_eq box12133_6_gram136_checked box12133_6_gram137_checked

private def box12133_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram134_right.bind (run row12133Orientation.signs 26 0xb3212130321021b772b6b7a6b1a4b38443b1b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1b5a1a6b7b7a6ba8551a4ba84a841))).map Grid.toRows)
private def box12133_6_gram138_run0 : Option (Grid 12) := box12133_6_gram138_run0Rows.map Grid.ofRows
private theorem box12133_6_gram138_run0_eq : (box12133_6_gram134_right.bind (run row12133Orientation.signs 26 0xb3212130321021b772b6b7a6b1a4b38443b1b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1b5a1a6b7b7a6ba8551a4ba84a841)) = box12133_6_gram138_run0 := by decide +kernel

private theorem box12133_6_gram138_run : box12133_6_gram134_right.bind (run row12133Orientation.signs 26 0xb3212130321021b772b6b7a6b1a4b38443b1b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1b5a1a6b7b7a6ba8551a4ba84a841) = box12133_6_gram138_run0 :=
  box12133_6_gram138_run0_eq

def box12133_6_gram138 : Tree 12 := .close 26 0xb3212130321021b772b6b7a6b1a4b38443b1b7a1b271ba41a6b772b6b7a6ba85a8b4b1a4b7a1b5a1a6b7b7a6ba8551a4ba84a841
private theorem box12133_6_gram138_checked : box12133_6_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram134_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram138_run (by decide +kernel)

def box12133_6_gram134 : Tree 12 := .split 29 0xb243213054b8329551834031b58095809280539850989384908470b3b04343b14031b38443b1b384b18443b1903164b9b498b198b38493849184 1 10 (31708472236044) box12133_6_gram135 box12133_6_gram138
private theorem box12133_6_gram134_checked : box12133_6_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram132_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram134_run box12133_6_gram134_left_eq box12133_6_gram134_right_eq box12133_6_gram135_checked box12133_6_gram138_checked

def box12133_6_gram132 : Tree 12 := .split 3 0x408343818031 4 8 (80278667019206) box12133_6_gram133 box12133_6_gram134
private theorem box12133_6_gram132_checked : box12133_6_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram126_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram132_run box12133_6_gram132_left_eq box12133_6_gram132_right_eq box12133_6_gram133_checked box12133_6_gram134_checked

def box12133_6_gram126 : Tree 12 := .split 1 0x42a1 1 8 (183642296086521) box12133_6_gram127 box12133_6_gram132
private theorem box12133_6_gram126_checked : box12133_6_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram125_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram126_run box12133_6_gram126_left_eq box12133_6_gram126_right_eq box12133_6_gram127_checked box12133_6_gram132_checked

private theorem box12133_6_gram139_run : box12133_6_gram125_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram125_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram125_right

private def box12133_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram125_right 0 0 1 8 (183642296086521) false).map Grid.toRows)
private def box12133_6_gram139_left : Option (Grid 12) := box12133_6_gram139_leftRows.map Grid.ofRows
private theorem box12133_6_gram139_left_eq : splitChild? row12133Orientation.signs box12133_6_gram125_right 0 0 1 8 (183642296086521) false = box12133_6_gram139_left := by decide +kernel

private def box12133_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram125_right 0 0 1 8 (183642296086521) true).map Grid.toRows)
private def box12133_6_gram139_right : Option (Grid 12) := box12133_6_gram139_rightRows.map Grid.ofRows
private theorem box12133_6_gram139_right_eq : splitChild? row12133Orientation.signs box12133_6_gram125_right 0 0 1 8 (183642296086521) true = box12133_6_gram139_right := by decide +kernel

private def box12133_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram139_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031))).map Grid.toRows)
private def box12133_6_gram140_run0 : Option (Grid 12) := box12133_6_gram140_run0Rows.map Grid.ofRows
private theorem box12133_6_gram140_run0_eq : (box12133_6_gram139_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031)) = box12133_6_gram140_run0 := by decide +kernel

private theorem box12133_6_gram140_run : box12133_6_gram139_left.bind (run row12133Orientation.signs 8 0xb580b084518340315398938443818031) = box12133_6_gram140_run0 :=
  box12133_6_gram140_run0_eq

private def box12133_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram140_run0 0 0 4 8 (80278667019206) false).map Grid.toRows)
private def box12133_6_gram140_left : Option (Grid 12) := box12133_6_gram140_leftRows.map Grid.ofRows
private theorem box12133_6_gram140_left_eq : splitChild? row12133Orientation.signs box12133_6_gram140_run0 0 0 4 8 (80278667019206) false = box12133_6_gram140_left := by decide +kernel

private def box12133_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram140_run0 0 0 4 8 (80278667019206) true).map Grid.toRows)
private def box12133_6_gram140_right : Option (Grid 12) := box12133_6_gram140_rightRows.map Grid.ofRows
private theorem box12133_6_gram140_right_eq : splitChild? row12133Orientation.signs box12133_6_gram140_run0 0 0 4 8 (80278667019206) true = box12133_6_gram140_right := by decide +kernel

private def box12133_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram140_left.bind (run row12133Orientation.signs 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b3849184a841))).map Grid.toRows)
private def box12133_6_gram141_run0 : Option (Grid 12) := box12133_6_gram141_run0Rows.map Grid.ofRows
private theorem box12133_6_gram141_run0_eq : (box12133_6_gram140_left.bind (run row12133Orientation.signs 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b3849184a841)) = box12133_6_gram141_run0 := by decide +kernel

private theorem box12133_6_gram141_run : box12133_6_gram140_left.bind (run row12133Orientation.signs 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b3849184a841) = box12133_6_gram141_run0 :=
  box12133_6_gram141_run0_eq

def box12133_6_gram141 : Tree 12 := .close 25 0x312021baba85a8b4b1a4b5a1b2a1ba51a25151a4518354b853989384b18443b1b5a1ba41b498b198ba85ba84b3849184a841
private theorem box12133_6_gram141_checked : box12133_6_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram140_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram141_run (by decide +kernel)

private def box12133_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram140_right.bind (run row12133Orientation.signs 32 0x21a5a1b451a4b1a2a2b1a251ba41b2312130321054b821b772b6b7a6ba85a8b4b1a451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b731b4985398b198ba85ba8493849184a841))).map Grid.toRows)
private def box12133_6_gram142_run0 : Option (Grid 12) := box12133_6_gram142_run0Rows.map Grid.ofRows
private theorem box12133_6_gram142_run0_eq : (box12133_6_gram140_right.bind (run row12133Orientation.signs 32 0x21a5a1b451a4b1a2a2b1a251ba41b2312130321054b821b772b6b7a6ba85a8b4b1a451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b731b4985398b198ba85ba8493849184a841)) = box12133_6_gram142_run0 := by decide +kernel

private def box12133_6_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram142_run0.bind (run row12133Orientation.signs 5 0x21a5a1b451a4b1a2a2b1))).map Grid.toRows)
private def box12133_6_gram142_run32 : Option (Grid 12) := box12133_6_gram142_run32Rows.map Grid.ofRows
private theorem box12133_6_gram142_run32_eq : (box12133_6_gram142_run0.bind (run row12133Orientation.signs 5 0x21a5a1b451a4b1a2a2b1)) = box12133_6_gram142_run32 := by decide +kernel

private theorem box12133_6_gram142_run : box12133_6_gram140_right.bind (run row12133Orientation.signs 37 0x21a5a1b451a4b1a2a2b1a251ba41b2312130321054b821b772b6b7a6ba85a8b4b1a451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b731b4985398b198ba85ba8493849184a841) = box12133_6_gram142_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x21a5a1b451a4b1a2a2b1a251ba41b2312130321054b821b772b6b7a6ba85a8b4b1a451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b731b4985398b198ba85ba8493849184a841 box12133_6_gram142_run0_eq (box12133_6_gram142_run32_eq)

def box12133_6_gram142 : Tree 12 := .close 37 0x21a5a1b451a4b1a2a2b1a251ba41b2312130321054b821b772b6b7a6ba85a8b4b1a451a4b7a1b5a1b2a154b8a6b7ba85a8b45183b5a1ba41b731b4985398b198ba85ba8493849184a841
private theorem box12133_6_gram142_checked : box12133_6_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram140_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram142_run (by decide +kernel)

def box12133_6_gram140 : Tree 12 := .split 8 0xb580b084518340315398938443818031 4 8 (80278667019206) box12133_6_gram141 box12133_6_gram142
private theorem box12133_6_gram140_checked : box12133_6_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram139_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram140_run box12133_6_gram140_left_eq box12133_6_gram140_right_eq box12133_6_gram141_checked box12133_6_gram142_checked

private def box12133_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram139_right.bind (run row12133Orientation.signs 13 0xb580b04343b14031b38443b19041b198b3849184438140818031))).map Grid.toRows)
private def box12133_6_gram143_run0 : Option (Grid 12) := box12133_6_gram143_run0Rows.map Grid.ofRows
private theorem box12133_6_gram143_run0_eq : (box12133_6_gram139_right.bind (run row12133Orientation.signs 13 0xb580b04343b14031b38443b19041b198b3849184438140818031)) = box12133_6_gram143_run0 := by decide +kernel

private theorem box12133_6_gram143_run : box12133_6_gram139_right.bind (run row12133Orientation.signs 13 0xb580b04343b14031b38443b19041b198b3849184438140818031) = box12133_6_gram143_run0 :=
  box12133_6_gram143_run0_eq

private def box12133_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram143_run0 0 0 4 8 (80278667019206) false).map Grid.toRows)
private def box12133_6_gram143_left : Option (Grid 12) := box12133_6_gram143_leftRows.map Grid.ofRows
private theorem box12133_6_gram143_left_eq : splitChild? row12133Orientation.signs box12133_6_gram143_run0 0 0 4 8 (80278667019206) false = box12133_6_gram143_left := by decide +kernel

private def box12133_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram143_run0 0 0 4 8 (80278667019206) true).map Grid.toRows)
private def box12133_6_gram143_right : Option (Grid 12) := box12133_6_gram143_rightRows.map Grid.ofRows
private theorem box12133_6_gram143_right_eq : splitChild? row12133Orientation.signs box12133_6_gram143_run0 0 0 4 8 (80278667019206) true = box12133_6_gram143_right := by decide +kernel

private def box12133_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram143_left.bind (run row12133Orientation.signs 28 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba94908440838143b04343b1a941a841803154b8b498b18491848143))).map Grid.toRows)
private def box12133_6_gram144_run0 : Option (Grid 12) := box12133_6_gram144_run0Rows.map Grid.ofRows
private theorem box12133_6_gram144_run0_eq : (box12133_6_gram143_left.bind (run row12133Orientation.signs 28 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba94908440838143b04343b1a941a841803154b8b498b18491848143)) = box12133_6_gram144_run0 := by decide +kernel

private theorem box12133_6_gram144_run : box12133_6_gram143_left.bind (run row12133Orientation.signs 28 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba94908440838143b04343b1a941a841803154b8b498b18491848143) = box12133_6_gram144_run0 :=
  box12133_6_gram144_run0_eq

def box12133_6_gram144 : Tree 12 := .close 28 0xb052b5a1b2a150a1ba51a251ba41a04151a9b19851985098ba8551a4ba94908440838143b04343b1a941a841803154b8b498b18491848143
private theorem box12133_6_gram144_checked : box12133_6_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram143_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram144_run (by decide +kernel)

private def box12133_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram143_right.bind (run row12133Orientation.signs 20 0xb1a5a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba845183b4985398ba859384a841))).map Grid.toRows)
private def box12133_6_gram145_run0 : Option (Grid 12) := box12133_6_gram145_run0Rows.map Grid.ofRows
private theorem box12133_6_gram145_run0_eq : (box12133_6_gram143_right.bind (run row12133Orientation.signs 20 0xb1a5a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba845183b4985398ba859384a841)) = box12133_6_gram145_run0 := by decide +kernel

private theorem box12133_6_gram145_run : box12133_6_gram143_right.bind (run row12133Orientation.signs 20 0xb1a5a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba845183b4985398ba859384a841) = box12133_6_gram145_run0 :=
  box12133_6_gram145_run0_eq

def box12133_6_gram145 : Tree 12 := .close 20 0xb1a5a1b451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85a8b4b1a4ba845183b4985398ba859384a841
private theorem box12133_6_gram145_checked : box12133_6_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram145_run (by decide +kernel)

def box12133_6_gram143 : Tree 12 := .split 13 0xb580b04343b14031b38443b19041b198b3849184438140818031 4 8 (80278667019206) box12133_6_gram144 box12133_6_gram145
private theorem box12133_6_gram143_checked : box12133_6_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram139_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram143_run box12133_6_gram143_left_eq box12133_6_gram143_right_eq box12133_6_gram144_checked box12133_6_gram145_checked

def box12133_6_gram139 : Tree 12 := .split 0 0x0 1 8 (183642296086521) box12133_6_gram140 box12133_6_gram143
private theorem box12133_6_gram139_checked : box12133_6_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram125_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram139_run box12133_6_gram139_left_eq box12133_6_gram139_right_eq box12133_6_gram140_checked box12133_6_gram143_checked

def box12133_6_gram125 : Tree 12 := .split 1 0xb498 1 10 (43352836386111) box12133_6_gram126 box12133_6_gram139
private theorem box12133_6_gram125_checked : box12133_6_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram115_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram125_run box12133_6_gram125_left_eq box12133_6_gram125_right_eq box12133_6_gram126_checked box12133_6_gram139_checked

def box12133_6_gram115 : Tree 12 := .split 1 0x8431 4 8 (62993160844604) box12133_6_gram116 box12133_6_gram125
theorem box12133_6_gram115_checked : box12133_6_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram115_run box12133_6_gram115_left_eq box12133_6_gram115_right_eq box12133_6_gram116_checked box12133_6_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
