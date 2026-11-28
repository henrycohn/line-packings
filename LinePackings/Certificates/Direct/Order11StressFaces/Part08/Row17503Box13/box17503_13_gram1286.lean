module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram1286_run : box17503_13_gram1285_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1285_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1285_left

private def box17503_13_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1285_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram1286_left : Option (Grid 11) := box17503_13_gram1286_leftRows.map Grid.ofRows
private theorem box17503_13_gram1286_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1285_left 0 0 8 10 (-76457783358415) false = box17503_13_gram1286_left := by decide +kernel

private def box17503_13_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1285_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram1286_right : Option (Grid 11) := box17503_13_gram1286_rightRows.map Grid.ofRows
private theorem box17503_13_gram1286_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1285_left 0 0 8 10 (-76457783358415) true = box17503_13_gram1286_right := by decide +kernel

private theorem box17503_13_gram1287_run : box17503_13_gram1286_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1286_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1286_left

private def box17503_13_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1286_left 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1287_left : Option (Grid 11) := box17503_13_gram1287_leftRows.map Grid.ofRows
private theorem box17503_13_gram1287_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1286_left 0 0 1 8 (128102879811978) false = box17503_13_gram1287_left := by decide +kernel

private def box17503_13_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1286_left 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1287_right : Option (Grid 11) := box17503_13_gram1287_rightRows.map Grid.ofRows
private theorem box17503_13_gram1287_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1286_left 0 0 1 8 (128102879811978) true = box17503_13_gram1287_right := by decide +kernel

private def box17503_13_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1287_left.bind (run row17503Orientation.signs 8 0x408184a0408184a05183a08153a8a08384a1a38187318031))).map Grid.toRows)
private def box17503_13_gram1288_run0 : Option (Grid 11) := box17503_13_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1288_run0_eq : (box17503_13_gram1287_left.bind (run row17503Orientation.signs 8 0x408184a0408184a05183a08153a8a08384a1a38187318031)) = box17503_13_gram1288_run0 := by decide +kernel

private def box17503_13_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1288_run0.bind (run row17503Orientation.signs 4 0x408184a0408184a0))).map Grid.toRows)
private def box17503_13_gram1288_run8 : Option (Grid 11) := box17503_13_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1288_run8_eq : (box17503_13_gram1288_run0.bind (run row17503Orientation.signs 4 0x408184a0408184a0)) = box17503_13_gram1288_run8 := by decide +kernel

private theorem box17503_13_gram1288_run : box17503_13_gram1287_left.bind (run row17503Orientation.signs 12 0x408184a0408184a05183a08153a8a08384a1a38187318031) = box17503_13_gram1288_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x408184a0408184a05183a08153a8a08384a1a38187318031 box17503_13_gram1288_run0_eq (box17503_13_gram1288_run8_eq)

private def box17503_13_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1288_run8 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1288_left : Option (Grid 11) := box17503_13_gram1288_leftRows.map Grid.ofRows
private theorem box17503_13_gram1288_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1288_run8 0 0 1 10 (113591201807175) false = box17503_13_gram1288_left := by decide +kernel

private def box17503_13_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1288_run8 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1288_right : Option (Grid 11) := box17503_13_gram1288_rightRows.map Grid.ofRows
private theorem box17503_13_gram1288_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1288_run8 0 0 1 10 (113591201807175) true = box17503_13_gram1288_right := by decide +kernel

private def box17503_13_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1288_left.bind (run row17503Orientation.signs 8 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081408184a0))).map Grid.toRows)
private def box17503_13_gram1289_run0 : Option (Grid 11) := box17503_13_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1289_run0_eq : (box17503_13_gram1288_left.bind (run row17503Orientation.signs 8 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081408184a0)) = box17503_13_gram1289_run0 := by decide +kernel

private def box17503_13_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1289_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a0))).map Grid.toRows)
private def box17503_13_gram1289_run8 : Option (Grid 11) := box17503_13_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1289_run8_eq : (box17503_13_gram1289_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a0)) = box17503_13_gram1289_run8 := by decide +kernel

private def box17503_13_gram1289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1289_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2857285918475a1a9819781873184a082a05187a087))).map Grid.toRows)
private def box17503_13_gram1289_run16 : Option (Grid 11) := box17503_13_gram1289_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1289_run16_eq : (box17503_13_gram1289_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2857285918475a1a9819781873184a082a05187a087)) = box17503_13_gram1289_run16 := by decide +kernel

private def box17503_13_gram1289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1289_run16.bind (run row17503Orientation.signs 6 0x312021a99276a28572859184))).map Grid.toRows)
private def box17503_13_gram1289_run24 : Option (Grid 11) := box17503_13_gram1289_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1289_run24_eq : (box17503_13_gram1289_run16.bind (run row17503Orientation.signs 6 0x312021a99276a28572859184)) = box17503_13_gram1289_run24 := by decide +kernel

private theorem box17503_13_gram1289_run : box17503_13_gram1288_left.bind (run row17503Orientation.signs 30 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081408184a0) = box17503_13_gram1289_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081408184a0 box17503_13_gram1289_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a0 box17503_13_gram1289_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a99276a2857285918475a1a9819781873184a082a05187a087 box17503_13_gram1289_run16_eq (box17503_13_gram1289_run24_eq)))

def box17503_13_gram1289 : Tree 11 := .close 30 0x312021a99276a2857285918475a1a9819781873184a082a05187a08791847183708387a175a14081a25184a075a851a887a384a1a381a081408184a0
private theorem box17503_13_gram1289_checked : box17503_13_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1288_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1289_run (by decide +kernel)

private def box17503_13_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1288_right.bind (run row17503Orientation.signs 3 0xa25151a8a041))).map Grid.toRows)
private def box17503_13_gram1290_run0 : Option (Grid 11) := box17503_13_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1290_run0_eq : (box17503_13_gram1288_right.bind (run row17503Orientation.signs 3 0xa25151a8a041)) = box17503_13_gram1290_run0 := by decide +kernel

private theorem box17503_13_gram1290_run : box17503_13_gram1288_right.bind (run row17503Orientation.signs 3 0xa25151a8a041) = box17503_13_gram1290_run0 :=
  box17503_13_gram1290_run0_eq

private def box17503_13_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1290_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1290_left : Option (Grid 11) := box17503_13_gram1290_leftRows.map Grid.ofRows
private theorem box17503_13_gram1290_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1290_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1290_left := by decide +kernel

private def box17503_13_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1290_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1290_right : Option (Grid 11) := box17503_13_gram1290_rightRows.map Grid.ofRows
private theorem box17503_13_gram1290_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1290_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1290_right := by decide +kernel

private def box17503_13_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1290_left.bind (run row17503Orientation.signs 8 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a59184718387a1a25184a051a887a3a381408184a0))).map Grid.toRows)
private def box17503_13_gram1291_run0 : Option (Grid 11) := box17503_13_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1291_run0_eq : (box17503_13_gram1290_left.bind (run row17503Orientation.signs 8 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a59184718387a1a25184a051a887a3a381408184a0)) = box17503_13_gram1291_run0 := by decide +kernel

private def box17503_13_gram1291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1291_run0.bind (run row17503Orientation.signs 8 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a591847183))).map Grid.toRows)
private def box17503_13_gram1291_run8 : Option (Grid 11) := box17503_13_gram1291_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1291_run8_eq : (box17503_13_gram1291_run0.bind (run row17503Orientation.signs 8 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a591847183)) = box17503_13_gram1291_run8 := by decide +kernel

private def box17503_13_gram1291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1291_run8.bind (run row17503Orientation.signs 8 0x92a1a9212130321021a99276a285728575a1))).map Grid.toRows)
private def box17503_13_gram1291_run16 : Option (Grid 11) := box17503_13_gram1291_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1291_run16_eq : (box17503_13_gram1291_run8.bind (run row17503Orientation.signs 8 0x92a1a9212130321021a99276a285728575a1)) = box17503_13_gram1291_run16 := by decide +kernel

private def box17503_13_gram1291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1291_run16.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_13_gram1291_run24 : Option (Grid 11) := box17503_13_gram1291_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1291_run24_eq : (box17503_13_gram1291_run16.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_13_gram1291_run24 := by decide +kernel

private theorem box17503_13_gram1291_run : box17503_13_gram1290_left.bind (run row17503Orientation.signs 25 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a59184718387a1a25184a051a887a3a381408184a0) = box17503_13_gram1291_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a59184718387a1a25184a051a887a3a381408184a0 box17503_13_gram1291_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a591847183 box17503_13_gram1291_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a9212130321021a99276a285728575a1 box17503_13_gram1291_run16_eq (box17503_13_gram1291_run24_eq)))

def box17503_13_gram1291 : Tree 11 := .close 25 0x92a1a9212130321021a99276a285728575a1a9819781873182a075a882a59184718387a1a25184a051a887a3a381408184a0
private theorem box17503_13_gram1291_checked : box17503_13_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1290_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1291_run (by decide +kernel)

private def box17503_13_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1290_right.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a285918487a184a082a0a28587a3a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1292_run0 : Option (Grid 11) := box17503_13_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1292_run0_eq : (box17503_13_gram1290_right.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a285918487a184a082a0a28587a3a381a08182a0)) = box17503_13_gram1292_run0 := by decide +kernel

private def box17503_13_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1292_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a2859184))).map Grid.toRows)
private def box17503_13_gram1292_run8 : Option (Grid 11) := box17503_13_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1292_run8_eq : (box17503_13_gram1292_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a981978121a0a087a2859184)) = box17503_13_gram1292_run8 := by decide +kernel

private def box17503_13_gram1292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1292_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram1292_run16 : Option (Grid 11) := box17503_13_gram1292_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1292_run16_eq : (box17503_13_gram1292_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram1292_run16 := by decide +kernel

private theorem box17503_13_gram1292_run : box17503_13_gram1290_right.bind (run row17503Orientation.signs 17 0x927692a172a1a981978121a0a087a285918487a184a082a0a28587a3a381a08182a0) = box17503_13_gram1292_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a172a1a981978121a0a087a285918487a184a082a0a28587a3a381a08182a0 box17503_13_gram1292_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a172a1a981978121a0a087a2859184 box17503_13_gram1292_run8_eq (box17503_13_gram1292_run16_eq))

def box17503_13_gram1292 : Tree 11 := .close 17 0x927692a172a1a981978121a0a087a285918487a184a082a0a28587a3a381a08182a0
private theorem box17503_13_gram1292_checked : box17503_13_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1290_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1292_run (by decide +kernel)

def box17503_13_gram1290 : Tree 11 := .split 3 0xa25151a8a041 8 10 (-88835589508002) box17503_13_gram1291 box17503_13_gram1292
private theorem box17503_13_gram1290_checked : box17503_13_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1288_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1290_run box17503_13_gram1290_left_eq box17503_13_gram1290_right_eq box17503_13_gram1291_checked box17503_13_gram1292_checked

def box17503_13_gram1288 : Tree 11 := .split 12 0x408184a0408184a05183a08153a8a08384a1a38187318031 1 10 (113591201807175) box17503_13_gram1289 box17503_13_gram1290
private theorem box17503_13_gram1288_checked : box17503_13_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1287_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1288_run box17503_13_gram1288_left_eq box17503_13_gram1288_right_eq box17503_13_gram1289_checked box17503_13_gram1290_checked

private def box17503_13_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1287_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_13_gram1293_run0 : Option (Grid 11) := box17503_13_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1293_run0_eq : (box17503_13_gram1287_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_13_gram1293_run0 := by decide +kernel

private theorem box17503_13_gram1293_run : box17503_13_gram1287_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_13_gram1293_run0 :=
  box17503_13_gram1293_run0_eq

private def box17503_13_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1293_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1293_left : Option (Grid 11) := box17503_13_gram1293_leftRows.map Grid.ofRows
private theorem box17503_13_gram1293_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1293_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1293_left := by decide +kernel

private def box17503_13_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1293_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1293_right : Option (Grid 11) := box17503_13_gram1293_rightRows.map Grid.ofRows
private theorem box17503_13_gram1293_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1293_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1293_right := by decide +kernel

private def box17503_13_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1293_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_13_gram1294_run0 : Option (Grid 11) := box17503_13_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1294_run0_eq : (box17503_13_gram1293_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_13_gram1294_run0 := by decide +kernel

private theorem box17503_13_gram1294_run : box17503_13_gram1293_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_13_gram1294_run0 :=
  box17503_13_gram1294_run0_eq

private def box17503_13_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1294_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1294_left : Option (Grid 11) := box17503_13_gram1294_leftRows.map Grid.ofRows
private theorem box17503_13_gram1294_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1294_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1294_left := by decide +kernel

private def box17503_13_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1294_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1294_right : Option (Grid 11) := box17503_13_gram1294_rightRows.map Grid.ofRows
private theorem box17503_13_gram1294_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1294_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1294_right := by decide +kernel

private def box17503_13_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1294_left.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a25151a850a882a587a3a3814381a0814081))).map Grid.toRows)
private def box17503_13_gram1295_run0 : Option (Grid 11) := box17503_13_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run0_eq : (box17503_13_gram1294_left.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a25151a850a882a587a3a3814381a0814081)) = box17503_13_gram1295_run0 := by decide +kernel

private def box17503_13_gram1295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1295_run0.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a251))).map Grid.toRows)
private def box17503_13_gram1295_run8 : Option (Grid 11) := box17503_13_gram1295_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run8_eq : (box17503_13_gram1295_run0.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a251)) = box17503_13_gram1295_run8 := by decide +kernel

private def box17503_13_gram1295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1295_run8.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a0))).map Grid.toRows)
private def box17503_13_gram1295_run16 : Option (Grid 11) := box17503_13_gram1295_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run16_eq : (box17503_13_gram1295_run8.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a0)) = box17503_13_gram1295_run16 := by decide +kernel

private def box17503_13_gram1295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1295_run16.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285))).map Grid.toRows)
private def box17503_13_gram1295_run24 : Option (Grid 11) := box17503_13_gram1295_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run24_eq : (box17503_13_gram1295_run16.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285)) = box17503_13_gram1295_run24 := by decide +kernel

private def box17503_13_gram1295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1295_run24.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a2))).map Grid.toRows)
private def box17503_13_gram1295_run32 : Option (Grid 11) := box17503_13_gram1295_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run32_eq : (box17503_13_gram1295_run24.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a2)) = box17503_13_gram1295_run32 := by decide +kernel

private def box17503_13_gram1295_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1295_run32.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a19381324042989276))).map Grid.toRows)
private def box17503_13_gram1295_run40 : Option (Grid 11) := box17503_13_gram1295_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run40_eq : (box17503_13_gram1295_run32.bind (run row17503Orientation.signs 8 0x9084904390a29052a9429342a04292a142a19381324042989276)) = box17503_13_gram1295_run40 := by decide +kernel

private def box17503_13_gram1295_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1295_run40.bind (run row17503Orientation.signs 5 0x9084904390a29052a942))).map Grid.toRows)
private def box17503_13_gram1295_run48 : Option (Grid 11) := box17503_13_gram1295_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1295_run48_eq : (box17503_13_gram1295_run40.bind (run row17503Orientation.signs 5 0x9084904390a29052a942)) = box17503_13_gram1295_run48 := by decide +kernel

private theorem box17503_13_gram1295_run : box17503_13_gram1294_left.bind (run row17503Orientation.signs 53 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a25151a850a882a587a3a3814381a0814081) = box17503_13_gram1295_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a25151a850a882a587a3a3814381a0814081 box17503_13_gram1295_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a251 box17503_13_gram1295_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a0 box17503_13_gram1295_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285 box17503_13_gram1295_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a2 box17503_13_gram1295_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x9084904390a29052a9429342a04292a142a19381324042989276 box17503_13_gram1295_run40_eq (box17503_13_gram1295_run48_eq))))))

def box17503_13_gram1295 : Tree 11 := .close 53 0x9084904390a29052a9429342a04292a142a1938132404298927691a272a1978182a021a09276a28591a292a172a1a981904182a021a09276a285918472a184a082a021a0a285408184a082a0a28582a042a0a28582a087a1a25151a850a882a587a3a3814381a0814081
private theorem box17503_13_gram1295_checked : box17503_13_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1294_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1295_run (by decide +kernel)

private def box17503_13_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1294_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a25175a851a870a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1296_run0 : Option (Grid 11) := box17503_13_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1296_run0_eq : (box17503_13_gram1294_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a25175a851a870a8918487a384a1a381a081)) = box17503_13_gram1296_run0 := by decide +kernel

private def box17503_13_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1296_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a251))).map Grid.toRows)
private def box17503_13_gram1296_run8 : Option (Grid 11) := box17503_13_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1296_run8_eq : (box17503_13_gram1296_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a251)) = box17503_13_gram1296_run8 := by decide +kernel

private def box17503_13_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1296_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781))).map Grid.toRows)
private def box17503_13_gram1296_run16 : Option (Grid 11) := box17503_13_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1296_run16_eq : (box17503_13_gram1296_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781)) = box17503_13_gram1296_run16 := by decide +kernel

private def box17503_13_gram1296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1296_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a9819781))).map Grid.toRows)
private def box17503_13_gram1296_run24 : Option (Grid 11) := box17503_13_gram1296_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1296_run24_eq : (box17503_13_gram1296_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a9819781)) = box17503_13_gram1296_run24 := by decide +kernel

private def box17503_13_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1296_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a94298))).map Grid.toRows)
private def box17503_13_gram1296_run32 : Option (Grid 11) := box17503_13_gram1296_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1296_run32_eq : (box17503_13_gram1296_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a021a94298)) = box17503_13_gram1296_run32 := by decide +kernel

private theorem box17503_13_gram1296_run : box17503_13_gram1294_right.bind (run row17503Orientation.signs 40 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a25175a851a870a8918487a384a1a381a081) = box17503_13_gram1296_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a25175a851a870a8918487a384a1a381a081 box17503_13_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a251 box17503_13_gram1296_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781 box17503_13_gram1296_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a9819781 box17503_13_gram1296_run24_eq (box17503_13_gram1296_run32_eq))))

def box17503_13_gram1296 : Tree 11 := .close 40 0xa94292a142a1a92142a021a021a942989276a2857285918491a292a1a981978184a082a021a09276a285728591849781408184a082a0a08787a175a14081a25175a851a870a8918487a384a1a381a081
private theorem box17503_13_gram1296_checked : box17503_13_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1294_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1296_run (by decide +kernel)

def box17503_13_gram1294 : Tree 11 := .split 2 0x84a1a371 8 10 (-88835589508002) box17503_13_gram1295 box17503_13_gram1296
private theorem box17503_13_gram1294_checked : box17503_13_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1293_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1294_run box17503_13_gram1294_left_eq box17503_13_gram1294_right_eq box17503_13_gram1295_checked box17503_13_gram1296_checked

private def box17503_13_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1293_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram1297_run0 : Option (Grid 11) := box17503_13_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1297_run0_eq : (box17503_13_gram1293_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram1297_run0 := by decide +kernel

private theorem box17503_13_gram1297_run : box17503_13_gram1293_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram1297_run0 :=
  box17503_13_gram1297_run0_eq

private def box17503_13_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1297_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1297_left : Option (Grid 11) := box17503_13_gram1297_leftRows.map Grid.ofRows
private theorem box17503_13_gram1297_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1297_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1297_left := by decide +kernel

private def box17503_13_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1297_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1297_right : Option (Grid 11) := box17503_13_gram1297_rightRows.map Grid.ofRows
private theorem box17503_13_gram1297_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1297_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1297_right := by decide +kernel

private def box17503_13_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1297_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram1298_run0 : Option (Grid 11) := box17503_13_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1298_run0_eq : (box17503_13_gram1297_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081)) = box17503_13_gram1298_run0 := by decide +kernel

private def box17503_13_gram1298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1298_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1298_run8 : Option (Grid 11) := box17503_13_gram1298_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1298_run8_eq : (box17503_13_gram1298_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_13_gram1298_run8 := by decide +kernel

private theorem box17503_13_gram1298_run : box17503_13_gram1297_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081) = box17503_13_gram1298_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081 box17503_13_gram1298_run0_eq (box17503_13_gram1298_run8_eq)

private def box17503_13_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1298_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1298_left : Option (Grid 11) := box17503_13_gram1298_leftRows.map Grid.ofRows
private theorem box17503_13_gram1298_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1298_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1298_left := by decide +kernel

private def box17503_13_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1298_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1298_right : Option (Grid 11) := box17503_13_gram1298_rightRows.map Grid.ofRows
private theorem box17503_13_gram1298_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1298_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1298_right := by decide +kernel

private def box17503_13_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1298_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_13_gram1299_run0 : Option (Grid 11) := box17503_13_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1299_run0_eq : (box17503_13_gram1298_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0958050a891849084908384a19381a08140818031)) = box17503_13_gram1299_run0 := by decide +kernel

private def box17503_13_gram1299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1299_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0958050a8))).map Grid.toRows)
private def box17503_13_gram1299_run8 : Option (Grid 11) := box17503_13_gram1299_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1299_run8_eq : (box17503_13_gram1299_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0958050a8)) = box17503_13_gram1299_run8 := by decide +kernel

private theorem box17503_13_gram1299_run : box17503_13_gram1298_left.bind (run row17503Orientation.signs 16 0x809490a2905292a1a98121a0958050a891849084908384a19381a08140818031) = box17503_13_gram1299_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a98121a0958050a891849084908384a19381a08140818031 box17503_13_gram1299_run0_eq (box17503_13_gram1299_run8_eq)

def box17503_13_gram1299 : Tree 11 := .close 16 0x809490a2905292a1a98121a0958050a891849084908384a19381a08140818031
private theorem box17503_13_gram1299_checked : box17503_13_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1298_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1299_run (by decide +kernel)

private def box17503_13_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1298_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a091a850a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_13_gram1300_run0 : Option (Grid 11) := box17503_13_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1300_run0_eq : (box17503_13_gram1298_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a091a850a89184954384a193814381a0818031)) = box17503_13_gram1300_run0 := by decide +kernel

private def box17503_13_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1300_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a091a8))).map Grid.toRows)
private def box17503_13_gram1300_run8 : Option (Grid 11) := box17503_13_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1300_run8_eq : (box17503_13_gram1300_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a9814081903121a091a8)) = box17503_13_gram1300_run8 := by decide +kernel

private def box17503_13_gram1300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1300_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_13_gram1300_run16 : Option (Grid 11) := box17503_13_gram1300_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1300_run16_eq : (box17503_13_gram1300_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_13_gram1300_run16 := by decide +kernel

private theorem box17503_13_gram1300_run : box17503_13_gram1298_right.bind (run row17503Orientation.signs 17 0x409890a2905292a1a9814081903121a091a850a89184954384a193814381a0818031) = box17503_13_gram1300_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x409890a2905292a1a9814081903121a091a850a89184954384a193814381a0818031 box17503_13_gram1300_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x409890a2905292a1a9814081903121a091a8 box17503_13_gram1300_run8_eq (box17503_13_gram1300_run16_eq))

def box17503_13_gram1300 : Tree 11 := .close 17 0x409890a2905292a1a9814081903121a091a850a89184954384a193814381a0818031
private theorem box17503_13_gram1300_checked : box17503_13_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1298_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1300_run (by decide +kernel)

def box17503_13_gram1298 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a054a1a25153a851a8918484a1a081 1 8 (140125040652363) box17503_13_gram1299 box17503_13_gram1300
private theorem box17503_13_gram1298_checked : box17503_13_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1297_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1298_run box17503_13_gram1298_left_eq box17503_13_gram1298_right_eq box17503_13_gram1299_checked box17503_13_gram1300_checked

private def box17503_13_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1297_right.bind (run row17503Orientation.signs 8 0xa285918482a0a28582a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_13_gram1301_run0 : Option (Grid 11) := box17503_13_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1301_run0_eq : (box17503_13_gram1297_right.bind (run row17503Orientation.signs 8 0xa285918482a0a28582a054a1a25153a851a884a1a081)) = box17503_13_gram1301_run0 := by decide +kernel

private def box17503_13_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1301_run0.bind (run row17503Orientation.signs 3 0xa285918482a0))).map Grid.toRows)
private def box17503_13_gram1301_run8 : Option (Grid 11) := box17503_13_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1301_run8_eq : (box17503_13_gram1301_run0.bind (run row17503Orientation.signs 3 0xa285918482a0)) = box17503_13_gram1301_run8 := by decide +kernel

private theorem box17503_13_gram1301_run : box17503_13_gram1297_right.bind (run row17503Orientation.signs 11 0xa285918482a0a28582a054a1a25153a851a884a1a081) = box17503_13_gram1301_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa285918482a0a28582a054a1a25153a851a884a1a081 box17503_13_gram1301_run0_eq (box17503_13_gram1301_run8_eq)

private def box17503_13_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1301_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1301_left : Option (Grid 11) := box17503_13_gram1301_leftRows.map Grid.ofRows
private theorem box17503_13_gram1301_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1301_run8 0 0 1 8 (140125040652363) false = box17503_13_gram1301_left := by decide +kernel

private def box17503_13_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1301_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1301_right : Option (Grid 11) := box17503_13_gram1301_rightRows.map Grid.ofRows
private theorem box17503_13_gram1301_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1301_run8 0 0 1 8 (140125040652363) true = box17503_13_gram1301_right := by decide +kernel

private def box17503_13_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1301_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0))).map Grid.toRows)
private def box17503_13_gram1302_run0 : Option (Grid 11) := box17503_13_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1302_run0_eq : (box17503_13_gram1301_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0)) = box17503_13_gram1302_run0 := by decide +kernel

private def box17503_13_gram1302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1302_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a285))).map Grid.toRows)
private def box17503_13_gram1302_run8 : Option (Grid 11) := box17503_13_gram1302_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1302_run8_eq : (box17503_13_gram1302_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a8a285)) = box17503_13_gram1302_run8 := by decide +kernel

private def box17503_13_gram1302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1302_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1302_run16 : Option (Grid 11) := box17503_13_gram1302_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1302_run16_eq : (box17503_13_gram1302_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1302_run16 := by decide +kernel

private theorem box17503_13_gram1302_run : box17503_13_gram1301_left.bind (run row17503Orientation.signs 17 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0) = box17503_13_gram1302_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0 box17503_13_gram1302_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a981408121a050a8a285 box17503_13_gram1302_run8_eq (box17503_13_gram1302_run16_eq))

def box17503_13_gram1302 : Tree 11 := .close 17 0x809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0
private theorem box17503_13_gram1302_checked : box17503_13_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1301_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1302_run (by decide +kernel)

private def box17503_13_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1301_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0))).map Grid.toRows)
private def box17503_13_gram1303_run0 : Option (Grid 11) := box17503_13_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1303_run0_eq : (box17503_13_gram1301_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0)) = box17503_13_gram1303_run0 := by decide +kernel

private def box17503_13_gram1303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1303_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a050a8a285))).map Grid.toRows)
private def box17503_13_gram1303_run8 : Option (Grid 11) := box17503_13_gram1303_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1303_run8_eq : (box17503_13_gram1303_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a981408121a050a8a285)) = box17503_13_gram1303_run8 := by decide +kernel

private def box17503_13_gram1303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1303_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_13_gram1303_run16 : Option (Grid 11) := box17503_13_gram1303_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1303_run16_eq : (box17503_13_gram1303_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_13_gram1303_run16 := by decide +kernel

private theorem box17503_13_gram1303_run : box17503_13_gram1301_right.bind (run row17503Orientation.signs 18 0x4098809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0) = box17503_13_gram1303_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0 box17503_13_gram1303_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a1a981408121a050a8a285 box17503_13_gram1303_run8_eq (box17503_13_gram1303_run16_eq))

def box17503_13_gram1303 : Tree 11 := .close 18 0x4098809490a2905292a1a981408121a050a8a2859184954384a193814381a081803182a0
private theorem box17503_13_gram1303_checked : box17503_13_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1301_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1303_run (by decide +kernel)

def box17503_13_gram1301 : Tree 11 := .split 11 0xa285918482a0a28582a054a1a25153a851a884a1a081 1 8 (140125040652363) box17503_13_gram1302 box17503_13_gram1303
private theorem box17503_13_gram1301_checked : box17503_13_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1297_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1301_run box17503_13_gram1301_left_eq box17503_13_gram1301_right_eq box17503_13_gram1302_checked box17503_13_gram1303_checked

def box17503_13_gram1297 : Tree 11 := .split 1 0x51a4 8 10 (-88835589508002) box17503_13_gram1298 box17503_13_gram1301
private theorem box17503_13_gram1297_checked : box17503_13_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1293_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1297_run box17503_13_gram1297_left_eq box17503_13_gram1297_right_eq box17503_13_gram1298_checked box17503_13_gram1301_checked

def box17503_13_gram1293 : Tree 11 := .split 3 0xa083a3818031 1 10 (113591201807175) box17503_13_gram1294 box17503_13_gram1297
private theorem box17503_13_gram1293_checked : box17503_13_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1287_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1293_run box17503_13_gram1293_left_eq box17503_13_gram1293_right_eq box17503_13_gram1294_checked box17503_13_gram1297_checked

def box17503_13_gram1287 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1288 box17503_13_gram1293
private theorem box17503_13_gram1287_checked : box17503_13_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1286_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1287_run box17503_13_gram1287_left_eq box17503_13_gram1287_right_eq box17503_13_gram1288_checked box17503_13_gram1293_checked

private theorem box17503_13_gram1304_run : box17503_13_gram1286_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1286_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1286_right

private def box17503_13_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1286_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram1304_left : Option (Grid 11) := box17503_13_gram1304_leftRows.map Grid.ofRows
private theorem box17503_13_gram1304_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1286_right 0 0 1 8 (128102879811978) false = box17503_13_gram1304_left := by decide +kernel

private def box17503_13_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1286_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram1304_right : Option (Grid 11) := box17503_13_gram1304_rightRows.map Grid.ofRows
private theorem box17503_13_gram1304_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1286_right 0 0 1 8 (128102879811978) true = box17503_13_gram1304_right := by decide +kernel

private def box17503_13_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1304_left.bind (run row17503Orientation.signs 8 0x9041408184a051a050a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram1305_run0 : Option (Grid 11) := box17503_13_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1305_run0_eq : (box17503_13_gram1304_left.bind (run row17503Orientation.signs 8 0x9041408184a051a050a8918484a1a0818031)) = box17503_13_gram1305_run0 := by decide +kernel

private def box17503_13_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1305_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_13_gram1305_run8 : Option (Grid 11) := box17503_13_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1305_run8_eq : (box17503_13_gram1305_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_13_gram1305_run8 := by decide +kernel

private theorem box17503_13_gram1305_run : box17503_13_gram1304_left.bind (run row17503Orientation.signs 9 0x9041408184a051a050a8918484a1a0818031) = box17503_13_gram1305_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9041408184a051a050a8918484a1a0818031 box17503_13_gram1305_run0_eq (box17503_13_gram1305_run8_eq)

private def box17503_13_gram1305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1305_run8 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1305_left : Option (Grid 11) := box17503_13_gram1305_leftRows.map Grid.ofRows
private theorem box17503_13_gram1305_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1305_run8 0 0 8 10 (-64079977208828) false = box17503_13_gram1305_left := by decide +kernel

private def box17503_13_gram1305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1305_run8 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1305_right : Option (Grid 11) := box17503_13_gram1305_rightRows.map Grid.ofRows
private theorem box17503_13_gram1305_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1305_run8 0 0 8 10 (-64079977208828) true = box17503_13_gram1305_right := by decide +kernel

private def box17503_13_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1305_left.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285408184a082a04081a25184a051a850a8))).map Grid.toRows)
private def box17503_13_gram1306_run0 : Option (Grid 11) := box17503_13_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run0_eq : (box17503_13_gram1305_left.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285408184a082a04081a25184a051a850a8)) = box17503_13_gram1306_run0 := by decide +kernel

private def box17503_13_gram1306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run0.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285))).map Grid.toRows)
private def box17503_13_gram1306_run8 : Option (Grid 11) := box17503_13_gram1306_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run8_eq : (box17503_13_gram1306_run0.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285)) = box17503_13_gram1306_run8 := by decide +kernel

private def box17503_13_gram1306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run8.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a981938143814081))).map Grid.toRows)
private def box17503_13_gram1306_run16 : Option (Grid 11) := box17503_13_gram1306_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run16_eq : (box17503_13_gram1306_run8.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a981938143814081)) = box17503_13_gram1306_run16 := by decide +kernel

private def box17503_13_gram1306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run16.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a285))).map Grid.toRows)
private def box17503_13_gram1306_run24 : Option (Grid 11) := box17503_13_gram1306_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run24_eq : (box17503_13_gram1306_run16.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a285)) = box17503_13_gram1306_run24 := by decide +kernel

private def box17503_13_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run24.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a28590849243))).map Grid.toRows)
private def box17503_13_gram1306_run32 : Option (Grid 11) := box17503_13_gram1306_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run32_eq : (box17503_13_gram1306_run24.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a28590849243)) = box17503_13_gram1306_run32 := by decide +kernel

private def box17503_13_gram1306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run32.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a491849052))).map Grid.toRows)
private def box17503_13_gram1306_run40 : Option (Grid 11) := box17503_13_gram1306_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run40_eq : (box17503_13_gram1306_run32.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a491849052)) = box17503_13_gram1306_run40 := by decide +kernel

private def box17503_13_gram1306_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run40.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a940))).map Grid.toRows)
private def box17503_13_gram1306_run48 : Option (Grid 11) := box17503_13_gram1306_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run48_eq : (box17503_13_gram1306_run40.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a940)) = box17503_13_gram1306_run48 := by decide +kernel

private def box17503_13_gram1306_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run48.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298))).map Grid.toRows)
private def box17503_13_gram1306_run56 : Option (Grid 11) := box17503_13_gram1306_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run56_eq : (box17503_13_gram1306_run48.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298)) = box17503_13_gram1306_run56 := by decide +kernel

private def box17503_13_gram1306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run56.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062))).map Grid.toRows)
private def box17503_13_gram1306_run64 : Option (Grid 11) := box17503_13_gram1306_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run64_eq : (box17503_13_gram1306_run56.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062)) = box17503_13_gram1306_run64 := by decide +kernel

private def box17503_13_gram1306_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run64.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180))).map Grid.toRows)
private def box17503_13_gram1306_run72 : Option (Grid 11) := box17503_13_gram1306_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run72_eq : (box17503_13_gram1306_run64.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180)) = box17503_13_gram1306_run72 := by decide +kernel

private def box17503_13_gram1306_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run72.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210))).map Grid.toRows)
private def box17503_13_gram1306_run80 : Option (Grid 11) := box17503_13_gram1306_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run80_eq : (box17503_13_gram1306_run72.bind (run row17503Orientation.signs 8 0x91a421a4429397629062603292a172a193819081a9809180a94021303210)) = box17503_13_gram1306_run80 := by decide +kernel

private def box17503_13_gram1306_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_run80.bind (run row17503Orientation.signs 7 0x91a421a4429397629062603292a1))).map Grid.toRows)
private def box17503_13_gram1306_run88 : Option (Grid 11) := box17503_13_gram1306_run88Rows.map Grid.ofRows
private theorem box17503_13_gram1306_run88_eq : (box17503_13_gram1306_run80.bind (run row17503Orientation.signs 7 0x91a421a4429397629062603292a1)) = box17503_13_gram1306_run88 := by decide +kernel

private theorem box17503_13_gram1306_run : box17503_13_gram1305_left.bind (run row17503Orientation.signs 95 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285408184a082a04081a25184a051a850a8) = box17503_13_gram1306_run88 :=
  run_from_eq row17503Orientation.signs 8 87 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285408184a082a04081a25184a051a850a8 box17503_13_gram1306_run0_eq (run_from_eq row17503Orientation.signs 8 79 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285 box17503_13_gram1306_run8_eq (run_from_eq row17503Orientation.signs 8 71 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a981938143814081 box17503_13_gram1306_run16_eq (run_from_eq row17503Orientation.signs 8 63 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a285 box17503_13_gram1306_run24_eq (run_from_eq row17503Orientation.signs 8 55 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a28590849243 box17503_13_gram1306_run32_eq (run_from_eq row17503Orientation.signs 8 47 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a491849052 box17503_13_gram1306_run40_eq (run_from_eq row17503Orientation.signs 8 39 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a940 box17503_13_gram1306_run48_eq (run_from_eq row17503Orientation.signs 8 31 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298 box17503_13_gram1306_run56_eq (run_from_eq row17503Orientation.signs 8 23 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062 box17503_13_gram1306_run64_eq (run_from_eq row17503Orientation.signs 8 15 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180 box17503_13_gram1306_run72_eq (run_from_eq row17503Orientation.signs 8 7 0x91a421a4429397629062603292a172a193819081a9809180a94021303210 box17503_13_gram1306_run80_eq (box17503_13_gram1306_run88_eq)))))))))))

private def box17503_13_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1306_run88 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1306_left : Option (Grid 11) := box17503_13_gram1306_leftRows.map Grid.ofRows
private theorem box17503_13_gram1306_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1306_run88 0 0 1 10 (113591201807175) false = box17503_13_gram1306_left := by decide +kernel

private def box17503_13_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1306_run88 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1306_right : Option (Grid 11) := box17503_13_gram1306_rightRows.map Grid.ofRows
private theorem box17503_13_gram1306_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1306_run88 0 0 1 10 (113591201807175) true = box17503_13_gram1306_right := by decide +kernel

private def box17503_13_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_left.bind (run row17503Orientation.signs 7 0x97a1a971a941a921918021303210))).map Grid.toRows)
private def box17503_13_gram1307_run0 : Option (Grid 11) := box17503_13_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1307_run0_eq : (box17503_13_gram1306_left.bind (run row17503Orientation.signs 7 0x97a1a971a941a921918021303210)) = box17503_13_gram1307_run0 := by decide +kernel

private theorem box17503_13_gram1307_run : box17503_13_gram1306_left.bind (run row17503Orientation.signs 7 0x97a1a971a941a921918021303210) = box17503_13_gram1307_run0 :=
  box17503_13_gram1307_run0_eq

def box17503_13_gram1307 : Tree 11 := .close 7 0x97a1a971a941a921918021303210
private theorem box17503_13_gram1307_checked : box17503_13_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1306_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1307_run (by decide +kernel)

private def box17503_13_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1306_right.bind (run row17503Orientation.signs 7 0x97a1a971a941a921918021303210))).map Grid.toRows)
private def box17503_13_gram1308_run0 : Option (Grid 11) := box17503_13_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1308_run0_eq : (box17503_13_gram1306_right.bind (run row17503Orientation.signs 7 0x97a1a971a941a921918021303210)) = box17503_13_gram1308_run0 := by decide +kernel

private theorem box17503_13_gram1308_run : box17503_13_gram1306_right.bind (run row17503Orientation.signs 7 0x97a1a971a941a921918021303210) = box17503_13_gram1308_run0 :=
  box17503_13_gram1308_run0_eq

def box17503_13_gram1308 : Tree 11 := .close 7 0x97a1a971a941a921918021303210
private theorem box17503_13_gram1308_checked : box17503_13_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1306_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1308_run (by decide +kernel)

def box17503_13_gram1306 : Tree 11 := .split 95 0x91a421a4429397629062603292a172a193819081a9809180a94021303210729691a421a49062603292a1a9809180a940213032104298a28591a421a49062603292a182a0a9402130a92032104298a28591a421a49062603292a182a0a94032402130a9204298a28521a49184905284a082a0958032404298a285908492439582408184a082a042a032404298a28592a182a042a0a285a98193814381408184a082a0a2859184408184a082a0a285408184a082a04081a25184a051a850a8 1 10 (113591201807175) box17503_13_gram1307 box17503_13_gram1308
private theorem box17503_13_gram1306_checked : box17503_13_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1305_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1306_run box17503_13_gram1306_left_eq box17503_13_gram1306_right_eq box17503_13_gram1307_checked box17503_13_gram1308_checked

private def box17503_13_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1305_right.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a25184a021a051a891849084a081408184a0))).map Grid.toRows)
private def box17503_13_gram1309_run0 : Option (Grid 11) := box17503_13_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run0_eq : (box17503_13_gram1305_right.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a25184a021a051a891849084a081408184a0)) = box17503_13_gram1309_run0 := by decide +kernel

private def box17503_13_gram1309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run0.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a251))).map Grid.toRows)
private def box17503_13_gram1309_run8 : Option (Grid 11) := box17503_13_gram1309_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run8_eq : (box17503_13_gram1309_run0.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a251)) = box17503_13_gram1309_run8 := by decide +kernel

private def box17503_13_gram1309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run8.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285))).map Grid.toRows)
private def box17503_13_gram1309_run16 : Option (Grid 11) := box17503_13_gram1309_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run16_eq : (box17503_13_gram1309_run8.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285)) = box17503_13_gram1309_run16 := by decide +kernel

private def box17503_13_gram1309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run16.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a0))).map Grid.toRows)
private def box17503_13_gram1309_run24 : Option (Grid 11) := box17503_13_gram1309_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run24_eq : (box17503_13_gram1309_run16.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a0)) = box17503_13_gram1309_run24 := by decide +kernel

private def box17503_13_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run24.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a032404310))).map Grid.toRows)
private def box17503_13_gram1309_run32 : Option (Grid 11) := box17503_13_gram1309_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run32_eq : (box17503_13_gram1309_run24.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a032404310)) = box17503_13_gram1309_run32 := by decide +kernel

private def box17503_13_gram1309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run32.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a0))).map Grid.toRows)
private def box17503_13_gram1309_run40 : Option (Grid 11) := box17503_13_gram1309_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run40_eq : (box17503_13_gram1309_run32.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a0)) = box17503_13_gram1309_run40 := by decide +kernel

private def box17503_13_gram1309_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run40.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a98032402130))).map Grid.toRows)
private def box17503_13_gram1309_run48 : Option (Grid 11) := box17503_13_gram1309_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run48_eq : (box17503_13_gram1309_run40.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a98032402130)) = box17503_13_gram1309_run48 := by decide +kernel

private def box17503_13_gram1309_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run48.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a49062))).map Grid.toRows)
private def box17503_13_gram1309_run56 : Option (Grid 11) := box17503_13_gram1309_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run56_eq : (box17503_13_gram1309_run48.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a49062)) = box17503_13_gram1309_run56 := by decide +kernel

private def box17503_13_gram1309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run56.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a490626032938190819231))).map Grid.toRows)
private def box17503_13_gram1309_run64 : Option (Grid 11) := box17503_13_gram1309_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run64_eq : (box17503_13_gram1309_run56.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130429891a421a490626032938190819231)) = box17503_13_gram1309_run64 := by decide +kernel

private def box17503_13_gram1309_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run64.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130))).map Grid.toRows)
private def box17503_13_gram1309_run72 : Option (Grid 11) := box17503_13_gram1309_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run72_eq : (box17503_13_gram1309_run64.bind (run row17503Orientation.signs 8 0x40989062603292312130321021a4429393819231918032402130)) = box17503_13_gram1309_run72 := by decide +kernel

private def box17503_13_gram1309_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1309_run72.bind (run row17503Orientation.signs 5 0x40989062603292312130))).map Grid.toRows)
private def box17503_13_gram1309_run80 : Option (Grid 11) := box17503_13_gram1309_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1309_run80_eq : (box17503_13_gram1309_run72.bind (run row17503Orientation.signs 5 0x40989062603292312130)) = box17503_13_gram1309_run80 := by decide +kernel

private theorem box17503_13_gram1309_run : box17503_13_gram1305_right.bind (run row17503Orientation.signs 85 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a25184a021a051a891849084a081408184a0) = box17503_13_gram1309_run80 :=
  run_from_eq row17503Orientation.signs 8 77 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a25184a021a051a891849084a081408184a0 box17503_13_gram1309_run0_eq (run_from_eq row17503Orientation.signs 8 69 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a251 box17503_13_gram1309_run8_eq (run_from_eq row17503Orientation.signs 8 61 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285 box17503_13_gram1309_run16_eq (run_from_eq row17503Orientation.signs 8 53 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a0 box17503_13_gram1309_run24_eq (run_from_eq row17503Orientation.signs 8 45 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a032404310 box17503_13_gram1309_run32_eq (run_from_eq row17503Orientation.signs 8 37 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a0 box17503_13_gram1309_run40_eq (run_from_eq row17503Orientation.signs 8 29 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a98032402130 box17503_13_gram1309_run48_eq (run_from_eq row17503Orientation.signs 8 21 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a49062 box17503_13_gram1309_run56_eq (run_from_eq row17503Orientation.signs 8 13 0x40989062603292312130321021a4429393819231918032402130429891a421a490626032938190819231 box17503_13_gram1309_run64_eq (run_from_eq row17503Orientation.signs 8 5 0x40989062603292312130321021a4429393819231918032402130 box17503_13_gram1309_run72_eq (box17503_13_gram1309_run80_eq))))))))))

def box17503_13_gram1309 : Tree 11 := .close 85 0x40989062603292312130321021a4429393819231918032402130429891a421a49062603293819081923182a0a980324021304298a28591a4906260324381923184a082a0a9803240213043104298a285906260324081923184a082a0324021304298a28582a0324043104298a285938143814081923182a042a02130321021a8a285918484a082a0a285408184a082a0a28582a093814081a25184a021a051a891849084a081408184a0
private theorem box17503_13_gram1309_checked : box17503_13_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1305_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1309_run (by decide +kernel)

def box17503_13_gram1305 : Tree 11 := .split 9 0x9041408184a051a050a8918484a1a0818031 8 10 (-64079977208828) box17503_13_gram1306 box17503_13_gram1309
private theorem box17503_13_gram1305_checked : box17503_13_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1304_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1305_run box17503_13_gram1305_left_eq box17503_13_gram1305_right_eq box17503_13_gram1306_checked box17503_13_gram1309_checked

private def box17503_13_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1304_right.bind (run row17503Orientation.signs 8 0x5183a081408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_13_gram1310_run0 : Option (Grid 11) := box17503_13_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1310_run0_eq : (box17503_13_gram1304_right.bind (run row17503Orientation.signs 8 0x5183a081408153a8a08384a1a3818031)) = box17503_13_gram1310_run0 := by decide +kernel

private theorem box17503_13_gram1310_run : box17503_13_gram1304_right.bind (run row17503Orientation.signs 8 0x5183a081408153a8a08384a1a3818031) = box17503_13_gram1310_run0 :=
  box17503_13_gram1310_run0_eq

private def box17503_13_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1310_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1310_left : Option (Grid 11) := box17503_13_gram1310_leftRows.map Grid.ofRows
private theorem box17503_13_gram1310_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1310_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1310_left := by decide +kernel

private def box17503_13_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1310_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1310_right : Option (Grid 11) := box17503_13_gram1310_rightRows.map Grid.ofRows
private theorem box17503_13_gram1310_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1310_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1310_right := by decide +kernel

private theorem box17503_13_gram1311_run : box17503_13_gram1310_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1310_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1310_left

private def box17503_13_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1310_left 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1311_left : Option (Grid 11) := box17503_13_gram1311_leftRows.map Grid.ofRows
private theorem box17503_13_gram1311_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1310_left 0 0 1 10 (113591201807175) false = box17503_13_gram1311_left := by decide +kernel

private def box17503_13_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1310_left 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1311_right : Option (Grid 11) := box17503_13_gram1311_rightRows.map Grid.ofRows
private theorem box17503_13_gram1311_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1310_left 0 0 1 10 (113591201807175) true = box17503_13_gram1311_right := by decide +kernel

private def box17503_13_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1311_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a193814081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1312_run0 : Option (Grid 11) := box17503_13_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1312_run0_eq : (box17503_13_gram1311_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a193814081a25151a8918487a384a1a381a081)) = box17503_13_gram1312_run0 := by decide +kernel

private def box17503_13_gram1312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1312_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a19381))).map Grid.toRows)
private def box17503_13_gram1312_run8 : Option (Grid 11) := box17503_13_gram1312_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1312_run8_eq : (box17503_13_gram1312_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a19381)) = box17503_13_gram1312_run8 := by decide +kernel

private def box17503_13_gram1312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1312_run8.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285918475a1a9819781))).map Grid.toRows)
private def box17503_13_gram1312_run16 : Option (Grid 11) := box17503_13_gram1312_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1312_run16_eq : (box17503_13_gram1312_run8.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2857285918475a1a9819781)) = box17503_13_gram1312_run16 := by decide +kernel

private def box17503_13_gram1312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1312_run16.bind (run row17503Orientation.signs 4 0x932121a0321021a9))).map Grid.toRows)
private def box17503_13_gram1312_run24 : Option (Grid 11) := box17503_13_gram1312_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1312_run24_eq : (box17503_13_gram1312_run16.bind (run row17503Orientation.signs 4 0x932121a0321021a9)) = box17503_13_gram1312_run24 := by decide +kernel

private theorem box17503_13_gram1312_run : box17503_13_gram1311_left.bind (run row17503Orientation.signs 28 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a193814081a25151a8918487a384a1a381a081) = box17503_13_gram1312_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a193814081a25151a8918487a384a1a381a081 box17503_13_gram1312_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a19381 box17503_13_gram1312_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x932121a0321021a9a0879276a2857285918475a1a9819781 box17503_13_gram1312_run16_eq (box17503_13_gram1312_run24_eq)))

def box17503_13_gram1312 : Tree 11 := .close 28 0x932121a0321021a9a0879276a2857285918475a1a981978184a082a075a870a8a087718387a193814081a25151a8918487a384a1a381a081
private theorem box17503_13_gram1312_checked : box17503_13_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1311_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1312_run (by decide +kernel)

private def box17503_13_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1311_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28584a082a0918454a14081a25184a053a851a884a1a381a041))).map Grid.toRows)
private def box17503_13_gram1313_run0 : Option (Grid 11) := box17503_13_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1313_run0_eq : (box17503_13_gram1311_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28584a082a0918454a14081a25184a053a851a884a1a381a041)) = box17503_13_gram1313_run0 := by decide +kernel

private def box17503_13_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1313_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28584a082a0918454a1))).map Grid.toRows)
private def box17503_13_gram1313_run8 : Option (Grid 11) := box17503_13_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1313_run8_eq : (box17503_13_gram1313_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28584a082a0918454a1)) = box17503_13_gram1313_run8 := by decide +kernel

private def box17503_13_gram1313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1313_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_13_gram1313_run16 : Option (Grid 11) := box17503_13_gram1313_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1313_run16_eq : (box17503_13_gram1313_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_13_gram1313_run16 := by decide +kernel

private theorem box17503_13_gram1313_run : box17503_13_gram1311_right.bind (run row17503Orientation.signs 19 0xa28582a0a28582a0a28582a0a28584a082a0918454a14081a25184a053a851a884a1a381a041) = box17503_13_gram1313_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28584a082a0918454a14081a25184a053a851a884a1a381a041 box17503_13_gram1313_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28584a082a0918454a1 box17503_13_gram1313_run8_eq (box17503_13_gram1313_run16_eq))

private def box17503_13_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1313_run16 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram1313_left : Option (Grid 11) := box17503_13_gram1313_leftRows.map Grid.ofRows
private theorem box17503_13_gram1313_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1313_run16 0 0 1 8 (140125040652363) false = box17503_13_gram1313_left := by decide +kernel

private def box17503_13_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1313_run16 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram1313_right : Option (Grid 11) := box17503_13_gram1313_rightRows.map Grid.ofRows
private theorem box17503_13_gram1313_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1313_run16 0 0 1 8 (140125040652363) true = box17503_13_gram1313_right := by decide +kernel

private def box17503_13_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1313_left.bind (run row17503Orientation.signs 8 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285918487a384a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1314_run0 : Option (Grid 11) := box17503_13_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1314_run0_eq : (box17503_13_gram1313_left.bind (run row17503Orientation.signs 8 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285918487a384a1a381a0814081803182a0)) = box17503_13_gram1314_run0 := by decide +kernel

private def box17503_13_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1314_run0.bind (run row17503Orientation.signs 8 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285))).map Grid.toRows)
private def box17503_13_gram1314_run8 : Option (Grid 11) := box17503_13_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1314_run8_eq : (box17503_13_gram1314_run0.bind (run row17503Orientation.signs 8 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285)) = box17503_13_gram1314_run8 := by decide +kernel

private def box17503_13_gram1314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1314_run8.bind (run row17503Orientation.signs 8 0x927692859543958254a192a172a1a9819781))).map Grid.toRows)
private def box17503_13_gram1314_run16 : Option (Grid 11) := box17503_13_gram1314_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1314_run16_eq : (box17503_13_gram1314_run8.bind (run row17503Orientation.signs 8 0x927692859543958254a192a172a1a9819781)) = box17503_13_gram1314_run16 := by decide +kernel

private def box17503_13_gram1314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1314_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram1314_run24 : Option (Grid 11) := box17503_13_gram1314_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1314_run24_eq : (box17503_13_gram1314_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram1314_run24 := by decide +kernel

private theorem box17503_13_gram1314_run : box17503_13_gram1313_left.bind (run row17503Orientation.signs 25 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285918487a384a1a381a0814081803182a0) = box17503_13_gram1314_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285918487a384a1a381a0814081803182a0 box17503_13_gram1314_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285 box17503_13_gram1314_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927692859543958254a192a172a1a9819781 box17503_13_gram1314_run16_eq (box17503_13_gram1314_run24_eq)))

def box17503_13_gram1314 : Tree 11 := .close 25 0x927692859543958254a192a172a1a98197819381438184a082a021a053a851a8a285918487a384a1a381a0814081803182a0
private theorem box17503_13_gram1314_checked : box17503_13_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1313_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1314_run (by decide +kernel)

private def box17503_13_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1313_right.bind (run row17503Orientation.signs 8 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184954384a193814381a0814081803182a0))).map Grid.toRows)
private def box17503_13_gram1315_run0 : Option (Grid 11) := box17503_13_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1315_run0_eq : (box17503_13_gram1313_right.bind (run row17503Orientation.signs 8 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184954384a193814381a0814081803182a0)) = box17503_13_gram1315_run0 := by decide +kernel

private def box17503_13_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1315_run0.bind (run row17503Orientation.signs 8 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184))).map Grid.toRows)
private def box17503_13_gram1315_run8 : Option (Grid 11) := box17503_13_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1315_run8_eq : (box17503_13_gram1315_run0.bind (run row17503Orientation.signs 8 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184)) = box17503_13_gram1315_run8 := by decide +kernel

private def box17503_13_gram1315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1315_run8.bind (run row17503Orientation.signs 6 0x43104098809490a2905292a1))).map Grid.toRows)
private def box17503_13_gram1315_run16 : Option (Grid 11) := box17503_13_gram1315_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1315_run16_eq : (box17503_13_gram1315_run8.bind (run row17503Orientation.signs 6 0x43104098809490a2905292a1)) = box17503_13_gram1315_run16 := by decide +kernel

private theorem box17503_13_gram1315_run : box17503_13_gram1313_right.bind (run row17503Orientation.signs 22 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184954384a193814381a0814081803182a0) = box17503_13_gram1315_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184954384a193814381a0814081803182a0 box17503_13_gram1315_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184 box17503_13_gram1315_run8_eq (box17503_13_gram1315_run16_eq))

def box17503_13_gram1315 : Tree 11 := .close 22 0x43104098809490a2905292a1a9814381408184a021a050a8a2859184954384a193814381a0814081803182a0
private theorem box17503_13_gram1315_checked : box17503_13_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1313_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1315_run (by decide +kernel)

def box17503_13_gram1313 : Tree 11 := .split 19 0xa28582a0a28582a0a28582a0a28584a082a0918454a14081a25184a053a851a884a1a381a041 1 8 (140125040652363) box17503_13_gram1314 box17503_13_gram1315
private theorem box17503_13_gram1313_checked : box17503_13_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1311_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1313_run box17503_13_gram1313_left_eq box17503_13_gram1313_right_eq box17503_13_gram1314_checked box17503_13_gram1315_checked

def box17503_13_gram1311 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1312 box17503_13_gram1313
private theorem box17503_13_gram1311_checked : box17503_13_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1310_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1311_run box17503_13_gram1311_left_eq box17503_13_gram1311_right_eq box17503_13_gram1312_checked box17503_13_gram1313_checked

private def box17503_13_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1310_right.bind (run row17503Orientation.signs 8 0x408184a04081904184a075a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1316_run0 : Option (Grid 11) := box17503_13_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1316_run0_eq : (box17503_13_gram1310_right.bind (run row17503Orientation.signs 8 0x408184a04081904184a075a851a8918487a384a1a381a081)) = box17503_13_gram1316_run0 := by decide +kernel

private def box17503_13_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1316_run0.bind (run row17503Orientation.signs 4 0x408184a040819041))).map Grid.toRows)
private def box17503_13_gram1316_run8 : Option (Grid 11) := box17503_13_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1316_run8_eq : (box17503_13_gram1316_run0.bind (run row17503Orientation.signs 4 0x408184a040819041)) = box17503_13_gram1316_run8 := by decide +kernel

private theorem box17503_13_gram1316_run : box17503_13_gram1310_right.bind (run row17503Orientation.signs 12 0x408184a04081904184a075a851a8918487a384a1a381a081) = box17503_13_gram1316_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x408184a04081904184a075a851a8918487a384a1a381a081 box17503_13_gram1316_run0_eq (box17503_13_gram1316_run8_eq)

private def box17503_13_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1316_run8 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1316_left : Option (Grid 11) := box17503_13_gram1316_leftRows.map Grid.ofRows
private theorem box17503_13_gram1316_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1316_run8 0 0 1 10 (113591201807175) false = box17503_13_gram1316_left := by decide +kernel

private def box17503_13_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1316_run8 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1316_right : Option (Grid 11) := box17503_13_gram1316_rightRows.map Grid.ofRows
private theorem box17503_13_gram1316_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1316_run8 0 0 1 10 (113591201807175) true = box17503_13_gram1316_right := by decide +kernel

private def box17503_13_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1316_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a071a8a08787a5918475a184a1a081a251))).map Grid.toRows)
private def box17503_13_gram1317_run0 : Option (Grid 11) := box17503_13_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1317_run0_eq : (box17503_13_gram1316_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a071a8a08787a5918475a184a1a081a251)) = box17503_13_gram1317_run0 := by decide +kernel

private def box17503_13_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1317_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a0))).map Grid.toRows)
private def box17503_13_gram1317_run8 : Option (Grid 11) := box17503_13_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1317_run8_eq : (box17503_13_gram1317_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a0)) = box17503_13_gram1317_run8 := by decide +kernel

private def box17503_13_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1317_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a050a8a0879276a2857285))).map Grid.toRows)
private def box17503_13_gram1317_run16 : Option (Grid 11) := box17503_13_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1317_run16_eq : (box17503_13_gram1317_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a050a8a0879276a2857285)) = box17503_13_gram1317_run16 := by decide +kernel

private def box17503_13_gram1317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1317_run16.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_13_gram1317_run24 : Option (Grid 11) := box17503_13_gram1317_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1317_run24_eq : (box17503_13_gram1317_run16.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_13_gram1317_run24 := by decide +kernel

private theorem box17503_13_gram1317_run : box17503_13_gram1316_left.bind (run row17503Orientation.signs 26 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a071a8a08787a5918475a184a1a081a251) = box17503_13_gram1317_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a071a8a08787a5918475a184a1a081a251 box17503_13_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a0 box17503_13_gram1317_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a1a92121a050a8a0879276a2857285 box17503_13_gram1317_run16_eq (box17503_13_gram1317_run24_eq)))

def box17503_13_gram1317 : Tree 11 := .close 26 0x905295a192a1a92121a050a8a0879276a28572859184908487a140a1a981978184a082a071a8a08787a5918475a184a1a081a251
private theorem box17503_13_gram1317_checked : box17503_13_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1316_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1317_run (by decide +kernel)

private def box17503_13_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1316_right.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a082a051a887a384a154a1a381a251a041))).map Grid.toRows)
private def box17503_13_gram1318_run0 : Option (Grid 11) := box17503_13_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1318_run0_eq : (box17503_13_gram1316_right.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a082a051a887a384a154a1a381a251a041)) = box17503_13_gram1318_run0 := by decide +kernel

private def box17503_13_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1318_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a0))).map Grid.toRows)
private def box17503_13_gram1318_run8 : Option (Grid 11) := box17503_13_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1318_run8_eq : (box17503_13_gram1318_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a0)) = box17503_13_gram1318_run8 := by decide +kernel

private def box17503_13_gram1318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1318_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8))).map Grid.toRows)
private def box17503_13_gram1318_run16 : Option (Grid 11) := box17503_13_gram1318_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1318_run16_eq : (box17503_13_gram1318_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8)) = box17503_13_gram1318_run16 := by decide +kernel

private def box17503_13_gram1318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1318_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a1))).map Grid.toRows)
private def box17503_13_gram1318_run24 : Option (Grid 11) := box17503_13_gram1318_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1318_run24_eq : (box17503_13_gram1318_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a1)) = box17503_13_gram1318_run24 := by decide +kernel

private def box17503_13_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1318_run24.bind (run row17503Orientation.signs 6 0x927697a4976292a1a981a921))).map Grid.toRows)
private def box17503_13_gram1318_run32 : Option (Grid 11) := box17503_13_gram1318_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1318_run32_eq : (box17503_13_gram1318_run24.bind (run row17503Orientation.signs 6 0x927697a4976292a1a981a921)) = box17503_13_gram1318_run32 := by decide +kernel

private theorem box17503_13_gram1318_run : box17503_13_gram1316_right.bind (run row17503Orientation.signs 38 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a082a051a887a384a154a1a381a251a041) = box17503_13_gram1318_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a082a051a887a384a154a1a381a251a041 box17503_13_gram1318_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a0 box17503_13_gram1318_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8 box17503_13_gram1318_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a1 box17503_13_gram1318_run24_eq (box17503_13_gram1318_run32_eq))))

def box17503_13_gram1318 : Tree 11 := .close 38 0x927697a4976292a1a981a92121a021a9a0879276a2857285918475a174a1a9819781745184a082a075a870a8a087a28591847183708387a1408184a082a051a887a384a154a1a381a251a041
private theorem box17503_13_gram1318_checked : box17503_13_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1316_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1318_run (by decide +kernel)

def box17503_13_gram1316 : Tree 11 := .split 12 0x408184a04081904184a075a851a8918487a384a1a381a081 1 10 (113591201807175) box17503_13_gram1317 box17503_13_gram1318
private theorem box17503_13_gram1316_checked : box17503_13_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1310_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1316_run box17503_13_gram1316_left_eq box17503_13_gram1316_right_eq box17503_13_gram1317_checked box17503_13_gram1318_checked

def box17503_13_gram1310 : Tree 11 := .split 8 0x5183a081408153a8a08384a1a3818031 8 10 (-64079977208828) box17503_13_gram1311 box17503_13_gram1316
private theorem box17503_13_gram1310_checked : box17503_13_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1304_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1310_run box17503_13_gram1310_left_eq box17503_13_gram1310_right_eq box17503_13_gram1311_checked box17503_13_gram1316_checked

def box17503_13_gram1304 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram1305 box17503_13_gram1310
private theorem box17503_13_gram1304_checked : box17503_13_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1286_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1304_run box17503_13_gram1304_left_eq box17503_13_gram1304_right_eq box17503_13_gram1305_checked box17503_13_gram1310_checked

def box17503_13_gram1286 : Tree 11 := .split 0 0x0 8 10 (-76457783358415) box17503_13_gram1287 box17503_13_gram1304
theorem box17503_13_gram1286_checked : box17503_13_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1285_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1286_run box17503_13_gram1286_left_eq box17503_13_gram1286_right_eq box17503_13_gram1287_checked box17503_13_gram1304_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
