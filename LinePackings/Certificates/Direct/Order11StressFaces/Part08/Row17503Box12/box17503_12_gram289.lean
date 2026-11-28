module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram289_run : box17503_12_gram288_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram288_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram288_left

private def box17503_12_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram288_left 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram289_left : Option (Grid 11) := box17503_12_gram289_leftRows.map Grid.ofRows
private theorem box17503_12_gram289_left_eq : splitChild? row17503Orientation.signs box17503_12_gram288_left 0 0 1 10 (75534551577465) false = box17503_12_gram289_left := by decide +kernel

private def box17503_12_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram288_left 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram289_right : Option (Grid 11) := box17503_12_gram289_rightRows.map Grid.ofRows
private theorem box17503_12_gram289_right_eq : splitChild? row17503Orientation.signs box17503_12_gram288_left 0 0 1 10 (75534551577465) true = box17503_12_gram289_right := by decide +kernel

private def box17503_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram289_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_12_gram290_run0 : Option (Grid 11) := box17503_12_gram290_run0Rows.map Grid.ofRows
private theorem box17503_12_gram290_run0_eq : (box17503_12_gram289_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_12_gram290_run0 := by decide +kernel

private theorem box17503_12_gram290_run : box17503_12_gram289_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_12_gram290_run0 :=
  box17503_12_gram290_run0_eq

private def box17503_12_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram290_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram290_left : Option (Grid 11) := box17503_12_gram290_leftRows.map Grid.ofRows
private theorem box17503_12_gram290_left_eq : splitChild? row17503Orientation.signs box17503_12_gram290_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram290_left := by decide +kernel

private def box17503_12_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram290_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram290_right : Option (Grid 11) := box17503_12_gram290_rightRows.map Grid.ofRows
private theorem box17503_12_gram290_right_eq : splitChild? row17503Orientation.signs box17503_12_gram290_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram290_right := by decide +kernel

private def box17503_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram290_left.bind (run row17503Orientation.signs 3 0x75a853a882a5))).map Grid.toRows)
private def box17503_12_gram291_run0 : Option (Grid 11) := box17503_12_gram291_run0Rows.map Grid.ofRows
private theorem box17503_12_gram291_run0_eq : (box17503_12_gram290_left.bind (run row17503Orientation.signs 3 0x75a853a882a5)) = box17503_12_gram291_run0 := by decide +kernel

private theorem box17503_12_gram291_run : box17503_12_gram290_left.bind (run row17503Orientation.signs 3 0x75a853a882a5) = box17503_12_gram291_run0 :=
  box17503_12_gram291_run0_eq

private def box17503_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram291_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram291_left : Option (Grid 11) := box17503_12_gram291_leftRows.map Grid.ofRows
private theorem box17503_12_gram291_left_eq : splitChild? row17503Orientation.signs box17503_12_gram291_run0 0 0 1 8 (127412003606019) false = box17503_12_gram291_left := by decide +kernel

private def box17503_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram291_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram291_right : Option (Grid 11) := box17503_12_gram291_rightRows.map Grid.ofRows
private theorem box17503_12_gram291_right_eq : splitChild? row17503Orientation.signs box17503_12_gram291_run0 0 0 1 8 (127412003606019) true = box17503_12_gram291_right := by decide +kernel

private def box17503_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram291_left.bind (run row17503Orientation.signs 6 0x51a85183a081408187318031))).map Grid.toRows)
private def box17503_12_gram292_run0 : Option (Grid 11) := box17503_12_gram292_run0Rows.map Grid.ofRows
private theorem box17503_12_gram292_run0_eq : (box17503_12_gram291_left.bind (run row17503Orientation.signs 6 0x51a85183a081408187318031)) = box17503_12_gram292_run0 := by decide +kernel

private theorem box17503_12_gram292_run : box17503_12_gram291_left.bind (run row17503Orientation.signs 6 0x51a85183a081408187318031) = box17503_12_gram292_run0 :=
  box17503_12_gram292_run0_eq

private def box17503_12_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram292_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram292_left : Option (Grid 11) := box17503_12_gram292_leftRows.map Grid.ofRows
private theorem box17503_12_gram292_left_eq : splitChild? row17503Orientation.signs box17503_12_gram292_run0 0 0 1 10 (63107408756382) false = box17503_12_gram292_left := by decide +kernel

private def box17503_12_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram292_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram292_right : Option (Grid 11) := box17503_12_gram292_rightRows.map Grid.ofRows
private theorem box17503_12_gram292_right_eq : splitChild? row17503Orientation.signs box17503_12_gram292_run0 0 0 1 10 (63107408756382) true = box17503_12_gram292_right := by decide +kernel

private def box17503_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram292_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a28591847083817387a175a184a182a1a251))).map Grid.toRows)
private def box17503_12_gram293_run0 : Option (Grid 11) := box17503_12_gram293_run0Rows.map Grid.ofRows
private theorem box17503_12_gram293_run0_eq : (box17503_12_gram292_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a28591847083817387a175a184a182a1a251)) = box17503_12_gram293_run0 := by decide +kernel

private def box17503_12_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram293_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a285))).map Grid.toRows)
private def box17503_12_gram293_run8 : Option (Grid 11) := box17503_12_gram293_run8Rows.map Grid.ofRows
private theorem box17503_12_gram293_run8_eq : (box17503_12_gram293_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a087a285)) = box17503_12_gram293_run8 := by decide +kernel

private def box17503_12_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram293_run8.bind (run row17503Orientation.signs 4 0x7296728575a192a1))).map Grid.toRows)
private def box17503_12_gram293_run16 : Option (Grid 11) := box17503_12_gram293_run16Rows.map Grid.ofRows
private theorem box17503_12_gram293_run16_eq : (box17503_12_gram293_run8.bind (run row17503Orientation.signs 4 0x7296728575a192a1)) = box17503_12_gram293_run16 := by decide +kernel

private theorem box17503_12_gram293_run : box17503_12_gram292_left.bind (run row17503Orientation.signs 20 0x7296728575a192a19781a25182a021a0a9805187a087a28591847083817387a175a184a182a1a251) = box17503_12_gram293_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x7296728575a192a19781a25182a021a0a9805187a087a28591847083817387a175a184a182a1a251 box17503_12_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x7296728575a192a19781a25182a021a0a9805187a087a285 box17503_12_gram293_run8_eq (box17503_12_gram293_run16_eq))

def box17503_12_gram293 : Tree 11 := .close 20 0x7296728575a192a19781a25182a021a0a9805187a087a28591847083817387a175a184a182a1a251
private theorem box17503_12_gram293_checked : box17503_12_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram292_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram293_run (by decide +kernel)

private def box17503_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram292_right.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a9805187a08791847183708387a175a184a1))).map Grid.toRows)
private def box17503_12_gram294_run0 : Option (Grid 11) := box17503_12_gram294_run0Rows.map Grid.ofRows
private theorem box17503_12_gram294_run0_eq : (box17503_12_gram292_right.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a9805187a08791847183708387a175a184a1)) = box17503_12_gram294_run0 := by decide +kernel

private def box17503_12_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram294_run0.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a980))).map Grid.toRows)
private def box17503_12_gram294_run8 : Option (Grid 11) := box17503_12_gram294_run8Rows.map Grid.ofRows
private theorem box17503_12_gram294_run8_eq : (box17503_12_gram294_run0.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a980)) = box17503_12_gram294_run8 := by decide +kernel

private def box17503_12_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram294_run8.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a28572859184))).map Grid.toRows)
private def box17503_12_gram294_run16 : Option (Grid 11) := box17503_12_gram294_run16Rows.map Grid.ofRows
private theorem box17503_12_gram294_run16_eq : (box17503_12_gram294_run8.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a28572859184)) = box17503_12_gram294_run16 := by decide +kernel

private def box17503_12_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram294_run16.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0))).map Grid.toRows)
private def box17503_12_gram294_run24 : Option (Grid 11) := box17503_12_gram294_run24Rows.map Grid.ofRows
private theorem box17503_12_gram294_run24_eq : (box17503_12_gram294_run16.bind (run row17503Orientation.signs 8 0xa194918491a2a94292a142a1a92184a042a021a0)) = box17503_12_gram294_run24 := by decide +kernel

private def box17503_12_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram294_run24.bind (run row17503Orientation.signs 2 0xa1949184))).map Grid.toRows)
private def box17503_12_gram294_run32 : Option (Grid 11) := box17503_12_gram294_run32Rows.map Grid.ofRows
private theorem box17503_12_gram294_run32_eq : (box17503_12_gram294_run24.bind (run row17503Orientation.signs 2 0xa1949184)) = box17503_12_gram294_run32 := by decide +kernel

private theorem box17503_12_gram294_run : box17503_12_gram292_right.bind (run row17503Orientation.signs 34 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a9805187a08791847183708387a175a184a1) = box17503_12_gram294_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a9805187a08791847183708387a175a184a1 box17503_12_gram294_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a980 box17503_12_gram294_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a28572859184 box17503_12_gram294_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa194918491a2a94292a142a1a92184a042a021a0 box17503_12_gram294_run24_eq (box17503_12_gram294_run32_eq))))

def box17503_12_gram294 : Tree 11 := .close 34 0xa194918491a2a94292a142a1a92184a042a021a0a98021a94298a0879276a2857285918475a182a19781a2518731703184a0a9805187a08791847183708387a175a184a1
private theorem box17503_12_gram294_checked : box17503_12_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram292_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram294_run (by decide +kernel)

def box17503_12_gram292 : Tree 11 := .split 6 0x51a85183a081408187318031 1 10 (63107408756382) box17503_12_gram293 box17503_12_gram294
private theorem box17503_12_gram292_checked : box17503_12_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram291_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram292_run box17503_12_gram292_left_eq box17503_12_gram292_right_eq box17503_12_gram293_checked box17503_12_gram294_checked

private def box17503_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram291_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram295_run0 : Option (Grid 11) := box17503_12_gram295_run0Rows.map Grid.ofRows
private theorem box17503_12_gram295_run0_eq : (box17503_12_gram291_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram295_run0 := by decide +kernel

private theorem box17503_12_gram295_run : box17503_12_gram291_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram295_run0 :=
  box17503_12_gram295_run0_eq

private def box17503_12_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram295_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram295_left : Option (Grid 11) := box17503_12_gram295_leftRows.map Grid.ofRows
private theorem box17503_12_gram295_left_eq : splitChild? row17503Orientation.signs box17503_12_gram295_run0 0 0 1 10 (63107408756382) false = box17503_12_gram295_left := by decide +kernel

private def box17503_12_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram295_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram295_right : Option (Grid 11) := box17503_12_gram295_rightRows.map Grid.ofRows
private theorem box17503_12_gram295_right_eq : splitChild? row17503Orientation.signs box17503_12_gram295_run0 0 0 1 10 (63107408756382) true = box17503_12_gram295_right := by decide +kernel

private def box17503_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram295_left.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram296_run0 : Option (Grid 11) := box17503_12_gram296_run0Rows.map Grid.ofRows
private theorem box17503_12_gram296_run0_eq : (box17503_12_gram295_left.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081)) = box17503_12_gram296_run0 := by decide +kernel

private def box17503_12_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram296_run0.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a1))).map Grid.toRows)
private def box17503_12_gram296_run8 : Option (Grid 11) := box17503_12_gram296_run8Rows.map Grid.ofRows
private theorem box17503_12_gram296_run8_eq : (box17503_12_gram296_run0.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a1)) = box17503_12_gram296_run8 := by decide +kernel

private def box17503_12_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram296_run8.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1))).map Grid.toRows)
private def box17503_12_gram296_run16 : Option (Grid 11) := box17503_12_gram296_run16Rows.map Grid.ofRows
private theorem box17503_12_gram296_run16_eq : (box17503_12_gram296_run8.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1)) = box17503_12_gram296_run16 := by decide +kernel

private def box17503_12_gram296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram296_run16.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0))).map Grid.toRows)
private def box17503_12_gram296_run24 : Option (Grid 11) := box17503_12_gram296_run24Rows.map Grid.ofRows
private theorem box17503_12_gram296_run24_eq : (box17503_12_gram296_run16.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0)) = box17503_12_gram296_run24 := by decide +kernel

private def box17503_12_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram296_run24.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a0))).map Grid.toRows)
private def box17503_12_gram296_run32 : Option (Grid 11) := box17503_12_gram296_run32Rows.map Grid.ofRows
private theorem box17503_12_gram296_run32_eq : (box17503_12_gram296_run24.bind (run row17503Orientation.signs 8 0x21a02180821021a99276a2857285a94242a1425182a0)) = box17503_12_gram296_run32 := by decide +kernel

private def box17503_12_gram296_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram296_run32.bind (run row17503Orientation.signs 3 0x21a021808210))).map Grid.toRows)
private def box17503_12_gram296_run40 : Option (Grid 11) := box17503_12_gram296_run40Rows.map Grid.ofRows
private theorem box17503_12_gram296_run40_eq : (box17503_12_gram296_run32.bind (run row17503Orientation.signs 3 0x21a021808210)) = box17503_12_gram296_run40 := by decide +kernel

private theorem box17503_12_gram296_run : box17503_12_gram295_left.bind (run row17503Orientation.signs 43 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081) = box17503_12_gram296_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081 box17503_12_gram296_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a1 box17503_12_gram296_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1 box17503_12_gram296_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0 box17503_12_gram296_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21a02180821021a99276a2857285a94242a1425182a0 box17503_12_gram296_run32_eq (box17503_12_gram296_run40_eq)))))

def box17503_12_gram296 : Tree 11 := .close 43 0x21a02180821021a99276a2857285a94242a1425182a021a0a98042989276a2857285905282a0927650a275a154a1a2517251518775a1978151a85187a0877183708387a175a151a051a850a8918487a384a1a381a081
private theorem box17503_12_gram296_checked : box17503_12_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram295_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram296_run (by decide +kernel)

private def box17503_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram295_right.bind (run row17503Orientation.signs 4 0x51a050a8a081a371))).map Grid.toRows)
private def box17503_12_gram297_run0 : Option (Grid 11) := box17503_12_gram297_run0Rows.map Grid.ofRows
private theorem box17503_12_gram297_run0_eq : (box17503_12_gram295_right.bind (run row17503Orientation.signs 4 0x51a050a8a081a371)) = box17503_12_gram297_run0 := by decide +kernel

private theorem box17503_12_gram297_run : box17503_12_gram295_right.bind (run row17503Orientation.signs 4 0x51a050a8a081a371) = box17503_12_gram297_run0 :=
  box17503_12_gram297_run0_eq

private def box17503_12_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram297_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram297_left : Option (Grid 11) := box17503_12_gram297_leftRows.map Grid.ofRows
private theorem box17503_12_gram297_left_eq : splitChild? row17503Orientation.signs box17503_12_gram297_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram297_left := by decide +kernel

private def box17503_12_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram297_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram297_right : Option (Grid 11) := box17503_12_gram297_rightRows.map Grid.ofRows
private theorem box17503_12_gram297_right_eq : splitChild? row17503Orientation.signs box17503_12_gram297_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram297_right := by decide +kernel

private def box17503_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram297_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a8a28597a182a0a980a251904151a8518782a5918487a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram298_run0 : Option (Grid 11) := box17503_12_gram298_run0Rows.map Grid.ofRows
private theorem box17503_12_gram298_run0_eq : (box17503_12_gram297_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a8a28597a182a0a980a251904151a8518782a5918487a184a1a381a081)) = box17503_12_gram298_run0 := by decide +kernel

private def box17503_12_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram298_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a8a28597a182a0a980a2519041))).map Grid.toRows)
private def box17503_12_gram298_run8 : Option (Grid 11) := box17503_12_gram298_run8Rows.map Grid.ofRows
private theorem box17503_12_gram298_run8_eq : (box17503_12_gram298_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a02180213032a8a28597a182a0a980a2519041)) = box17503_12_gram298_run8 := by decide +kernel

private def box17503_12_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram298_run8.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a02180))).map Grid.toRows)
private def box17503_12_gram298_run16 : Option (Grid 11) := box17503_12_gram298_run16Rows.map Grid.ofRows
private theorem box17503_12_gram298_run16_eq : (box17503_12_gram298_run8.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a02180)) = box17503_12_gram298_run16 := by decide +kernel

private theorem box17503_12_gram298_run : box17503_12_gram297_left.bind (run row17503Orientation.signs 22 0x21a77296a28592a182a02180213032a8a28597a182a0a980a251904151a8518782a5918487a184a1a381a081) = box17503_12_gram298_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a182a02180213032a8a28597a182a0a980a251904151a8518782a5918487a184a1a381a081 box17503_12_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182a02180213032a8a28597a182a0a980a2519041 box17503_12_gram298_run8_eq (box17503_12_gram298_run16_eq))

def box17503_12_gram298 : Tree 11 := .close 22 0x21a77296a28592a182a02180213032a8a28597a182a0a980a251904151a8518782a5918487a184a1a381a081
private theorem box17503_12_gram298_checked : box17503_12_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram297_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram298_run (by decide +kernel)

private def box17503_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram297_right.bind (run row17503Orientation.signs 8 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a197814381a25151a8a984918487a184a1a081))).map Grid.toRows)
private def box17503_12_gram299_run0 : Option (Grid 11) := box17503_12_gram299_run0Rows.map Grid.ofRows
private theorem box17503_12_gram299_run0_eq : (box17503_12_gram297_right.bind (run row17503Orientation.signs 8 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a197814381a25151a8a984918487a184a1a081)) = box17503_12_gram299_run0 := by decide +kernel

private def box17503_12_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram299_run0.bind (run row17503Orientation.signs 8 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a19781))).map Grid.toRows)
private def box17503_12_gram299_run8 : Option (Grid 11) := box17503_12_gram299_run8Rows.map Grid.ofRows
private theorem box17503_12_gram299_run8_eq : (box17503_12_gram299_run0.bind (run row17503Orientation.signs 8 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a19781)) = box17503_12_gram299_run8 := by decide +kernel

private def box17503_12_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram299_run8.bind (run row17503Orientation.signs 8 0x9142913242a121a0321021a942989276))).map Grid.toRows)
private def box17503_12_gram299_run16 : Option (Grid 11) := box17503_12_gram299_run16Rows.map Grid.ofRows
private theorem box17503_12_gram299_run16_eq : (box17503_12_gram299_run8.bind (run row17503Orientation.signs 8 0x9142913242a121a0321021a942989276)) = box17503_12_gram299_run16 := by decide +kernel

private theorem box17503_12_gram299_run : box17503_12_gram297_right.bind (run row17503Orientation.signs 24 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a197814381a25151a8a984918487a184a1a081) = box17503_12_gram299_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a197814381a25151a8a984918487a184a1a081 box17503_12_gram299_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a19781 box17503_12_gram299_run8_eq (box17503_12_gram299_run16_eq))

def box17503_12_gram299 : Tree 11 := .close 24 0x9142913242a121a0321021a94298927642a5a285728582a0938475a154a197814381a25151a8a984918487a184a1a081
private theorem box17503_12_gram299_checked : box17503_12_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram297_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram299_run (by decide +kernel)

def box17503_12_gram297 : Tree 11 := .split 4 0x51a050a8a081a371 8 10 (-137670265682879) box17503_12_gram298 box17503_12_gram299
private theorem box17503_12_gram297_checked : box17503_12_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram295_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram297_run box17503_12_gram297_left_eq box17503_12_gram297_right_eq box17503_12_gram298_checked box17503_12_gram299_checked

def box17503_12_gram295 : Tree 11 := .split 1 0x8031 1 10 (63107408756382) box17503_12_gram296 box17503_12_gram297
private theorem box17503_12_gram295_checked : box17503_12_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram291_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram295_run box17503_12_gram295_left_eq box17503_12_gram295_right_eq box17503_12_gram296_checked box17503_12_gram297_checked

def box17503_12_gram291 : Tree 11 := .split 3 0x75a853a882a5 1 8 (127412003606019) box17503_12_gram292 box17503_12_gram295
private theorem box17503_12_gram291_checked : box17503_12_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram290_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram291_run box17503_12_gram291_left_eq box17503_12_gram291_right_eq box17503_12_gram292_checked box17503_12_gram295_checked

private theorem box17503_12_gram300_run : box17503_12_gram290_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram290_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram290_right

private def box17503_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram290_right 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram300_left : Option (Grid 11) := box17503_12_gram300_leftRows.map Grid.ofRows
private theorem box17503_12_gram300_left_eq : splitChild? row17503Orientation.signs box17503_12_gram290_right 0 0 1 8 (127412003606019) false = box17503_12_gram300_left := by decide +kernel

private def box17503_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram290_right 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram300_right : Option (Grid 11) := box17503_12_gram300_rightRows.map Grid.ofRows
private theorem box17503_12_gram300_right_eq : splitChild? row17503Orientation.signs box17503_12_gram290_right 0 0 1 8 (127412003606019) true = box17503_12_gram300_right := by decide +kernel

private def box17503_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram300_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_12_gram301_run0 : Option (Grid 11) := box17503_12_gram301_run0Rows.map Grid.ofRows
private theorem box17503_12_gram301_run0_eq : (box17503_12_gram300_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_12_gram301_run0 := by decide +kernel

private theorem box17503_12_gram301_run : box17503_12_gram300_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_12_gram301_run0 :=
  box17503_12_gram301_run0_eq

def box17503_12_gram301 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_12_gram301_checked : box17503_12_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram300_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram301_run (by decide +kernel)

private def box17503_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram300_right.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251904151a8518375a853a8a381a0818031))).map Grid.toRows)
private def box17503_12_gram302_run0 : Option (Grid 11) := box17503_12_gram302_run0Rows.map Grid.ofRows
private theorem box17503_12_gram302_run0_eq : (box17503_12_gram300_right.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251904151a8518375a853a8a381a0818031)) = box17503_12_gram302_run0 := by decide +kernel

private def box17503_12_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram302_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251))).map Grid.toRows)
private def box17503_12_gram302_run8 : Option (Grid 11) := box17503_12_gram302_run8Rows.map Grid.ofRows
private theorem box17503_12_gram302_run8_eq : (box17503_12_gram302_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251)) = box17503_12_gram302_run8 := by decide +kernel

private def box17503_12_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram302_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183))).map Grid.toRows)
private def box17503_12_gram302_run16 : Option (Grid 11) := box17503_12_gram302_run16Rows.map Grid.ofRows
private theorem box17503_12_gram302_run16_eq : (box17503_12_gram302_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183)) = box17503_12_gram302_run16 := by decide +kernel

private def box17503_12_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram302_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285))).map Grid.toRows)
private def box17503_12_gram302_run24 : Option (Grid 11) := box17503_12_gram302_run24Rows.map Grid.ofRows
private theorem box17503_12_gram302_run24_eq : (box17503_12_gram302_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a92121a0a9809276a285)) = box17503_12_gram302_run24 := by decide +kernel

private theorem box17503_12_gram302_run : box17503_12_gram300_right.bind (run row17503Orientation.signs 32 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251904151a8518375a853a8a381a0818031) = box17503_12_gram302_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251904151a8518375a853a8a381a0818031 box17503_12_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251 box17503_12_gram302_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183 box17503_12_gram302_run16_eq (box17503_12_gram302_run24_eq)))

def box17503_12_gram302 : Tree 11 := .close 32 0x91a491a2a251a92121a0a9809276a285728575a1978182a05187a087a2857183708387a182a187a5a28575a182a1a251904151a8518375a853a8a381a0818031
private theorem box17503_12_gram302_checked : box17503_12_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram300_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram302_run (by decide +kernel)

def box17503_12_gram300 : Tree 11 := .split 0 0x0 1 8 (127412003606019) box17503_12_gram301 box17503_12_gram302
private theorem box17503_12_gram300_checked : box17503_12_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram290_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram300_run box17503_12_gram300_left_eq box17503_12_gram300_right_eq box17503_12_gram301_checked box17503_12_gram302_checked

def box17503_12_gram290 : Tree 11 := .split 3 0xa041408184a1 8 10 (-125243122861796) box17503_12_gram291 box17503_12_gram300
private theorem box17503_12_gram290_checked : box17503_12_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram289_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram290_run box17503_12_gram290_left_eq box17503_12_gram290_right_eq box17503_12_gram291_checked box17503_12_gram300_checked

private theorem box17503_12_gram303_run : box17503_12_gram289_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram289_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram289_right

private def box17503_12_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram289_right 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram303_left : Option (Grid 11) := box17503_12_gram303_leftRows.map Grid.ofRows
private theorem box17503_12_gram303_left_eq : splitChild? row17503Orientation.signs box17503_12_gram289_right 0 0 8 10 (-125243122861796) false = box17503_12_gram303_left := by decide +kernel

private def box17503_12_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram289_right 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram303_right : Option (Grid 11) := box17503_12_gram303_rightRows.map Grid.ofRows
private theorem box17503_12_gram303_right_eq : splitChild? row17503Orientation.signs box17503_12_gram289_right 0 0 8 10 (-125243122861796) true = box17503_12_gram303_right := by decide +kernel

private def box17503_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram303_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_12_gram304_run0 : Option (Grid 11) := box17503_12_gram304_run0Rows.map Grid.ofRows
private theorem box17503_12_gram304_run0_eq : (box17503_12_gram303_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_12_gram304_run0 := by decide +kernel

private theorem box17503_12_gram304_run : box17503_12_gram303_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_12_gram304_run0 :=
  box17503_12_gram304_run0_eq

private def box17503_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram304_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram304_left : Option (Grid 11) := box17503_12_gram304_leftRows.map Grid.ofRows
private theorem box17503_12_gram304_left_eq : splitChild? row17503Orientation.signs box17503_12_gram304_run0 0 0 1 8 (127412003606019) false = box17503_12_gram304_left := by decide +kernel

private def box17503_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram304_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram304_right : Option (Grid 11) := box17503_12_gram304_rightRows.map Grid.ofRows
private theorem box17503_12_gram304_right_eq : splitChild? row17503Orientation.signs box17503_12_gram304_run0 0 0 1 8 (127412003606019) true = box17503_12_gram304_right := by decide +kernel

private def box17503_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram304_left.bind (run row17503Orientation.signs 6 0x5183a04175a853a840818031))).map Grid.toRows)
private def box17503_12_gram305_run0 : Option (Grid 11) := box17503_12_gram305_run0Rows.map Grid.ofRows
private theorem box17503_12_gram305_run0_eq : (box17503_12_gram304_left.bind (run row17503Orientation.signs 6 0x5183a04175a853a840818031)) = box17503_12_gram305_run0 := by decide +kernel

private theorem box17503_12_gram305_run : box17503_12_gram304_left.bind (run row17503Orientation.signs 6 0x5183a04175a853a840818031) = box17503_12_gram305_run0 :=
  box17503_12_gram305_run0_eq

private def box17503_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram305_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram305_left : Option (Grid 11) := box17503_12_gram305_leftRows.map Grid.ofRows
private theorem box17503_12_gram305_left_eq : splitChild? row17503Orientation.signs box17503_12_gram305_run0 0 0 1 10 (87961694398547) false = box17503_12_gram305_left := by decide +kernel

private def box17503_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram305_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram305_right : Option (Grid 11) := box17503_12_gram305_rightRows.map Grid.ofRows
private theorem box17503_12_gram305_right_eq : splitChild? row17503Orientation.signs box17503_12_gram305_run0 0 0 1 10 (87961694398547) true = box17503_12_gram305_right := by decide +kernel

private def box17503_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram305_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731703151a851877183708387a184a1a081))).map Grid.toRows)
private def box17503_12_gram306_run0 : Option (Grid 11) := box17503_12_gram306_run0Rows.map Grid.ofRows
private theorem box17503_12_gram306_run0_eq : (box17503_12_gram305_left.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731703151a851877183708387a184a1a081)) = box17503_12_gram306_run0 := by decide +kernel

private def box17503_12_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram306_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731))).map Grid.toRows)
private def box17503_12_gram306_run8 : Option (Grid 11) := box17503_12_gram306_run8Rows.map Grid.ofRows
private theorem box17503_12_gram306_run8_eq : (box17503_12_gram306_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731)) = box17503_12_gram306_run8 := by decide +kernel

private def box17503_12_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram306_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381))).map Grid.toRows)
private def box17503_12_gram306_run16 : Option (Grid 11) := box17503_12_gram306_run16Rows.map Grid.ofRows
private theorem box17503_12_gram306_run16_eq : (box17503_12_gram306_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381)) = box17503_12_gram306_run16 := by decide +kernel

private def box17503_12_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram306_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980))).map Grid.toRows)
private def box17503_12_gram306_run24 : Option (Grid 11) := box17503_12_gram306_run24Rows.map Grid.ofRows
private theorem box17503_12_gram306_run24_eq : (box17503_12_gram306_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980)) = box17503_12_gram306_run24 := by decide +kernel

private def box17503_12_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram306_run24.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a0))).map Grid.toRows)
private def box17503_12_gram306_run32 : Option (Grid 11) := box17503_12_gram306_run32Rows.map Grid.ofRows
private theorem box17503_12_gram306_run32_eq : (box17503_12_gram306_run24.bind (run row17503Orientation.signs 8 0x219821a772969276a285819491a2a94292a172a142a182a042a0)) = box17503_12_gram306_run32 := by decide +kernel

private def box17503_12_gram306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram306_run32.bind (run row17503Orientation.signs 5 0x219821a772969276a285))).map Grid.toRows)
private def box17503_12_gram306_run40 : Option (Grid 11) := box17503_12_gram306_run40Rows.map Grid.ofRows
private theorem box17503_12_gram306_run40_eq : (box17503_12_gram306_run32.bind (run row17503Orientation.signs 5 0x219821a772969276a285)) = box17503_12_gram306_run40 := by decide +kernel

private theorem box17503_12_gram306_run : box17503_12_gram305_left.bind (run row17503Orientation.signs 45 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731703151a851877183708387a184a1a081) = box17503_12_gram306_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731703151a851877183708387a184a1a081 box17503_12_gram306_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731 box17503_12_gram306_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381 box17503_12_gram306_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980 box17503_12_gram306_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x219821a772969276a285819491a2a94292a172a142a182a042a0 box17503_12_gram306_run32_eq (box17503_12_gram306_run40_eq)))))

def box17503_12_gram306 : Tree 11 := .close 45 0x219821a772969276a285819491a2a94292a172a142a182a042a021a021a942989276a285728582a0a980a28582a19781a2859184904382a14381a251904184a05187a08775a140818731703151a851877183708387a184a1a081
private theorem box17503_12_gram306_checked : box17503_12_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram305_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram306_run (by decide +kernel)

private def box17503_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram305_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081))).map Grid.toRows)
private def box17503_12_gram307_run0 : Option (Grid 11) := box17503_12_gram307_run0Rows.map Grid.ofRows
private theorem box17503_12_gram307_run0_eq : (box17503_12_gram305_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081)) = box17503_12_gram307_run0 := by decide +kernel

private theorem box17503_12_gram307_run : box17503_12_gram305_right.bind (run row17503Orientation.signs 5 0x408151a050a884a1a081) = box17503_12_gram307_run0 :=
  box17503_12_gram307_run0_eq

private def box17503_12_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram307_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram307_left : Option (Grid 11) := box17503_12_gram307_leftRows.map Grid.ofRows
private theorem box17503_12_gram307_left_eq : splitChild? row17503Orientation.signs box17503_12_gram307_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram307_left := by decide +kernel

private def box17503_12_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram307_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram307_right : Option (Grid 11) := box17503_12_gram307_rightRows.map Grid.ofRows
private theorem box17503_12_gram307_right_eq : splitChild? row17503Orientation.signs box17503_12_gram307_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram307_right := by decide +kernel

private def box17503_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram307_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25151a882a5a381a08184a0))).map Grid.toRows)
private def box17503_12_gram308_run0 : Option (Grid 11) := box17503_12_gram308_run0Rows.map Grid.ofRows
private theorem box17503_12_gram308_run0_eq : (box17503_12_gram307_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25151a882a5a381a08184a0)) = box17503_12_gram308_run0 := by decide +kernel

private def box17503_12_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram308_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a0))).map Grid.toRows)
private def box17503_12_gram308_run8 : Option (Grid 11) := box17503_12_gram308_run8Rows.map Grid.ofRows
private theorem box17503_12_gram308_run8_eq : (box17503_12_gram308_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a0a9802180213032a8a285904182a0)) = box17503_12_gram308_run8 := by decide +kernel

private def box17503_12_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram308_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1))).map Grid.toRows)
private def box17503_12_gram308_run16 : Option (Grid 11) := box17503_12_gram308_run16Rows.map Grid.ofRows
private theorem box17503_12_gram308_run16_eq : (box17503_12_gram308_run8.bind (run row17503Orientation.signs 5 0x21a77296a28597a192a1)) = box17503_12_gram308_run16 := by decide +kernel

private theorem box17503_12_gram308_run : box17503_12_gram307_left.bind (run row17503Orientation.signs 21 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25151a882a5a381a08184a0) = box17503_12_gram308_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25151a882a5a381a08184a0 box17503_12_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28597a192a182a0a9802180213032a8a285904182a0 box17503_12_gram308_run8_eq (box17503_12_gram308_run16_eq))

def box17503_12_gram308 : Tree 11 := .close 21 0x21a77296a28597a192a182a0a9802180213032a8a285904182a091849084a25151a882a5a381a08184a0
private theorem box17503_12_gram308_checked : box17503_12_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram307_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram308_run (by decide +kernel)

private def box17503_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram307_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a285918475a182a1a251873184a051a887a184a1a081))).map Grid.toRows)
private def box17503_12_gram309_run0 : Option (Grid 11) := box17503_12_gram309_run0Rows.map Grid.ofRows
private theorem box17503_12_gram309_run0_eq : (box17503_12_gram307_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a285918475a182a1a251873184a051a887a184a1a081)) = box17503_12_gram309_run0 := by decide +kernel

private def box17503_12_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram309_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a285918475a1))).map Grid.toRows)
private def box17503_12_gram309_run8 : Option (Grid 11) := box17503_12_gram309_run8Rows.map Grid.ofRows
private theorem box17503_12_gram309_run8_eq : (box17503_12_gram309_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a981978182a0a285918475a1)) = box17503_12_gram309_run8 := by decide +kernel

private def box17503_12_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram309_run8.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_12_gram309_run16 : Option (Grid 11) := box17503_12_gram309_run16Rows.map Grid.ofRows
private theorem box17503_12_gram309_run16_eq : (box17503_12_gram309_run8.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_12_gram309_run16 := by decide +kernel

private theorem box17503_12_gram309_run : box17503_12_gram307_right.bind (run row17503Orientation.signs 19 0xa21021a99276a2857285a981978182a0a285918475a182a1a251873184a051a887a184a1a081) = box17503_12_gram309_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a2857285a981978182a0a285918475a182a1a251873184a051a887a184a1a081 box17503_12_gram309_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a2857285a981978182a0a285918475a1 box17503_12_gram309_run8_eq (box17503_12_gram309_run16_eq))

def box17503_12_gram309 : Tree 11 := .close 19 0xa21021a99276a2857285a981978182a0a285918475a182a1a251873184a051a887a184a1a081
private theorem box17503_12_gram309_checked : box17503_12_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram307_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram309_run (by decide +kernel)

def box17503_12_gram307 : Tree 11 := .split 5 0x408151a050a884a1a081 8 10 (-137670265682879) box17503_12_gram308 box17503_12_gram309
private theorem box17503_12_gram307_checked : box17503_12_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram305_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram307_run box17503_12_gram307_left_eq box17503_12_gram307_right_eq box17503_12_gram308_checked box17503_12_gram309_checked

def box17503_12_gram305 : Tree 11 := .split 6 0x5183a04175a853a840818031 1 10 (87961694398547) box17503_12_gram306 box17503_12_gram307
private theorem box17503_12_gram305_checked : box17503_12_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram304_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram305_run box17503_12_gram305_left_eq box17503_12_gram305_right_eq box17503_12_gram306_checked box17503_12_gram307_checked

private def box17503_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram304_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram310_run0 : Option (Grid 11) := box17503_12_gram310_run0Rows.map Grid.ofRows
private theorem box17503_12_gram310_run0_eq : (box17503_12_gram304_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram310_run0 := by decide +kernel

private theorem box17503_12_gram310_run : box17503_12_gram304_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram310_run0 :=
  box17503_12_gram310_run0_eq

private def box17503_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram310_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram310_left : Option (Grid 11) := box17503_12_gram310_leftRows.map Grid.ofRows
private theorem box17503_12_gram310_left_eq : splitChild? row17503Orientation.signs box17503_12_gram310_run0 0 0 1 10 (87961694398547) false = box17503_12_gram310_left := by decide +kernel

private def box17503_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram310_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram310_right : Option (Grid 11) := box17503_12_gram310_rightRows.map Grid.ofRows
private theorem box17503_12_gram310_right_eq : splitChild? row17503Orientation.signs box17503_12_gram310_run0 0 0 1 10 (87961694398547) true = box17503_12_gram310_right := by decide +kernel

private def box17503_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram310_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_12_gram311_run0 : Option (Grid 11) := box17503_12_gram311_run0Rows.map Grid.ofRows
private theorem box17503_12_gram311_run0_eq : (box17503_12_gram310_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_12_gram311_run0 := by decide +kernel

private theorem box17503_12_gram311_run : box17503_12_gram310_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_12_gram311_run0 :=
  box17503_12_gram311_run0_eq

private def box17503_12_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram311_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram311_left : Option (Grid 11) := box17503_12_gram311_leftRows.map Grid.ofRows
private theorem box17503_12_gram311_left_eq : splitChild? row17503Orientation.signs box17503_12_gram311_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram311_left := by decide +kernel

private def box17503_12_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram311_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram311_right : Option (Grid 11) := box17503_12_gram311_rightRows.map Grid.ofRows
private theorem box17503_12_gram311_right_eq : splitChild? row17503Orientation.signs box17503_12_gram311_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram311_right := by decide +kernel

private def box17503_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram311_left.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a584a140a1a081))).map Grid.toRows)
private def box17503_12_gram312_run0 : Option (Grid 11) := box17503_12_gram312_run0Rows.map Grid.ofRows
private theorem box17503_12_gram312_run0_eq : (box17503_12_gram311_left.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a584a140a1a081)) = box17503_12_gram312_run0 := by decide +kernel

private def box17503_12_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram312_run0.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a251))).map Grid.toRows)
private def box17503_12_gram312_run8 : Option (Grid 11) := box17503_12_gram312_run8Rows.map Grid.ofRows
private theorem box17503_12_gram312_run8_eq : (box17503_12_gram312_run0.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a251)) = box17503_12_gram312_run8 := by decide +kernel

private def box17503_12_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram312_run8.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0))).map Grid.toRows)
private def box17503_12_gram312_run16 : Option (Grid 11) := box17503_12_gram312_run16Rows.map Grid.ofRows
private theorem box17503_12_gram312_run16_eq : (box17503_12_gram312_run8.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0)) = box17503_12_gram312_run16 := by decide +kernel

private def box17503_12_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram312_run16.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a9414298))).map Grid.toRows)
private def box17503_12_gram312_run24 : Option (Grid 11) := box17503_12_gram312_run24Rows.map Grid.ofRows
private theorem box17503_12_gram312_run24_eq : (box17503_12_gram312_run16.bind (run row17503Orientation.signs 8 0x908490a28492a092a94292a142a190a140a1a9414298)) = box17503_12_gram312_run24 := by decide +kernel

private def box17503_12_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram312_run24.bind (run row17503Orientation.signs 3 0x908490a28492))).map Grid.toRows)
private def box17503_12_gram312_run32 : Option (Grid 11) := box17503_12_gram312_run32Rows.map Grid.ofRows
private theorem box17503_12_gram312_run32_eq : (box17503_12_gram312_run24.bind (run row17503Orientation.signs 3 0x908490a28492)) = box17503_12_gram312_run32 := by decide +kernel

private theorem box17503_12_gram312_run : box17503_12_gram311_left.bind (run row17503Orientation.signs 35 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a584a140a1a081) = box17503_12_gram312_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a584a140a1a081 box17503_12_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a251 box17503_12_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0 box17503_12_gram312_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a28492a092a94292a142a190a140a1a9414298 box17503_12_gram312_run24_eq (box17503_12_gram312_run32_eq))))

def box17503_12_gram312 : Tree 11 := .close 35 0x908490a28492a092a94292a142a190a140a1a94142989276a28591a2976292a182a172a121a0a980a285a08282a042a0a28582a0a25151a89041512050a882a584a140a1a081
private theorem box17503_12_gram312_checked : box17503_12_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram311_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram312_run (by decide +kernel)

private def box17503_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram311_right.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a285a08282a042a0a28582a0a25151a8518353a884a140a1a081))).map Grid.toRows)
private def box17503_12_gram313_run0 : Option (Grid 11) := box17503_12_gram313_run0Rows.map Grid.ofRows
private theorem box17503_12_gram313_run0_eq : (box17503_12_gram311_right.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a285a08282a042a0a28582a0a25151a8518353a884a140a1a081)) = box17503_12_gram313_run0 := by decide +kernel

private def box17503_12_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram313_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a285a08282a042a0a285))).map Grid.toRows)
private def box17503_12_gram313_run8 : Option (Grid 11) := box17503_12_gram313_run8Rows.map Grid.ofRows
private theorem box17503_12_gram313_run8_eq : (box17503_12_gram313_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a121a0a980a285a08282a042a0a285)) = box17503_12_gram313_run8 := by decide +kernel

private def box17503_12_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram313_run8.bind (run row17503Orientation.signs 5 0x42989276976292a172a1))).map Grid.toRows)
private def box17503_12_gram313_run16 : Option (Grid 11) := box17503_12_gram313_run16Rows.map Grid.ofRows
private theorem box17503_12_gram313_run16_eq : (box17503_12_gram313_run8.bind (run row17503Orientation.signs 5 0x42989276976292a172a1)) = box17503_12_gram313_run16 := by decide +kernel

private theorem box17503_12_gram313_run : box17503_12_gram311_right.bind (run row17503Orientation.signs 21 0x42989276976292a172a142a121a0a980a285a08282a042a0a28582a0a25151a8518353a884a140a1a081) = box17503_12_gram313_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x42989276976292a172a142a121a0a980a285a08282a042a0a28582a0a25151a8518353a884a140a1a081 box17503_12_gram313_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x42989276976292a172a142a121a0a980a285a08282a042a0a285 box17503_12_gram313_run8_eq (box17503_12_gram313_run16_eq))

def box17503_12_gram313 : Tree 11 := .close 21 0x42989276976292a172a142a121a0a980a285a08282a042a0a28582a0a25151a8518353a884a140a1a081
private theorem box17503_12_gram313_checked : box17503_12_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram311_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram313_run (by decide +kernel)

def box17503_12_gram311 : Tree 11 := .split 2 0xa031a381 8 10 (-137670265682879) box17503_12_gram312 box17503_12_gram313
private theorem box17503_12_gram311_checked : box17503_12_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram310_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram311_run box17503_12_gram311_left_eq box17503_12_gram311_right_eq box17503_12_gram312_checked box17503_12_gram313_checked

private def box17503_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram310_right.bind (run row17503Orientation.signs 3 0xa03191a4a381))).map Grid.toRows)
private def box17503_12_gram314_run0 : Option (Grid 11) := box17503_12_gram314_run0Rows.map Grid.ofRows
private theorem box17503_12_gram314_run0_eq : (box17503_12_gram310_right.bind (run row17503Orientation.signs 3 0xa03191a4a381)) = box17503_12_gram314_run0 := by decide +kernel

private theorem box17503_12_gram314_run : box17503_12_gram310_right.bind (run row17503Orientation.signs 3 0xa03191a4a381) = box17503_12_gram314_run0 :=
  box17503_12_gram314_run0_eq

private def box17503_12_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram314_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram314_left : Option (Grid 11) := box17503_12_gram314_leftRows.map Grid.ofRows
private theorem box17503_12_gram314_left_eq : splitChild? row17503Orientation.signs box17503_12_gram314_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram314_left := by decide +kernel

private def box17503_12_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram314_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram314_right : Option (Grid 11) := box17503_12_gram314_rightRows.map Grid.ofRows
private theorem box17503_12_gram314_right_eq : splitChild? row17503Orientation.signs box17503_12_gram314_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram314_right := by decide +kernel

private def box17503_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram314_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285))).map Grid.toRows)
private def box17503_12_gram315_run0 : Option (Grid 11) := box17503_12_gram315_run0Rows.map Grid.ofRows
private theorem box17503_12_gram315_run0_eq : (box17503_12_gram314_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285)) = box17503_12_gram315_run0 := by decide +kernel

private theorem box17503_12_gram315_run : box17503_12_gram314_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285) = box17503_12_gram315_run0 :=
  box17503_12_gram315_run0_eq

private def box17503_12_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram315_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram315_left : Option (Grid 11) := box17503_12_gram315_leftRows.map Grid.ofRows
private theorem box17503_12_gram315_left_eq : splitChild? row17503Orientation.signs box17503_12_gram315_run0 0 0 1 8 (139477666303064) false = box17503_12_gram315_left := by decide +kernel

private def box17503_12_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram315_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram315_right : Option (Grid 11) := box17503_12_gram315_rightRows.map Grid.ofRows
private theorem box17503_12_gram315_right_eq : splitChild? row17503Orientation.signs box17503_12_gram315_run0 0 0 1 8 (139477666303064) true = box17503_12_gram315_right := by decide +kernel

private def box17503_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram315_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a182a0a980918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram316_run0 : Option (Grid 11) := box17503_12_gram316_run0Rows.map Grid.ofRows
private theorem box17503_12_gram316_run0_eq : (box17503_12_gram315_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a182a0a980918484a1a0818031)) = box17503_12_gram316_run0 := by decide +kernel

private def box17503_12_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram316_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_12_gram316_run8 : Option (Grid 11) := box17503_12_gram316_run8Rows.map Grid.ofRows
private theorem box17503_12_gram316_run8_eq : (box17503_12_gram316_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a121a0a980)) = box17503_12_gram316_run8 := by decide +kernel

private theorem box17503_12_gram316_run : box17503_12_gram315_left.bind (run row17503Orientation.signs 14 0x927697a192a172a121a0a980a28590a182a0a980918484a1a0818031) = box17503_12_gram316_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a121a0a980a28590a182a0a980918484a1a0818031 box17503_12_gram316_run0_eq (box17503_12_gram316_run8_eq)

def box17503_12_gram316 : Tree 11 := .close 14 0x927697a192a172a121a0a980a28590a182a0a980918484a1a0818031
private theorem box17503_12_gram316_checked : box17503_12_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram315_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram316_run (by decide +kernel)

private def box17503_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram315_right.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a850a887a384a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram317_run0 : Option (Grid 11) := box17503_12_gram317_run0Rows.map Grid.ofRows
private theorem box17503_12_gram317_run0_eq : (box17503_12_gram315_right.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a850a887a384a190a1a981a381a0818031)) = box17503_12_gram317_run0 := by decide +kernel

private def box17503_12_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram317_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a8))).map Grid.toRows)
private def box17503_12_gram317_run8 : Option (Grid 11) := box17503_12_gram317_run8Rows.map Grid.ofRows
private theorem box17503_12_gram317_run8_eq : (box17503_12_gram317_run0.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a8)) = box17503_12_gram317_run8 := by decide +kernel

private def box17503_12_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram317_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285))).map Grid.toRows)
private def box17503_12_gram317_run16 : Option (Grid 11) := box17503_12_gram317_run16Rows.map Grid.ofRows
private theorem box17503_12_gram317_run16_eq : (box17503_12_gram317_run8.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285)) = box17503_12_gram317_run16 := by decide +kernel

private def box17503_12_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram317_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a1))).map Grid.toRows)
private def box17503_12_gram317_run24 : Option (Grid 11) := box17503_12_gram317_run24Rows.map Grid.ofRows
private theorem box17503_12_gram317_run24_eq : (box17503_12_gram317_run16.bind (run row17503Orientation.signs 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a1)) = box17503_12_gram317_run24 := by decide +kernel

private def box17503_12_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram317_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a291a265926372))).map Grid.toRows)
private def box17503_12_gram317_run32 : Option (Grid 11) := box17503_12_gram317_run32Rows.map Grid.ofRows
private theorem box17503_12_gram317_run32_eq : (box17503_12_gram317_run24.bind (run row17503Orientation.signs 8 0x217661947183645387a291a265926372)) = box17503_12_gram317_run32 := by decide +kernel

private theorem box17503_12_gram317_run : box17503_12_gram315_right.bind (run row17503Orientation.signs 40 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a850a887a384a190a1a981a381a0818031) = box17503_12_gram317_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a850a887a384a190a1a981a381a0818031 box17503_12_gram317_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a8 box17503_12_gram317_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285 box17503_12_gram317_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a1 box17503_12_gram317_run24_eq (box17503_12_gram317_run32_eq))))

def box17503_12_gram317 : Tree 11 := .close 40 0x217661947183645387a291a26592637292a172a1321021a772969276a28597a154a192a172a182a021a0a98051a8a285718387a14381908182a0512053a891a850a887a384a190a1a981a381a0818031
private theorem box17503_12_gram317_checked : box17503_12_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram315_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram317_run (by decide +kernel)

def box17503_12_gram315 : Tree 11 := .split 4 0x9083938191a8a285 1 8 (139477666303064) box17503_12_gram316 box17503_12_gram317
private theorem box17503_12_gram315_checked : box17503_12_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram314_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram315_run box17503_12_gram315_left_eq box17503_12_gram315_right_eq box17503_12_gram316_checked box17503_12_gram317_checked

private def box17503_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram314_right.bind (run row17503Orientation.signs 3 0x512050a8a081))).map Grid.toRows)
private def box17503_12_gram318_run0 : Option (Grid 11) := box17503_12_gram318_run0Rows.map Grid.ofRows
private theorem box17503_12_gram318_run0_eq : (box17503_12_gram314_right.bind (run row17503Orientation.signs 3 0x512050a8a081)) = box17503_12_gram318_run0 := by decide +kernel

private theorem box17503_12_gram318_run : box17503_12_gram314_right.bind (run row17503Orientation.signs 3 0x512050a8a081) = box17503_12_gram318_run0 :=
  box17503_12_gram318_run0_eq

private def box17503_12_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram318_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram318_left : Option (Grid 11) := box17503_12_gram318_leftRows.map Grid.ofRows
private theorem box17503_12_gram318_left_eq : splitChild? row17503Orientation.signs box17503_12_gram318_run0 0 0 1 8 (139477666303064) false = box17503_12_gram318_left := by decide +kernel

private def box17503_12_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram318_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram318_right : Option (Grid 11) := box17503_12_gram318_rightRows.map Grid.ofRows
private theorem box17503_12_gram318_right_eq : splitChild? row17503Orientation.signs box17503_12_gram318_run0 0 0 1 8 (139477666303064) true = box17503_12_gram318_right := by decide +kernel

private def box17503_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram318_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a89184718387a184a19381a08187318031))).map Grid.toRows)
private def box17503_12_gram319_run0 : Option (Grid 11) := box17503_12_gram319_run0Rows.map Grid.ofRows
private theorem box17503_12_gram319_run0_eq : (box17503_12_gram318_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a89184718387a184a19381a08187318031)) = box17503_12_gram319_run0 := by decide +kernel

private def box17503_12_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram319_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram319_run8 : Option (Grid 11) := box17503_12_gram319_run8Rows.map Grid.ofRows
private theorem box17503_12_gram319_run8_eq : (box17503_12_gram319_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a8)) = box17503_12_gram319_run8 := by decide +kernel

private def box17503_12_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram319_run8.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081))).map Grid.toRows)
private def box17503_12_gram319_run16 : Option (Grid 11) := box17503_12_gram319_run16Rows.map Grid.ofRows
private theorem box17503_12_gram319_run16_eq : (box17503_12_gram319_run8.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081)) = box17503_12_gram319_run16 := by decide +kernel

private def box17503_12_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram319_run16.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543))).map Grid.toRows)
private def box17503_12_gram319_run24 : Option (Grid 11) := box17503_12_gram319_run24Rows.map Grid.ofRows
private theorem box17503_12_gram319_run24_eq : (box17503_12_gram319_run16.bind (run row17503Orientation.signs 8 0x50929582905292a1a25182a021a0a98021a9927690849543)) = box17503_12_gram319_run24 := by decide +kernel

private def box17503_12_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram319_run24.bind (run row17503Orientation.signs 4 0x50929582905292a1))).map Grid.toRows)
private def box17503_12_gram319_run32 : Option (Grid 11) := box17503_12_gram319_run32Rows.map Grid.ofRows
private theorem box17503_12_gram319_run32_eq : (box17503_12_gram319_run24.bind (run row17503Orientation.signs 4 0x50929582905292a1)) = box17503_12_gram319_run32 := by decide +kernel

private theorem box17503_12_gram319_run : box17503_12_gram318_left.bind (run row17503Orientation.signs 36 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a89184718387a184a19381a08187318031) = box17503_12_gram319_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a89184718387a184a19381a08187318031 box17503_12_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a8 box17503_12_gram319_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081 box17503_12_gram319_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x50929582905292a1a25182a021a0a98021a9927690849543 box17503_12_gram319_run24_eq (box17503_12_gram319_run32_eq))))

def box17503_12_gram319 : Tree 11 := .close 36 0x50929582905292a1a25182a021a0a98021a9927690849543904350a254a1a9819781938143814081a25172519031215075a853a851a850a89184718387a184a19381a08187318031
private theorem box17503_12_gram319_checked : box17503_12_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram318_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram319_run (by decide +kernel)

private def box17503_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram318_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a2519031215051a850a8918484a140a19381a0818031))).map Grid.toRows)
private def box17503_12_gram320_run0 : Option (Grid 11) := box17503_12_gram320_run0Rows.map Grid.ofRows
private theorem box17503_12_gram320_run0_eq : (box17503_12_gram318_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a2519031215051a850a8918484a140a19381a0818031)) = box17503_12_gram320_run0 := by decide +kernel

private def box17503_12_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram320_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a25190312150))).map Grid.toRows)
private def box17503_12_gram320_run8 : Option (Grid 11) := box17503_12_gram320_run8Rows.map Grid.ofRows
private theorem box17503_12_gram320_run8_eq : (box17503_12_gram320_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a25190312150)) = box17503_12_gram320_run8 := by decide +kernel

private def box17503_12_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram320_run8.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a25182a0))).map Grid.toRows)
private def box17503_12_gram320_run16 : Option (Grid 11) := box17503_12_gram320_run16Rows.map Grid.ofRows
private theorem box17503_12_gram320_run16_eq : (box17503_12_gram320_run8.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a25182a0)) = box17503_12_gram320_run16 := by decide +kernel

private theorem box17503_12_gram320_run : box17503_12_gram318_right.bind (run row17503Orientation.signs 23 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a2519031215051a850a8918484a140a19381a0818031) = box17503_12_gram320_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a2519031215051a850a8918484a140a19381a0818031 box17503_12_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a25190312150 box17503_12_gram320_run8_eq (box17503_12_gram320_run16_eq))

def box17503_12_gram320 : Tree 11 := .close 23 0x21a77296a28597a192a1a25182a021a0a980908490a1a981a2519031215051a850a8918484a140a19381a0818031
private theorem box17503_12_gram320_checked : box17503_12_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram318_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram320_run (by decide +kernel)

def box17503_12_gram318 : Tree 11 := .split 3 0x512050a8a081 1 8 (139477666303064) box17503_12_gram319 box17503_12_gram320
private theorem box17503_12_gram318_checked : box17503_12_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram314_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram318_run box17503_12_gram318_left_eq box17503_12_gram318_right_eq box17503_12_gram319_checked box17503_12_gram320_checked

def box17503_12_gram314 : Tree 11 := .split 3 0xa03191a4a381 8 10 (-137670265682879) box17503_12_gram315 box17503_12_gram318
private theorem box17503_12_gram314_checked : box17503_12_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram310_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram314_run box17503_12_gram314_left_eq box17503_12_gram314_right_eq box17503_12_gram315_checked box17503_12_gram318_checked

def box17503_12_gram310 : Tree 11 := .split 1 0x8031 1 10 (87961694398547) box17503_12_gram311 box17503_12_gram314
private theorem box17503_12_gram310_checked : box17503_12_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram304_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram310_run box17503_12_gram310_left_eq box17503_12_gram310_right_eq box17503_12_gram311_checked box17503_12_gram314_checked

def box17503_12_gram304 : Tree 11 := .split 1 0x82a5 1 8 (127412003606019) box17503_12_gram305 box17503_12_gram310
private theorem box17503_12_gram304_checked : box17503_12_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram303_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram304_run box17503_12_gram304_left_eq box17503_12_gram304_right_eq box17503_12_gram305_checked box17503_12_gram310_checked

private def box17503_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram303_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_12_gram321_run0 : Option (Grid 11) := box17503_12_gram321_run0Rows.map Grid.ofRows
private theorem box17503_12_gram321_run0_eq : (box17503_12_gram303_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_12_gram321_run0 := by decide +kernel

private theorem box17503_12_gram321_run : box17503_12_gram303_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_12_gram321_run0 :=
  box17503_12_gram321_run0_eq

private def box17503_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram321_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram321_left : Option (Grid 11) := box17503_12_gram321_leftRows.map Grid.ofRows
private theorem box17503_12_gram321_left_eq : splitChild? row17503Orientation.signs box17503_12_gram321_run0 0 0 1 8 (127412003606019) false = box17503_12_gram321_left := by decide +kernel

private def box17503_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram321_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram321_right : Option (Grid 11) := box17503_12_gram321_rightRows.map Grid.ofRows
private theorem box17503_12_gram321_right_eq : splitChild? row17503Orientation.signs box17503_12_gram321_run0 0 0 1 8 (127412003606019) true = box17503_12_gram321_right := by decide +kernel

private def box17503_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram321_left.bind (run row17503Orientation.signs 6 0x51a8518353a8a38187318031))).map Grid.toRows)
private def box17503_12_gram322_run0 : Option (Grid 11) := box17503_12_gram322_run0Rows.map Grid.ofRows
private theorem box17503_12_gram322_run0_eq : (box17503_12_gram321_left.bind (run row17503Orientation.signs 6 0x51a8518353a8a38187318031)) = box17503_12_gram322_run0 := by decide +kernel

private theorem box17503_12_gram322_run : box17503_12_gram321_left.bind (run row17503Orientation.signs 6 0x51a8518353a8a38187318031) = box17503_12_gram322_run0 :=
  box17503_12_gram322_run0_eq

private def box17503_12_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram322_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram322_left : Option (Grid 11) := box17503_12_gram322_leftRows.map Grid.ofRows
private theorem box17503_12_gram322_left_eq : splitChild? row17503Orientation.signs box17503_12_gram322_run0 0 0 1 10 (87961694398547) false = box17503_12_gram322_left := by decide +kernel

private def box17503_12_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram322_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram322_right : Option (Grid 11) := box17503_12_gram322_rightRows.map Grid.ofRows
private theorem box17503_12_gram322_right_eq : splitChild? row17503Orientation.signs box17503_12_gram322_run0 0 0 1 10 (87961694398547) true = box17503_12_gram322_right := by decide +kernel

private def box17503_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram322_left.bind (run row17503Orientation.signs 8 0x927692a172a1978121a0a980a087a28587a182a0a285918487a384a182a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram323_run0 : Option (Grid 11) := box17503_12_gram323_run0Rows.map Grid.ofRows
private theorem box17503_12_gram323_run0_eq : (box17503_12_gram322_left.bind (run row17503Orientation.signs 8 0x927692a172a1978121a0a980a087a28587a182a0a285918487a384a182a1a381a081a251)) = box17503_12_gram323_run0 := by decide +kernel

private def box17503_12_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram323_run0.bind (run row17503Orientation.signs 8 0x927692a172a1978121a0a980a087a28587a182a0))).map Grid.toRows)
private def box17503_12_gram323_run8 : Option (Grid 11) := box17503_12_gram323_run8Rows.map Grid.ofRows
private theorem box17503_12_gram323_run8_eq : (box17503_12_gram323_run0.bind (run row17503Orientation.signs 8 0x927692a172a1978121a0a980a087a28587a182a0)) = box17503_12_gram323_run8 := by decide +kernel

private def box17503_12_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram323_run8.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_12_gram323_run16 : Option (Grid 11) := box17503_12_gram323_run16Rows.map Grid.ofRows
private theorem box17503_12_gram323_run16_eq : (box17503_12_gram323_run8.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_12_gram323_run16 := by decide +kernel

private theorem box17503_12_gram323_run : box17503_12_gram322_left.bind (run row17503Orientation.signs 18 0x927692a172a1978121a0a980a087a28587a182a0a285918487a384a182a1a381a081a251) = box17503_12_gram323_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927692a172a1978121a0a980a087a28587a182a0a285918487a384a182a1a381a081a251 box17503_12_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927692a172a1978121a0a980a087a28587a182a0 box17503_12_gram323_run8_eq (box17503_12_gram323_run16_eq))

def box17503_12_gram323 : Tree 11 := .close 18 0x927692a172a1978121a0a980a087a28587a182a0a285918487a384a182a1a381a081a251
private theorem box17503_12_gram323_checked : box17503_12_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram322_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram323_run (by decide +kernel)

private def box17503_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram322_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081a25175a851a8918487a384a1a081a371))).map Grid.toRows)
private def box17503_12_gram324_run0 : Option (Grid 11) := box17503_12_gram324_run0Rows.map Grid.ofRows
private theorem box17503_12_gram324_run0_eq : (box17503_12_gram322_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081a25175a851a8918487a384a1a081a371)) = box17503_12_gram324_run0 := by decide +kernel

private def box17503_12_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram324_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081))).map Grid.toRows)
private def box17503_12_gram324_run8 : Option (Grid 11) := box17503_12_gram324_run8Rows.map Grid.ofRows
private theorem box17503_12_gram324_run8_eq : (box17503_12_gram324_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081)) = box17503_12_gram324_run8 := by decide +kernel

private def box17503_12_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram324_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a0))).map Grid.toRows)
private def box17503_12_gram324_run16 : Option (Grid 11) := box17503_12_gram324_run16Rows.map Grid.ofRows
private theorem box17503_12_gram324_run16_eq : (box17503_12_gram324_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a0)) = box17503_12_gram324_run16 := by decide +kernel

private def box17503_12_gram324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram324_run16.bind (run row17503Orientation.signs 6 0xa21021a9a0879276a2857285))).map Grid.toRows)
private def box17503_12_gram324_run24 : Option (Grid 11) := box17503_12_gram324_run24Rows.map Grid.ofRows
private theorem box17503_12_gram324_run24_eq : (box17503_12_gram324_run16.bind (run row17503Orientation.signs 6 0xa21021a9a0879276a2857285)) = box17503_12_gram324_run24 := by decide +kernel

private theorem box17503_12_gram324_run : box17503_12_gram322_right.bind (run row17503Orientation.signs 30 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081a25175a851a8918487a384a1a081a371) = box17503_12_gram324_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081a25175a851a8918487a384a1a081a371 box17503_12_gram324_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081 box17503_12_gram324_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a0 box17503_12_gram324_run16_eq (box17503_12_gram324_run24_eq)))

def box17503_12_gram324 : Tree 11 := .close 30 0xa21021a9a0879276a2857285918475a1a98197818731703184a082a05187a087a2857183708387a182a14081a25175a851a8918487a384a1a081a371
private theorem box17503_12_gram324_checked : box17503_12_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram322_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram324_run (by decide +kernel)

def box17503_12_gram322 : Tree 11 := .split 6 0x51a8518353a8a38187318031 1 10 (87961694398547) box17503_12_gram323 box17503_12_gram324
private theorem box17503_12_gram322_checked : box17503_12_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram321_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram322_run box17503_12_gram322_left_eq box17503_12_gram322_right_eq box17503_12_gram323_checked box17503_12_gram324_checked

private def box17503_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram321_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram325_run0 : Option (Grid 11) := box17503_12_gram325_run0Rows.map Grid.ofRows
private theorem box17503_12_gram325_run0_eq : (box17503_12_gram321_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram325_run0 := by decide +kernel

private theorem box17503_12_gram325_run : box17503_12_gram321_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram325_run0 :=
  box17503_12_gram325_run0_eq

private def box17503_12_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram325_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram325_left : Option (Grid 11) := box17503_12_gram325_leftRows.map Grid.ofRows
private theorem box17503_12_gram325_left_eq : splitChild? row17503Orientation.signs box17503_12_gram325_run0 0 0 1 10 (87961694398547) false = box17503_12_gram325_left := by decide +kernel

private def box17503_12_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram325_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram325_right : Option (Grid 11) := box17503_12_gram325_rightRows.map Grid.ofRows
private theorem box17503_12_gram325_right_eq : splitChild? row17503Orientation.signs box17503_12_gram325_run0 0 0 1 10 (87961694398547) true = box17503_12_gram325_right := by decide +kernel

private def box17503_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram325_left.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1408151a075a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_12_gram326_run0 : Option (Grid 11) := box17503_12_gram326_run0Rows.map Grid.ofRows
private theorem box17503_12_gram326_run0_eq : (box17503_12_gram325_left.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1408151a075a887a384a1a381a081a371)) = box17503_12_gram326_run0 := by decide +kernel

private def box17503_12_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram326_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1))).map Grid.toRows)
private def box17503_12_gram326_run8 : Option (Grid 11) := box17503_12_gram326_run8Rows.map Grid.ofRows
private theorem box17503_12_gram326_run8_eq : (box17503_12_gram326_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1)) = box17503_12_gram326_run8 := by decide +kernel

private def box17503_12_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram326_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a251))).map Grid.toRows)
private def box17503_12_gram326_run16 : Option (Grid 11) := box17503_12_gram326_run16Rows.map Grid.ofRows
private theorem box17503_12_gram326_run16_eq : (box17503_12_gram326_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a251)) = box17503_12_gram326_run16 := by decide +kernel

private def box17503_12_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram326_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a2857285))).map Grid.toRows)
private def box17503_12_gram326_run24 : Option (Grid 11) := box17503_12_gram326_run24Rows.map Grid.ofRows
private theorem box17503_12_gram326_run24_eq : (box17503_12_gram326_run16.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a2857285)) = box17503_12_gram326_run24 := by decide +kernel

private def box17503_12_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram326_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_12_gram326_run32 : Option (Grid 11) := box17503_12_gram326_run32Rows.map Grid.ofRows
private theorem box17503_12_gram326_run32_eq : (box17503_12_gram326_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_12_gram326_run32 := by decide +kernel

private theorem box17503_12_gram326_run : box17503_12_gram325_left.bind (run row17503Orientation.signs 33 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1408151a075a887a384a1a381a081a371) = box17503_12_gram326_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1408151a075a887a384a1a381a081a371 box17503_12_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1 box17503_12_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a251 box17503_12_gram326_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94242a1a92142a021a042989276a2857285 box17503_12_gram326_run24_eq (box17503_12_gram326_run32_eq))))

def box17503_12_gram326 : Tree 11 := .close 33 0xa94242a1a92142a021a042989276a285728582a0a28575a1978182a0a9809184a25184a0518775a851a85187a087708387a1408151a075a887a384a1a381a081a371
private theorem box17503_12_gram326_checked : box17503_12_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram326_run (by decide +kernel)

private def box17503_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram325_right.bind (run row17503Orientation.signs 3 0x408151a484a1))).map Grid.toRows)
private def box17503_12_gram327_run0 : Option (Grid 11) := box17503_12_gram327_run0Rows.map Grid.ofRows
private theorem box17503_12_gram327_run0_eq : (box17503_12_gram325_right.bind (run row17503Orientation.signs 3 0x408151a484a1)) = box17503_12_gram327_run0 := by decide +kernel

private theorem box17503_12_gram327_run : box17503_12_gram325_right.bind (run row17503Orientation.signs 3 0x408151a484a1) = box17503_12_gram327_run0 :=
  box17503_12_gram327_run0_eq

private def box17503_12_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram327_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram327_left : Option (Grid 11) := box17503_12_gram327_leftRows.map Grid.ofRows
private theorem box17503_12_gram327_left_eq : splitChild? row17503Orientation.signs box17503_12_gram327_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram327_left := by decide +kernel

private def box17503_12_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram327_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram327_right : Option (Grid 11) := box17503_12_gram327_rightRows.map Grid.ofRows
private theorem box17503_12_gram327_right_eq : splitChild? row17503Orientation.signs box17503_12_gram327_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram327_right := by decide +kernel

private def box17503_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram327_left.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a98082a54381a251904151a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram328_run0 : Option (Grid 11) := box17503_12_gram328_run0Rows.map Grid.ofRows
private theorem box17503_12_gram328_run0_eq : (box17503_12_gram327_left.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a98082a54381a251904151a8918484a1a081)) = box17503_12_gram328_run0 := by decide +kernel

private def box17503_12_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram328_run0.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a980))).map Grid.toRows)
private def box17503_12_gram328_run8 : Option (Grid 11) := box17503_12_gram328_run8Rows.map Grid.ofRows
private theorem box17503_12_gram328_run8_eq : (box17503_12_gram328_run0.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a980)) = box17503_12_gram328_run8 := by decide +kernel

private def box17503_12_gram328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram328_run8.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a1))).map Grid.toRows)
private def box17503_12_gram328_run16 : Option (Grid 11) := box17503_12_gram328_run16Rows.map Grid.ofRows
private theorem box17503_12_gram328_run16_eq : (box17503_12_gram328_run8.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a1)) = box17503_12_gram328_run16 := by decide +kernel

private def box17503_12_gram328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram328_run16.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381))).map Grid.toRows)
private def box17503_12_gram328_run24 : Option (Grid 11) := box17503_12_gram328_run24Rows.map Grid.ofRows
private theorem box17503_12_gram328_run24_eq : (box17503_12_gram328_run16.bind (run row17503Orientation.signs 8 0x90844093904390a240a28492a9429342a04292a142a19381)) = box17503_12_gram328_run24 := by decide +kernel

private def box17503_12_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram328_run24.bind (run row17503Orientation.signs 4 0x90844093904390a2))).map Grid.toRows)
private def box17503_12_gram328_run32 : Option (Grid 11) := box17503_12_gram328_run32Rows.map Grid.ofRows
private theorem box17503_12_gram328_run32_eq : (box17503_12_gram328_run24.bind (run row17503Orientation.signs 4 0x90844093904390a2)) = box17503_12_gram328_run32 := by decide +kernel

private theorem box17503_12_gram328_run : box17503_12_gram327_left.bind (run row17503Orientation.signs 36 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a98082a54381a251904151a8918484a1a081) = box17503_12_gram328_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a98082a54381a251904151a8918484a1a081 box17503_12_gram328_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a980 box17503_12_gram328_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a1 box17503_12_gram328_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90844093904390a240a28492a9429342a04292a142a19381 box17503_12_gram328_run24_eq (box17503_12_gram328_run32_eq))))

def box17503_12_gram328 : Tree 11 := .close 36 0x90844093904390a240a28492a9429342a04292a142a19381a941324042989276a28591a292a172a182a021a0a28582a042a0a28582a0a98082a54381a251904151a8918484a1a081
private theorem box17503_12_gram328_checked : box17503_12_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram327_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram328_run (by decide +kernel)

private def box17503_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram327_right.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a14081a25184a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram329_run0 : Option (Grid 11) := box17503_12_gram329_run0Rows.map Grid.ofRows
private theorem box17503_12_gram329_run0_eq : (box17503_12_gram327_right.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a14081a25184a051a887a384a1a381a081)) = box17503_12_gram329_run0 := by decide +kernel

private def box17503_12_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram329_run0.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a1))).map Grid.toRows)
private def box17503_12_gram329_run8 : Option (Grid 11) := box17503_12_gram329_run8Rows.map Grid.ofRows
private theorem box17503_12_gram329_run8_eq : (box17503_12_gram329_run0.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a1)) = box17503_12_gram329_run8 := by decide +kernel

private def box17503_12_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram329_run8.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a2857285))).map Grid.toRows)
private def box17503_12_gram329_run16 : Option (Grid 11) := box17503_12_gram329_run16Rows.map Grid.ofRows
private theorem box17503_12_gram329_run16_eq : (box17503_12_gram329_run8.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a2857285)) = box17503_12_gram329_run16 := by decide +kernel

private def box17503_12_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram329_run16.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a0))).map Grid.toRows)
private def box17503_12_gram329_run24 : Option (Grid 11) := box17503_12_gram329_run24Rows.map Grid.ofRows
private theorem box17503_12_gram329_run24_eq : (box17503_12_gram329_run16.bind (run row17503Orientation.signs 8 0x21a77296a285219491839243934292a142a197819381438182a0)) = box17503_12_gram329_run24 := by decide +kernel

private def box17503_12_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram329_run24.bind (run row17503Orientation.signs 5 0x21a77296a28521949183))).map Grid.toRows)
private def box17503_12_gram329_run32 : Option (Grid 11) := box17503_12_gram329_run32Rows.map Grid.ofRows
private theorem box17503_12_gram329_run32_eq : (box17503_12_gram329_run24.bind (run row17503Orientation.signs 5 0x21a77296a28521949183)) = box17503_12_gram329_run32 := by decide +kernel

private theorem box17503_12_gram329_run : box17503_12_gram327_right.bind (run row17503Orientation.signs 37 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a14081a25184a051a887a384a1a381a081) = box17503_12_gram329_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a14081a25184a051a887a384a1a381a081 box17503_12_gram329_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a1 box17503_12_gram329_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a2857285 box17503_12_gram329_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285219491839243934292a142a197819381438182a0 box17503_12_gram329_run24_eq (box17503_12_gram329_run32_eq))))

def box17503_12_gram329 : Tree 11 := .close 37 0x21a77296a285219491839243934292a142a197819381438182a042a021a0321021a942989276a28572859184a981978184a082a0918487a175a14081a25184a051a887a384a1a381a081
private theorem box17503_12_gram329_checked : box17503_12_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram327_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram329_run (by decide +kernel)

def box17503_12_gram327 : Tree 11 := .split 3 0x408151a484a1 8 10 (-112815980040714) box17503_12_gram328 box17503_12_gram329
private theorem box17503_12_gram327_checked : box17503_12_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram325_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram327_run box17503_12_gram327_left_eq box17503_12_gram327_right_eq box17503_12_gram328_checked box17503_12_gram329_checked

def box17503_12_gram325 : Tree 11 := .split 1 0x8031 1 10 (87961694398547) box17503_12_gram326 box17503_12_gram327
private theorem box17503_12_gram325_checked : box17503_12_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram321_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram325_run box17503_12_gram325_left_eq box17503_12_gram325_right_eq box17503_12_gram326_checked box17503_12_gram327_checked

def box17503_12_gram321 : Tree 11 := .split 3 0xa041408184a1 1 8 (127412003606019) box17503_12_gram322 box17503_12_gram325
private theorem box17503_12_gram321_checked : box17503_12_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram303_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram321_run box17503_12_gram321_left_eq box17503_12_gram321_right_eq box17503_12_gram322_checked box17503_12_gram325_checked

def box17503_12_gram303 : Tree 11 := .split 0 0x0 8 10 (-125243122861796) box17503_12_gram304 box17503_12_gram321
private theorem box17503_12_gram303_checked : box17503_12_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram289_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram303_run box17503_12_gram303_left_eq box17503_12_gram303_right_eq box17503_12_gram304_checked box17503_12_gram321_checked

def box17503_12_gram289 : Tree 11 := .split 0 0x0 1 10 (75534551577465) box17503_12_gram290 box17503_12_gram303
theorem box17503_12_gram289_checked : box17503_12_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram288_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram289_run box17503_12_gram289_left_eq box17503_12_gram289_right_eq box17503_12_gram290_checked box17503_12_gram303_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
