module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_10_gram1467_run : box17503_10_gram1466_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1466_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1466_left

private def box17503_10_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1466_left 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1467_left : Option (Grid 11) := box17503_10_gram1467_leftRows.map Grid.ofRows
private theorem box17503_10_gram1467_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1466_left 0 0 1 10 (136319630653016) false = box17503_10_gram1467_left := by decide +kernel

private def box17503_10_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1466_left 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1467_right : Option (Grid 11) := box17503_10_gram1467_rightRows.map Grid.ofRows
private theorem box17503_10_gram1467_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1466_left 0 0 1 10 (136319630653016) true = box17503_10_gram1467_right := by decide +kernel

private def box17503_10_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1467_left.bind (run row17503Orientation.signs 6 0x918393819041918484a140a1))).map Grid.toRows)
private def box17503_10_gram1468_run0 : Option (Grid 11) := box17503_10_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1468_run0_eq : (box17503_10_gram1467_left.bind (run row17503Orientation.signs 6 0x918393819041918484a140a1)) = box17503_10_gram1468_run0 := by decide +kernel

private theorem box17503_10_gram1468_run : box17503_10_gram1467_left.bind (run row17503Orientation.signs 6 0x918393819041918484a140a1) = box17503_10_gram1468_run0 :=
  box17503_10_gram1468_run0_eq

private def box17503_10_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1468_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1468_left : Option (Grid 11) := box17503_10_gram1468_leftRows.map Grid.ofRows
private theorem box17503_10_gram1468_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1468_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1468_left := by decide +kernel

private def box17503_10_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1468_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1468_right : Option (Grid 11) := box17503_10_gram1468_rightRows.map Grid.ofRows
private theorem box17503_10_gram1468_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1468_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1468_right := by decide +kernel

private def box17503_10_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1468_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_10_gram1469_run0 : Option (Grid 11) := box17503_10_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1469_run0_eq : (box17503_10_gram1468_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_10_gram1469_run0 := by decide +kernel

private theorem box17503_10_gram1469_run : box17503_10_gram1468_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_10_gram1469_run0 :=
  box17503_10_gram1469_run0_eq

private def box17503_10_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1469_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1469_left : Option (Grid 11) := box17503_10_gram1469_leftRows.map Grid.ofRows
private theorem box17503_10_gram1469_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1469_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1469_left := by decide +kernel

private def box17503_10_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1469_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1469_right : Option (Grid 11) := box17503_10_gram1469_rightRows.map Grid.ofRows
private theorem box17503_10_gram1469_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1469_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1469_right := by decide +kernel

private def box17503_10_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1469_left.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a850a8918487a384a1a381a08140818031))).map Grid.toRows)
private def box17503_10_gram1470_run0 : Option (Grid 11) := box17503_10_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1470_run0_eq : (box17503_10_gram1469_left.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a850a8918487a384a1a381a08140818031)) = box17503_10_gram1470_run0 := by decide +kernel

private def box17503_10_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1470_run0.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a8))).map Grid.toRows)
private def box17503_10_gram1470_run8 : Option (Grid 11) := box17503_10_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1470_run8_eq : (box17503_10_gram1470_run0.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a8)) = box17503_10_gram1470_run8 := by decide +kernel

private def box17503_10_gram1470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1470_run8.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a1))).map Grid.toRows)
private def box17503_10_gram1470_run16 : Option (Grid 11) := box17503_10_gram1470_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1470_run16_eq : (box17503_10_gram1470_run8.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a1)) = box17503_10_gram1470_run16 := by decide +kernel

private def box17503_10_gram1470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1470_run16.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381))).map Grid.toRows)
private def box17503_10_gram1470_run24 : Option (Grid 11) := box17503_10_gram1470_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1470_run24_eq : (box17503_10_gram1470_run16.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a772969276a28592853285954397819381)) = box17503_10_gram1470_run24 := by decide +kernel

private def box17503_10_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1470_run24.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a7))).map Grid.toRows)
private def box17503_10_gram1470_run32 : Option (Grid 11) := box17503_10_gram1470_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1470_run32_eq : (box17503_10_gram1470_run24.bind (run row17503Orientation.signs 8 0x918484939183937297627251213032a7)) = box17503_10_gram1470_run32 := by decide +kernel

private theorem box17503_10_gram1470_run : box17503_10_gram1469_left.bind (run row17503Orientation.signs 40 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a850a8918487a384a1a381a08140818031) = box17503_10_gram1470_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a850a8918487a384a1a381a08140818031 box17503_10_gram1470_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a8 box17503_10_gram1470_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a1 box17503_10_gram1470_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x918484939183937297627251213032a772969276a28592853285954397819381 box17503_10_gram1470_run24_eq (box17503_10_gram1470_run32_eq))))

def box17503_10_gram1470 : Tree 11 := .close 40 0x918484939183937297627251213032a772969276a28592853285954397819381725182a0a2859184918387a175a154a19381438184a082a0215075a853a851a850a8918487a384a1a381a08140818031
private theorem box17503_10_gram1470_checked : box17503_10_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1469_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1470_run (by decide +kernel)

private def box17503_10_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1469_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1471_run0 : Option (Grid 11) := box17503_10_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1471_run0_eq : (box17503_10_gram1469_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1471_run0 := by decide +kernel

private def box17503_10_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1471_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1471_run8 : Option (Grid 11) := box17503_10_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1471_run8_eq : (box17503_10_gram1471_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a8)) = box17503_10_gram1471_run8 := by decide +kernel

private def box17503_10_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1471_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a2859183))).map Grid.toRows)
private def box17503_10_gram1471_run16 : Option (Grid 11) := box17503_10_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1471_run16_eq : (box17503_10_gram1471_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a2859183)) = box17503_10_gram1471_run16 := by decide +kernel

private def box17503_10_gram1471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1471_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8))).map Grid.toRows)
private def box17503_10_gram1471_run24 : Option (Grid 11) := box17503_10_gram1471_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1471_run24_eq : (box17503_10_gram1471_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8)) = box17503_10_gram1471_run24 := by decide +kernel

private def box17503_10_gram1471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1471_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a49052))).map Grid.toRows)
private def box17503_10_gram1471_run32 : Option (Grid 11) := box17503_10_gram1471_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1471_run32_eq : (box17503_10_gram1471_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a9404098928591a49052)) = box17503_10_gram1471_run32 := by decide +kernel

private def box17503_10_gram1471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1471_run32.bind (run row17503Orientation.signs 2 0x905290a1))).map Grid.toRows)
private def box17503_10_gram1471_run40 : Option (Grid 11) := box17503_10_gram1471_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1471_run40_eq : (box17503_10_gram1471_run32.bind (run row17503Orientation.signs 2 0x905290a1)) = box17503_10_gram1471_run40 := by decide +kernel

private theorem box17503_10_gram1471_run : box17503_10_gram1469_right.bind (run row17503Orientation.signs 42 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1471_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a8 box17503_10_gram1471_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a2859183 box17503_10_gram1471_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8 box17503_10_gram1471_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a150a1a041a980a9404098928591a49052 box17503_10_gram1471_run32_eq (box17503_10_gram1471_run40_eq)))))

def box17503_10_gram1471 : Tree 11 := .close 42 0x905290a150a1a041a980a9404098928591a4905282a0a980a28592859543905282a093a8a28592859543a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1471_checked : box17503_10_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1469_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1471_run (by decide +kernel)

def box17503_10_gram1469 : Tree 11 := .split 2 0xa25151a8 1 8 (162490318342379) box17503_10_gram1470 box17503_10_gram1471
private theorem box17503_10_gram1469_checked : box17503_10_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1468_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1469_run box17503_10_gram1469_left_eq box17503_10_gram1469_right_eq box17503_10_gram1470_checked box17503_10_gram1471_checked

private def box17503_10_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1468_right.bind (run row17503Orientation.signs 4 0xa25151a8918484a1))).map Grid.toRows)
private def box17503_10_gram1472_run0 : Option (Grid 11) := box17503_10_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1472_run0_eq : (box17503_10_gram1468_right.bind (run row17503Orientation.signs 4 0xa25151a8918484a1)) = box17503_10_gram1472_run0 := by decide +kernel

private theorem box17503_10_gram1472_run : box17503_10_gram1468_right.bind (run row17503Orientation.signs 4 0xa25151a8918484a1) = box17503_10_gram1472_run0 :=
  box17503_10_gram1472_run0_eq

private def box17503_10_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1472_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1472_left : Option (Grid 11) := box17503_10_gram1472_leftRows.map Grid.ofRows
private theorem box17503_10_gram1472_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1472_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1472_left := by decide +kernel

private def box17503_10_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1472_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1472_right : Option (Grid 11) := box17503_10_gram1472_rightRows.map Grid.ofRows
private theorem box17503_10_gram1472_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1472_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1472_right := by decide +kernel

private def box17503_10_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1472_left.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a053a851a887a3a3819381a08140818031))).map Grid.toRows)
private def box17503_10_gram1473_run0 : Option (Grid 11) := box17503_10_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1473_run0_eq : (box17503_10_gram1472_left.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a053a851a887a3a3819381a08140818031)) = box17503_10_gram1473_run0 := by decide +kernel

private def box17503_10_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1473_run0.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a0))).map Grid.toRows)
private def box17503_10_gram1473_run8 : Option (Grid 11) := box17503_10_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1473_run8_eq : (box17503_10_gram1473_run0.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a0)) = box17503_10_gram1473_run8 := by decide +kernel

private def box17503_10_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1473_run8.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087))).map Grid.toRows)
private def box17503_10_gram1473_run16 : Option (Grid 11) := box17503_10_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1473_run16_eq : (box17503_10_gram1473_run8.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087)) = box17503_10_gram1473_run16 := by decide +kernel

private def box17503_10_gram1473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1473_run16.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a197819381))).map Grid.toRows)
private def box17503_10_gram1473_run24 : Option (Grid 11) := box17503_10_gram1473_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1473_run24_eq : (box17503_10_gram1473_run16.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a197819381)) = box17503_10_gram1473_run24 := by decide +kernel

private def box17503_10_gram1473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1473_run24.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a2859285))).map Grid.toRows)
private def box17503_10_gram1473_run32 : Option (Grid 11) := box17503_10_gram1473_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1473_run32_eq : (box17503_10_gram1473_run24.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130429882a732a7219772969276a2859285)) = box17503_10_gram1473_run32 := by decide +kernel

private def box17503_10_gram1473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1473_run32.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130))).map Grid.toRows)
private def box17503_10_gram1473_run40 : Option (Grid 11) := box17503_10_gram1473_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1473_run40_eq : (box17503_10_gram1473_run32.bind (run row17503Orientation.signs 8 0x9432329143814251923184a032402130)) = box17503_10_gram1473_run40 := by decide +kernel

private theorem box17503_10_gram1473_run : box17503_10_gram1472_left.bind (run row17503Orientation.signs 48 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a053a851a887a3a3819381a08140818031) = box17503_10_gram1473_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a053a851a887a3a3819381a08140818031 box17503_10_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a0 box17503_10_gram1473_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087 box17503_10_gram1473_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a197819381 box17503_10_gram1473_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x9432329143814251923184a032402130429882a732a7219772969276a2859285 box17503_10_gram1473_run32_eq (box17503_10_gram1473_run40_eq)))))

def box17503_10_gram1473 : Tree 11 := .close 48 0x9432329143814251923184a032402130429882a732a7219772969276a28592857285328591849183954375a19781938143814081425184a082a075a871a8a087a2859184918387a154a1408184a082a053a851a887a3a3819381a08140818031
private theorem box17503_10_gram1473_checked : box17503_10_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1472_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1473_run (by decide +kernel)

private def box17503_10_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1472_right.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3918384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1474_run0 : Option (Grid 11) := box17503_10_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1474_run0_eq : (box17503_10_gram1472_right.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3918384a1a38193814381a08140818031)) = box17503_10_gram1474_run0 := by decide +kernel

private def box17503_10_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1474_run0.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3))).map Grid.toRows)
private def box17503_10_gram1474_run8 : Option (Grid 11) := box17503_10_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1474_run8_eq : (box17503_10_gram1474_run0.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3)) = box17503_10_gram1474_run8 := by decide +kernel

private def box17503_10_gram1474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1474_run8.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a1))).map Grid.toRows)
private def box17503_10_gram1474_run16 : Option (Grid 11) := box17503_10_gram1474_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1474_run16_eq : (box17503_10_gram1474_run8.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a1)) = box17503_10_gram1474_run16 := by decide +kernel

private def box17503_10_gram1474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1474_run16.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0))).map Grid.toRows)
private def box17503_10_gram1474_run24 : Option (Grid 11) := box17503_10_gram1474_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1474_run24_eq : (box17503_10_gram1474_run16.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0)) = box17503_10_gram1474_run24 := by decide +kernel

private def box17503_10_gram1474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1474_run24.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a285))).map Grid.toRows)
private def box17503_10_gram1474_run32 : Option (Grid 11) := box17503_10_gram1474_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1474_run32_eq : (box17503_10_gram1474_run24.bind (run row17503Orientation.signs 8 0x841040989076607297627251213092a87296a285)) = box17503_10_gram1474_run32 := by decide +kernel

private def box17503_10_gram1474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1474_run32.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_10_gram1474_run40 : Option (Grid 11) := box17503_10_gram1474_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1474_run40_eq : (box17503_10_gram1474_run32.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_10_gram1474_run40 := by decide +kernel

private theorem box17503_10_gram1474_run : box17503_10_gram1472_right.bind (run row17503Orientation.signs 42 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3918384a1a38193814381a08140818031) = box17503_10_gram1474_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3918384a1a38193814381a08140818031 box17503_10_gram1474_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3 box17503_10_gram1474_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a1 box17503_10_gram1474_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0 box17503_10_gram1474_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x841040989076607297627251213092a87296a285 box17503_10_gram1474_run32_eq (box17503_10_gram1474_run40_eq)))))

def box17503_10_gram1474 : Tree 11 := .close 42 0x841040989076607297627251213092a87296a2859285328582a097a8a2859781a94182a0a2859183954382a093a870a8a28587a175a154a1a94182a053a851a8918487a3918384a1a38193814381a08140818031
private theorem box17503_10_gram1474_checked : box17503_10_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1472_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1474_run (by decide +kernel)

def box17503_10_gram1472 : Tree 11 := .split 4 0xa25151a8918484a1 1 8 (162490318342379) box17503_10_gram1473 box17503_10_gram1474
private theorem box17503_10_gram1472_checked : box17503_10_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1468_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1472_run box17503_10_gram1472_left_eq box17503_10_gram1472_right_eq box17503_10_gram1473_checked box17503_10_gram1474_checked

def box17503_10_gram1468 : Tree 11 := .split 6 0x918393819041918484a140a1 8 10 (-36117040247765) box17503_10_gram1469 box17503_10_gram1472
private theorem box17503_10_gram1468_checked : box17503_10_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1467_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1468_run box17503_10_gram1468_left_eq box17503_10_gram1468_right_eq box17503_10_gram1469_checked box17503_10_gram1472_checked

private def box17503_10_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1467_right.bind (run row17503Orientation.signs 3 0x90319381a041))).map Grid.toRows)
private def box17503_10_gram1475_run0 : Option (Grid 11) := box17503_10_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1475_run0_eq : (box17503_10_gram1467_right.bind (run row17503Orientation.signs 3 0x90319381a041)) = box17503_10_gram1475_run0 := by decide +kernel

private theorem box17503_10_gram1475_run : box17503_10_gram1467_right.bind (run row17503Orientation.signs 3 0x90319381a041) = box17503_10_gram1475_run0 :=
  box17503_10_gram1475_run0_eq

private def box17503_10_gram1475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1475_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1475_left : Option (Grid 11) := box17503_10_gram1475_leftRows.map Grid.ofRows
private theorem box17503_10_gram1475_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1475_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1475_left := by decide +kernel

private def box17503_10_gram1475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1475_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1475_right : Option (Grid 11) := box17503_10_gram1475_rightRows.map Grid.ofRows
private theorem box17503_10_gram1475_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1475_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1475_right := by decide +kernel

private def box17503_10_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1475_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_10_gram1476_run0 : Option (Grid 11) := box17503_10_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1476_run0_eq : (box17503_10_gram1475_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_10_gram1476_run0 := by decide +kernel

private theorem box17503_10_gram1476_run : box17503_10_gram1475_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_10_gram1476_run0 :=
  box17503_10_gram1476_run0_eq

private def box17503_10_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1476_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1476_left : Option (Grid 11) := box17503_10_gram1476_leftRows.map Grid.ofRows
private theorem box17503_10_gram1476_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1476_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1476_left := by decide +kernel

private def box17503_10_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1476_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1476_right : Option (Grid 11) := box17503_10_gram1476_rightRows.map Grid.ofRows
private theorem box17503_10_gram1476_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1476_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1476_right := by decide +kernel

private def box17503_10_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1476_left.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1477_run0 : Option (Grid 11) := box17503_10_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1477_run0_eq : (box17503_10_gram1476_left.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1477_run0 := by decide +kernel

private def box17503_10_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1477_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1477_run8 : Option (Grid 11) := box17503_10_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1477_run8_eq : (box17503_10_gram1477_run0.bind (run row17503Orientation.signs 8 0xa840841040989052928582a0a285954354a193814381408182a053a851a8)) = box17503_10_gram1477_run8 := by decide +kernel

private def box17503_10_gram1477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1477_run8.bind (run row17503Orientation.signs 7 0xa840841040989052928582a0a285))).map Grid.toRows)
private def box17503_10_gram1477_run16 : Option (Grid 11) := box17503_10_gram1477_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1477_run16_eq : (box17503_10_gram1477_run8.bind (run row17503Orientation.signs 7 0xa840841040989052928582a0a285)) = box17503_10_gram1477_run16 := by decide +kernel

private theorem box17503_10_gram1477_run : box17503_10_gram1476_left.bind (run row17503Orientation.signs 23 0xa840841040989052928582a0a285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1477_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa840841040989052928582a0a285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1477_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa840841040989052928582a0a285954354a193814381408182a053a851a8 box17503_10_gram1477_run8_eq (box17503_10_gram1477_run16_eq))

def box17503_10_gram1477 : Tree 11 := .close 23 0xa840841040989052928582a0a285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1477_checked : box17503_10_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1476_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1477_run (by decide +kernel)

private def box17503_10_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1476_right.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1478_run0 : Option (Grid 11) := box17503_10_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1478_run0_eq : (box17503_10_gram1476_right.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1478_run0 := by decide +kernel

private def box17503_10_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1478_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1478_run8 : Option (Grid 11) := box17503_10_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1478_run8_eq : (box17503_10_gram1478_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a8)) = box17503_10_gram1478_run8 := by decide +kernel

private def box17503_10_gram1478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1478_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943a94182a093a8a2859183))).map Grid.toRows)
private def box17503_10_gram1478_run16 : Option (Grid 11) := box17503_10_gram1478_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1478_run16_eq : (box17503_10_gram1478_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a943a94182a093a8a2859183)) = box17503_10_gram1478_run16 := by decide +kernel

private def box17503_10_gram1478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1478_run16.bind (run row17503Orientation.signs 6 0x8410409890529285954382a0))).map Grid.toRows)
private def box17503_10_gram1478_run24 : Option (Grid 11) := box17503_10_gram1478_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1478_run24_eq : (box17503_10_gram1478_run16.bind (run row17503Orientation.signs 6 0x8410409890529285954382a0)) = box17503_10_gram1478_run24 := by decide +kernel

private theorem box17503_10_gram1478_run : box17503_10_gram1476_right.bind (run row17503Orientation.signs 30 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1478_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1478_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a8 box17503_10_gram1478_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8410409890529285954382a093a8a285a943a94182a093a8a2859183 box17503_10_gram1478_run16_eq (box17503_10_gram1478_run24_eq)))

def box17503_10_gram1478 : Tree 11 := .close 30 0x8410409890529285954382a093a8a285a943a94182a093a8a285918354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1478_checked : box17503_10_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1476_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1478_run (by decide +kernel)

def box17503_10_gram1476 : Tree 11 := .split 2 0xa25151a8 1 8 (162490318342379) box17503_10_gram1477 box17503_10_gram1478
private theorem box17503_10_gram1476_checked : box17503_10_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1475_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1476_run box17503_10_gram1476_left_eq box17503_10_gram1476_right_eq box17503_10_gram1477_checked box17503_10_gram1478_checked

private def box17503_10_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1475_right.bind (run row17503Orientation.signs 3 0x9183a25151a8))).map Grid.toRows)
private def box17503_10_gram1479_run0 : Option (Grid 11) := box17503_10_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1479_run0_eq : (box17503_10_gram1475_right.bind (run row17503Orientation.signs 3 0x9183a25151a8)) = box17503_10_gram1479_run0 := by decide +kernel

private theorem box17503_10_gram1479_run : box17503_10_gram1475_right.bind (run row17503Orientation.signs 3 0x9183a25151a8) = box17503_10_gram1479_run0 :=
  box17503_10_gram1479_run0_eq

private def box17503_10_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1479_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1479_left : Option (Grid 11) := box17503_10_gram1479_leftRows.map Grid.ofRows
private theorem box17503_10_gram1479_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1479_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1479_left := by decide +kernel

private def box17503_10_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1479_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1479_right : Option (Grid 11) := box17503_10_gram1479_rightRows.map Grid.ofRows
private theorem box17503_10_gram1479_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1479_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1479_right := by decide +kernel

private def box17503_10_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1479_left.bind (run row17503Orientation.signs 8 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1480_run0 : Option (Grid 11) := box17503_10_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1480_run0_eq : (box17503_10_gram1479_left.bind (run row17503Orientation.signs 8 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a053a851a850a8918484a1a381a0818031)) = box17503_10_gram1480_run0 := by decide +kernel

private def box17503_10_gram1480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1480_run0.bind (run row17503Orientation.signs 8 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a0))).map Grid.toRows)
private def box17503_10_gram1480_run8 : Option (Grid 11) := box17503_10_gram1480_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1480_run8_eq : (box17503_10_gram1480_run0.bind (run row17503Orientation.signs 8 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a0)) = box17503_10_gram1480_run8 := by decide +kernel

private def box17503_10_gram1480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1480_run8.bind (run row17503Orientation.signs 8 0x8410409890529285958282a0a285928582a0a285))).map Grid.toRows)
private def box17503_10_gram1480_run16 : Option (Grid 11) := box17503_10_gram1480_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1480_run16_eq : (box17503_10_gram1480_run8.bind (run row17503Orientation.signs 8 0x8410409890529285958282a0a285928582a0a285)) = box17503_10_gram1480_run16 := by decide +kernel

private def box17503_10_gram1480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1480_run16.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_10_gram1480_run24 : Option (Grid 11) := box17503_10_gram1480_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1480_run24_eq : (box17503_10_gram1480_run16.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_10_gram1480_run24 := by decide +kernel

private theorem box17503_10_gram1480_run : box17503_10_gram1479_left.bind (run row17503Orientation.signs 26 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a053a851a850a8918484a1a381a0818031) = box17503_10_gram1480_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a053a851a850a8918484a1a381a0818031 box17503_10_gram1480_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a0 box17503_10_gram1480_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285958282a0a285928582a0a285 box17503_10_gram1480_run16_eq (box17503_10_gram1480_run24_eq)))

def box17503_10_gram1480 : Tree 11 := .close 26 0x8410409890529285958282a0a285928582a0a285954393814381408182a0a28554a182a053a851a850a8918484a1a381a0818031
private theorem box17503_10_gram1480_checked : box17503_10_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1479_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1480_run (by decide +kernel)

private def box17503_10_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1479_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1481_run0 : Option (Grid 11) := box17503_10_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run0_eq : (box17503_10_gram1479_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1481_run0 := by decide +kernel

private def box17503_10_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1481_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1481_run8 : Option (Grid 11) := box17503_10_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run8_eq : (box17503_10_gram1481_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a8)) = box17503_10_gram1481_run8 := by decide +kernel

private def box17503_10_gram1481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1481_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8))).map Grid.toRows)
private def box17503_10_gram1481_run16 : Option (Grid 11) := box17503_10_gram1481_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run16_eq : (box17503_10_gram1481_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8)) = box17503_10_gram1481_run16 := by decide +kernel

private def box17503_10_gram1481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1481_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_10_gram1481_run24 : Option (Grid 11) := box17503_10_gram1481_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run24_eq : (box17503_10_gram1481_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8)) = box17503_10_gram1481_run24 := by decide +kernel

private def box17503_10_gram1481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1481_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8))).map Grid.toRows)
private def box17503_10_gram1481_run32 : Option (Grid 11) := box17503_10_gram1481_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run32_eq : (box17503_10_gram1481_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8)) = box17503_10_gram1481_run32 := by decide +kernel

private def box17503_10_gram1481_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1481_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0))).map Grid.toRows)
private def box17503_10_gram1481_run40 : Option (Grid 11) := box17503_10_gram1481_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run40_eq : (box17503_10_gram1481_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0)) = box17503_10_gram1481_run40 := by decide +kernel

private def box17503_10_gram1481_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1481_run40.bind (run row17503Orientation.signs 6 0x931093a891a49052a391a941))).map Grid.toRows)
private def box17503_10_gram1481_run48 : Option (Grid 11) := box17503_10_gram1481_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1481_run48_eq : (box17503_10_gram1481_run40.bind (run row17503Orientation.signs 6 0x931093a891a49052a391a941)) = box17503_10_gram1481_run48 := by decide +kernel

private theorem box17503_10_gram1481_run : box17503_10_gram1479_right.bind (run row17503Orientation.signs 54 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1481_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1481_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a8 box17503_10_gram1481_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8 box17503_10_gram1481_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8 box17503_10_gram1481_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8 box17503_10_gram1481_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0 box17503_10_gram1481_run40_eq (box17503_10_gram1481_run48_eq))))))

def box17503_10_gram1481 : Tree 11 := .close 54 0x931093a891a49052a391a9419031a98095a893a892a891a4905282a0a980a94092a890a8a285905282a092a8a2859285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1481_checked : box17503_10_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1479_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1481_run (by decide +kernel)

def box17503_10_gram1479 : Tree 11 := .split 3 0x9183a25151a8 1 8 (162490318342379) box17503_10_gram1480 box17503_10_gram1481
private theorem box17503_10_gram1479_checked : box17503_10_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1475_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1479_run box17503_10_gram1479_left_eq box17503_10_gram1479_right_eq box17503_10_gram1480_checked box17503_10_gram1481_checked

def box17503_10_gram1475 : Tree 11 := .split 3 0x90319381a041 8 10 (-36117040247765) box17503_10_gram1476 box17503_10_gram1479
private theorem box17503_10_gram1475_checked : box17503_10_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1467_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1475_run box17503_10_gram1475_left_eq box17503_10_gram1475_right_eq box17503_10_gram1476_checked box17503_10_gram1479_checked

def box17503_10_gram1467 : Tree 11 := .split 0 0x0 1 10 (136319630653016) box17503_10_gram1468 box17503_10_gram1475
theorem box17503_10_gram1467_checked : box17503_10_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1466_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1467_run box17503_10_gram1467_left_eq box17503_10_gram1467_right_eq box17503_10_gram1468_checked box17503_10_gram1475_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
