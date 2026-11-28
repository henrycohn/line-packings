module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1317_run : box17503_8_gram1289_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1289_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1289_right

private def box17503_8_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1289_right 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1317_left : Option (Grid 11) := box17503_8_gram1317_leftRows.map Grid.ofRows
private theorem box17503_8_gram1317_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1289_right 0 0 1 8 (124662301298082) false = box17503_8_gram1317_left := by decide +kernel

private def box17503_8_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1289_right 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1317_right : Option (Grid 11) := box17503_8_gram1317_rightRows.map Grid.ofRows
private theorem box17503_8_gram1317_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1289_right 0 0 1 8 (124662301298082) true = box17503_8_gram1317_right := by decide +kernel

private def box17503_8_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1317_left.bind (run row17503Orientation.signs 8 0x51a4908490419184408184a040a1a0818031))).map Grid.toRows)
private def box17503_8_gram1318_run0 : Option (Grid 11) := box17503_8_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1318_run0_eq : (box17503_8_gram1317_left.bind (run row17503Orientation.signs 8 0x51a4908490419184408184a040a1a0818031)) = box17503_8_gram1318_run0 := by decide +kernel

private def box17503_8_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1318_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_8_gram1318_run8 : Option (Grid 11) := box17503_8_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1318_run8_eq : (box17503_8_gram1318_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_8_gram1318_run8 := by decide +kernel

private theorem box17503_8_gram1318_run : box17503_8_gram1317_left.bind (run row17503Orientation.signs 9 0x51a4908490419184408184a040a1a0818031) = box17503_8_gram1318_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a4908490419184408184a040a1a0818031 box17503_8_gram1318_run0_eq (box17503_8_gram1318_run8_eq)

private def box17503_8_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1318_run8 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1318_left : Option (Grid 11) := box17503_8_gram1318_leftRows.map Grid.ofRows
private theorem box17503_8_gram1318_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1318_run8 0 0 8 10 (-59235188271883) false = box17503_8_gram1318_left := by decide +kernel

private def box17503_8_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1318_run8 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1318_right : Option (Grid 11) := box17503_8_gram1318_rightRows.map Grid.ofRows
private theorem box17503_8_gram1318_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1318_run8 0 0 8 10 (-59235188271883) true = box17503_8_gram1318_right := by decide +kernel

private def box17503_8_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1318_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580a28582a09081a25151a850a8918484a0))).map Grid.toRows)
private def box17503_8_gram1319_run0 : Option (Grid 11) := box17503_8_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1319_run0_eq : (box17503_8_gram1318_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580a28582a09081a25151a850a8918484a0)) = box17503_8_gram1319_run0 := by decide +kernel

private def box17503_8_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1319_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580))).map Grid.toRows)
private def box17503_8_gram1319_run8 : Option (Grid 11) := box17503_8_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1319_run8_eq : (box17503_8_gram1319_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580)) = box17503_8_gram1319_run8 := by decide +kernel

private def box17503_8_gram1319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1319_run8.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a4a980a920))).map Grid.toRows)
private def box17503_8_gram1319_run16 : Option (Grid 11) := box17503_8_gram1319_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1319_run16_eq : (box17503_8_gram1319_run8.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a4a980a920)) = box17503_8_gram1319_run16 := by decide +kernel

private theorem box17503_8_gram1319_run : box17503_8_gram1318_left.bind (run row17503Orientation.signs 24 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580a28582a09081a25151a850a8918484a0) = box17503_8_gram1319_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580a28582a09081a25151a850a8918484a0 box17503_8_gram1319_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580 box17503_8_gram1319_run8_eq (box17503_8_gram1319_run16_eq))

def box17503_8_gram1319 : Tree 11 := .close 24 0x90a2905292a1a981908191a4a980a9209052a285928582a021a0a28582a09580a28582a09081a25151a850a8918484a0
private theorem box17503_8_gram1319_checked : box17503_8_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1318_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1319_run (by decide +kernel)

private def box17503_8_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1318_right.bind (run row17503Orientation.signs 8 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a28591844381408184a082a0a25050a8a081))).map Grid.toRows)
private def box17503_8_gram1320_run0 : Option (Grid 11) := box17503_8_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1320_run0_eq : (box17503_8_gram1318_right.bind (run row17503Orientation.signs 8 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a28591844381408184a082a0a25050a8a081)) = box17503_8_gram1320_run0 := by decide +kernel

private def box17503_8_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1320_run0.bind (run row17503Orientation.signs 8 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a285))).map Grid.toRows)
private def box17503_8_gram1320_run8 : Option (Grid 11) := box17503_8_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1320_run8_eq : (box17503_8_gram1320_run0.bind (run row17503Orientation.signs 8 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a285)) = box17503_8_gram1320_run8 := by decide +kernel

private def box17503_8_gram1320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1320_run8.bind (run row17503Orientation.signs 8 0x80949052923184a021a0958032404298a28592859381))).map Grid.toRows)
private def box17503_8_gram1320_run16 : Option (Grid 11) := box17503_8_gram1320_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1320_run16_eq : (box17503_8_gram1320_run8.bind (run row17503Orientation.signs 8 0x80949052923184a021a0958032404298a28592859381)) = box17503_8_gram1320_run16 := by decide +kernel

private def box17503_8_gram1320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1320_run16.bind (run row17503Orientation.signs 3 0x809490529231))).map Grid.toRows)
private def box17503_8_gram1320_run24 : Option (Grid 11) := box17503_8_gram1320_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1320_run24_eq : (box17503_8_gram1320_run16.bind (run row17503Orientation.signs 3 0x809490529231)) = box17503_8_gram1320_run24 := by decide +kernel

private theorem box17503_8_gram1320_run : box17503_8_gram1318_right.bind (run row17503Orientation.signs 27 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a28591844381408184a082a0a25050a8a081) = box17503_8_gram1320_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a28591844381408184a082a0a25050a8a081 box17503_8_gram1320_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a285 box17503_8_gram1320_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80949052923184a021a0958032404298a28592859381 box17503_8_gram1320_run16_eq (box17503_8_gram1320_run24_eq)))

def box17503_8_gram1320 : Tree 11 := .close 27 0x80949052923184a021a0958032404298a285928593819081403184a082a042a095804310a28591844381408184a082a0a25050a8a081
private theorem box17503_8_gram1320_checked : box17503_8_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1318_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1320_run (by decide +kernel)

def box17503_8_gram1318 : Tree 11 := .split 9 0x51a4908490419184408184a040a1a0818031 8 10 (-59235188271883) box17503_8_gram1319 box17503_8_gram1320
private theorem box17503_8_gram1318_checked : box17503_8_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1317_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1318_run box17503_8_gram1318_left_eq box17503_8_gram1318_right_eq box17503_8_gram1319_checked box17503_8_gram1320_checked

private def box17503_8_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1317_right.bind (run row17503Orientation.signs 2 0x51a48031))).map Grid.toRows)
private def box17503_8_gram1321_run0 : Option (Grid 11) := box17503_8_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1321_run0_eq : (box17503_8_gram1317_right.bind (run row17503Orientation.signs 2 0x51a48031)) = box17503_8_gram1321_run0 := by decide +kernel

private theorem box17503_8_gram1321_run : box17503_8_gram1317_right.bind (run row17503Orientation.signs 2 0x51a48031) = box17503_8_gram1321_run0 :=
  box17503_8_gram1321_run0_eq

private def box17503_8_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1321_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1321_left : Option (Grid 11) := box17503_8_gram1321_leftRows.map Grid.ofRows
private theorem box17503_8_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1321_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1321_left := by decide +kernel

private def box17503_8_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1321_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1321_right : Option (Grid 11) := box17503_8_gram1321_rightRows.map Grid.ofRows
private theorem box17503_8_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1321_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1321_right := by decide +kernel

private theorem box17503_8_gram1322_run : box17503_8_gram1321_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1321_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1321_left

private def box17503_8_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1321_left 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1322_left : Option (Grid 11) := box17503_8_gram1322_leftRows.map Grid.ofRows
private theorem box17503_8_gram1322_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1321_left 0 0 1 10 (160217974637284) false = box17503_8_gram1322_left := by decide +kernel

private def box17503_8_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1321_left 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1322_right : Option (Grid 11) := box17503_8_gram1322_rightRows.map Grid.ofRows
private theorem box17503_8_gram1322_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1321_left 0 0 1 10 (160217974637284) true = box17503_8_gram1322_right := by decide +kernel

private def box17503_8_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1322_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091a454a1a25153a851a8a381a081))).map Grid.toRows)
private def box17503_8_gram1323_run0 : Option (Grid 11) := box17503_8_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1323_run0_eq : (box17503_8_gram1322_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091a454a1a25153a851a8a381a081)) = box17503_8_gram1323_run0 := by decide +kernel

private def box17503_8_gram1323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1323_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram1323_run8 : Option (Grid 11) := box17503_8_gram1323_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1323_run8_eq : (box17503_8_gram1323_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_8_gram1323_run8 := by decide +kernel

private theorem box17503_8_gram1323_run : box17503_8_gram1322_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a091a454a1a25153a851a8a381a081) = box17503_8_gram1323_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a091a454a1a25153a851a8a381a081 box17503_8_gram1323_run0_eq (box17503_8_gram1323_run8_eq)

private def box17503_8_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1323_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1323_left : Option (Grid 11) := box17503_8_gram1323_leftRows.map Grid.ofRows
private theorem box17503_8_gram1323_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1323_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1323_left := by decide +kernel

private def box17503_8_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1323_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1323_right : Option (Grid 11) := box17503_8_gram1323_rightRows.map Grid.ofRows
private theorem box17503_8_gram1323_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1323_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1323_right := by decide +kernel

private def box17503_8_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1323_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a050a8918490849083954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1324_run0 : Option (Grid 11) := box17503_8_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1324_run0_eq : (box17503_8_gram1323_left.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a050a8918490849083954384a140a193814381a0818031)) = box17503_8_gram1324_run0 := by decide +kernel

private def box17503_8_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1324_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a050a891849084))).map Grid.toRows)
private def box17503_8_gram1324_run8 : Option (Grid 11) := box17503_8_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1324_run8_eq : (box17503_8_gram1324_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a050a891849084)) = box17503_8_gram1324_run8 := by decide +kernel

private def box17503_8_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1324_run8.bind (run row17503Orientation.signs 5 0xa9419180a920a2859052))).map Grid.toRows)
private def box17503_8_gram1324_run16 : Option (Grid 11) := box17503_8_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1324_run16_eq : (box17503_8_gram1324_run8.bind (run row17503Orientation.signs 5 0xa9419180a920a2859052)) = box17503_8_gram1324_run16 := by decide +kernel

private theorem box17503_8_gram1324_run : box17503_8_gram1323_left.bind (run row17503Orientation.signs 21 0xa9419180a920a285905292a1a981908182a021a050a8918490849083954384a140a193814381a0818031) = box17503_8_gram1324_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa9419180a920a285905292a1a981908182a021a050a8918490849083954384a140a193814381a0818031 box17503_8_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa9419180a920a285905292a1a981908182a021a050a891849084 box17503_8_gram1324_run8_eq (box17503_8_gram1324_run16_eq))

def box17503_8_gram1324 : Tree 11 := .close 21 0xa9419180a920a285905292a1a981908182a021a050a8918490849083954384a140a193814381a0818031
private theorem box17503_8_gram1324_checked : box17503_8_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1323_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1324_run (by decide +kernel)

private def box17503_8_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1323_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram1325_run0 : Option (Grid 11) := box17503_8_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1325_run0_eq : (box17503_8_gram1323_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a051a850a8918484a1a0818031)) = box17503_8_gram1325_run0 := by decide +kernel

private def box17503_8_gram1325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1325_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381))).map Grid.toRows)
private def box17503_8_gram1325_run8 : Option (Grid 11) := box17503_8_gram1325_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1325_run8_eq : (box17503_8_gram1325_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381)) = box17503_8_gram1325_run8 := by decide +kernel

private theorem box17503_8_gram1325_run : box17503_8_gram1323_right.bind (run row17503Orientation.signs 15 0x809490529285954354a193814381408182a051a850a8918484a1a0818031) = box17503_8_gram1325_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490529285954354a193814381408182a051a850a8918484a1a0818031 box17503_8_gram1325_run0_eq (box17503_8_gram1325_run8_eq)

def box17503_8_gram1325 : Tree 11 := .close 15 0x809490529285954354a193814381408182a051a850a8918484a1a0818031
private theorem box17503_8_gram1325_checked : box17503_8_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1323_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1325_run (by decide +kernel)

def box17503_8_gram1323 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a091a454a1a25153a851a8a381a081 1 8 (136899671002453) box17503_8_gram1324 box17503_8_gram1325
private theorem box17503_8_gram1323_checked : box17503_8_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1322_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1323_run box17503_8_gram1323_left_eq box17503_8_gram1323_right_eq box17503_8_gram1324_checked box17503_8_gram1325_checked

private def box17503_8_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1322_right.bind (run row17503Orientation.signs 5 0x91a4a981a25151a884a1))).map Grid.toRows)
private def box17503_8_gram1326_run0 : Option (Grid 11) := box17503_8_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1326_run0_eq : (box17503_8_gram1322_right.bind (run row17503Orientation.signs 5 0x91a4a981a25151a884a1)) = box17503_8_gram1326_run0 := by decide +kernel

private theorem box17503_8_gram1326_run : box17503_8_gram1322_right.bind (run row17503Orientation.signs 5 0x91a4a981a25151a884a1) = box17503_8_gram1326_run0 :=
  box17503_8_gram1326_run0_eq

private def box17503_8_gram1326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1326_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1326_left : Option (Grid 11) := box17503_8_gram1326_leftRows.map Grid.ofRows
private theorem box17503_8_gram1326_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1326_run0 0 0 1 8 (136899671002453) false = box17503_8_gram1326_left := by decide +kernel

private def box17503_8_gram1326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1326_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1326_right : Option (Grid 11) := box17503_8_gram1326_rightRows.map Grid.ofRows
private theorem box17503_8_gram1326_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1326_run0 0 0 1 8 (136899671002453) true = box17503_8_gram1326_right := by decide +kernel

private def box17503_8_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1326_left.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381408182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1327_run0 : Option (Grid 11) := box17503_8_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1327_run0_eq : (box17503_8_gram1326_left.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381408182a053a8918484a1a381a0818031)) = box17503_8_gram1327_run0 := by decide +kernel

private def box17503_8_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1327_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_8_gram1327_run8 : Option (Grid 11) := box17503_8_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1327_run8_eq : (box17503_8_gram1327_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381)) = box17503_8_gram1327_run8 := by decide +kernel

private def box17503_8_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1327_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a8))).map Grid.toRows)
private def box17503_8_gram1327_run16 : Option (Grid 11) := box17503_8_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1327_run16_eq : (box17503_8_gram1327_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a8)) = box17503_8_gram1327_run16 := by decide +kernel

private def box17503_8_gram1327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1327_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a298))).map Grid.toRows)
private def box17503_8_gram1327_run24 : Option (Grid 11) := box17503_8_gram1327_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1327_run24_eq : (box17503_8_gram1327_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a9219321324021304320321032a921a993a8a298)) = box17503_8_gram1327_run24 := by decide +kernel

private def box17503_8_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1327_run24.bind (run row17503Orientation.signs 5 0x943292a142a1a9219321))).map Grid.toRows)
private def box17503_8_gram1327_run32 : Option (Grid 11) := box17503_8_gram1327_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1327_run32_eq : (box17503_8_gram1327_run24.bind (run row17503Orientation.signs 5 0x943292a142a1a9219321)) = box17503_8_gram1327_run32 := by decide +kernel

private theorem box17503_8_gram1327_run : box17503_8_gram1326_left.bind (run row17503Orientation.signs 37 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381408182a053a8918484a1a381a0818031) = box17503_8_gram1327_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381408182a053a8918484a1a381a0818031 box17503_8_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381 box17503_8_gram1327_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a8 box17503_8_gram1327_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x943292a142a1a9219321324021304320321032a921a993a8a298 box17503_8_gram1327_run24_eq (box17503_8_gram1327_run32_eq))))

def box17503_8_gram1327 : Tree 11 := .close 37 0x943292a142a1a9219321324021304320321032a921a993a8a2984298a2859285a94382a042a021a095a893a8a285a943954354a1a98193814381408182a053a8918484a1a381a0818031
private theorem box17503_8_gram1327_checked : box17503_8_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1326_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1327_run (by decide +kernel)

private def box17503_8_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1326_right.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1328_run0 : Option (Grid 11) := box17503_8_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1328_run0_eq : (box17503_8_gram1326_right.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031)) = box17503_8_gram1328_run0 := by decide +kernel

private def box17503_8_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1328_run0.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_8_gram1328_run8 : Option (Grid 11) := box17503_8_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1328_run8_eq : (box17503_8_gram1328_run0.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8)) = box17503_8_gram1328_run8 := by decide +kernel

private def box17503_8_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1328_run8.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_8_gram1328_run16 : Option (Grid 11) := box17503_8_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1328_run16_eq : (box17503_8_gram1328_run8.bind (run row17503Orientation.signs 8 0xa82082a9a2988295a2859285a94382a095a893a8)) = box17503_8_gram1328_run16 := by decide +kernel

private def box17503_8_gram1328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1328_run16.bind (run row17503Orientation.signs 2 0xa82082a9))).map Grid.toRows)
private def box17503_8_gram1328_run24 : Option (Grid 11) := box17503_8_gram1328_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1328_run24_eq : (box17503_8_gram1328_run16.bind (run row17503Orientation.signs 2 0xa82082a9)) = box17503_8_gram1328_run24 := by decide +kernel

private theorem box17503_8_gram1328_run : box17503_8_gram1326_right.bind (run row17503Orientation.signs 26 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031) = box17503_8_gram1328_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031 box17503_8_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8 box17503_8_gram1328_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa82082a9a2988295a2859285a94382a095a893a8 box17503_8_gram1328_run16_eq (box17503_8_gram1328_run24_eq)))

def box17503_8_gram1328 : Tree 11 := .close 26 0xa82082a9a2988295a2859285a94382a095a893a8a285a943954354a1438182a093a853a8a94384a1a981a38193814381a0818031
private theorem box17503_8_gram1328_checked : box17503_8_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1326_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1328_run (by decide +kernel)

def box17503_8_gram1326 : Tree 11 := .split 5 0x91a4a981a25151a884a1 1 8 (136899671002453) box17503_8_gram1327 box17503_8_gram1328
private theorem box17503_8_gram1326_checked : box17503_8_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1322_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1326_run box17503_8_gram1326_left_eq box17503_8_gram1326_right_eq box17503_8_gram1327_checked box17503_8_gram1328_checked

def box17503_8_gram1322 : Tree 11 := .split 0 0x0 1 10 (160217974637284) box17503_8_gram1323 box17503_8_gram1326
private theorem box17503_8_gram1322_checked : box17503_8_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1321_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1322_run box17503_8_gram1322_left_eq box17503_8_gram1322_right_eq box17503_8_gram1323_checked box17503_8_gram1326_checked

private def box17503_8_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1321_right.bind (run row17503Orientation.signs 2 0x51a8a081))).map Grid.toRows)
private def box17503_8_gram1329_run0 : Option (Grid 11) := box17503_8_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1329_run0_eq : (box17503_8_gram1321_right.bind (run row17503Orientation.signs 2 0x51a8a081)) = box17503_8_gram1329_run0 := by decide +kernel

private theorem box17503_8_gram1329_run : box17503_8_gram1321_right.bind (run row17503Orientation.signs 2 0x51a8a081) = box17503_8_gram1329_run0 :=
  box17503_8_gram1329_run0_eq

private def box17503_8_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1329_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1329_left : Option (Grid 11) := box17503_8_gram1329_leftRows.map Grid.ofRows
private theorem box17503_8_gram1329_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1329_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1329_left := by decide +kernel

private def box17503_8_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1329_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1329_right : Option (Grid 11) := box17503_8_gram1329_rightRows.map Grid.ofRows
private theorem box17503_8_gram1329_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1329_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1329_right := by decide +kernel

private def box17503_8_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1329_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28554a1904182a053a851a8918484a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1330_run0 : Option (Grid 11) := box17503_8_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1330_run0_eq : (box17503_8_gram1329_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28554a1904182a053a851a8918484a140a1a381a081a251)) = box17503_8_gram1330_run0 := by decide +kernel

private def box17503_8_gram1330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1330_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28554a1904182a0))).map Grid.toRows)
private def box17503_8_gram1330_run8 : Option (Grid 11) := box17503_8_gram1330_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1330_run8_eq : (box17503_8_gram1330_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28554a1904182a0)) = box17503_8_gram1330_run8 := by decide +kernel

private theorem box17503_8_gram1330_run : box17503_8_gram1329_left.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28554a1904182a053a851a8918484a140a1a381a081a251) = box17503_8_gram1330_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28554a1904182a053a851a8918484a140a1a381a081a251 box17503_8_gram1330_run0_eq (box17503_8_gram1330_run8_eq)

private def box17503_8_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1330_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1330_left : Option (Grid 11) := box17503_8_gram1330_leftRows.map Grid.ofRows
private theorem box17503_8_gram1330_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1330_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1330_left := by decide +kernel

private def box17503_8_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1330_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1330_right : Option (Grid 11) := box17503_8_gram1330_rightRows.map Grid.ofRows
private theorem box17503_8_gram1330_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1330_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1330_right := by decide +kernel

private def box17503_8_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1330_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1331_run0 : Option (Grid 11) := box17503_8_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1331_run0_eq : (box17503_8_gram1330_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031)) = box17503_8_gram1331_run0 := by decide +kernel

private def box17503_8_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1331_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_8_gram1331_run8 : Option (Grid 11) := box17503_8_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1331_run8_eq : (box17503_8_gram1331_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408184a021a0)) = box17503_8_gram1331_run8 := by decide +kernel

private theorem box17503_8_gram1331_run : box17503_8_gram1330_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031) = box17503_8_gram1331_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031 box17503_8_gram1331_run0_eq (box17503_8_gram1331_run8_eq)

def box17503_8_gram1331 : Tree 11 := .close 15 0x8094905292a1a981408184a021a050a89184954384a193814381a0818031
private theorem box17503_8_gram1331_checked : box17503_8_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1330_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1331_run (by decide +kernel)

private def box17503_8_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1330_right.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a8928591849084954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1332_run0 : Option (Grid 11) := box17503_8_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1332_run0_eq : (box17503_8_gram1330_right.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a8928591849084954384a1a38193814381a0818031)) = box17503_8_gram1332_run0 := by decide +kernel

private def box17503_8_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1332_run0.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a892859184))).map Grid.toRows)
private def box17503_8_gram1332_run8 : Option (Grid 11) := box17503_8_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1332_run8_eq : (box17503_8_gram1332_run0.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a892859184)) = box17503_8_gram1332_run8 := by decide +kernel

private def box17503_8_gram1332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1332_run8.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081))).map Grid.toRows)
private def box17503_8_gram1332_run16 : Option (Grid 11) := box17503_8_gram1332_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1332_run16_eq : (box17503_8_gram1332_run8.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081)) = box17503_8_gram1332_run16 := by decide +kernel

private def box17503_8_gram1332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1332_run16.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285))).map Grid.toRows)
private def box17503_8_gram1332_run24 : Option (Grid 11) := box17503_8_gram1332_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1332_run24_eq : (box17503_8_gram1332_run16.bind (run row17503Orientation.signs 8 0x109393a290a2a0929052a042a9403240a92093a84298a2859285)) = box17503_8_gram1332_run24 := by decide +kernel

private def box17503_8_gram1332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1332_run24.bind (run row17503Orientation.signs 5 0x109393a290a2a0929052))).map Grid.toRows)
private def box17503_8_gram1332_run32 : Option (Grid 11) := box17503_8_gram1332_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1332_run32_eq : (box17503_8_gram1332_run24.bind (run row17503Orientation.signs 5 0x109393a290a2a0929052)) = box17503_8_gram1332_run32 := by decide +kernel

private theorem box17503_8_gram1332_run : box17503_8_gram1330_right.bind (run row17503Orientation.signs 37 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a8928591849084954384a1a38193814381a0818031) = box17503_8_gram1332_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a8928591849084954384a1a38193814381a0818031 box17503_8_gram1332_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a892859184 box17503_8_gram1332_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081 box17503_8_gram1332_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x109393a290a2a0929052a042a9403240a92093a84298a2859285 box17503_8_gram1332_run24_eq (box17503_8_gram1332_run32_eq))))

def box17503_8_gram1332 : Tree 11 := .close 37 0x109393a290a2a0929052a042a9403240a92093a84298a2859285a9439543905254a1a981938143819081408182a042a053a851a850a8928591849084954384a1a38193814381a0818031
private theorem box17503_8_gram1332_checked : box17503_8_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1330_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1332_run (by decide +kernel)

def box17503_8_gram1330 : Tree 11 := .split 16 0xa28582a0a28582a0a28554a1904182a053a851a8918484a140a1a381a081a251 1 8 (136899671002453) box17503_8_gram1331 box17503_8_gram1332
private theorem box17503_8_gram1330_checked : box17503_8_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1329_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1330_run box17503_8_gram1330_left_eq box17503_8_gram1330_right_eq box17503_8_gram1331_checked box17503_8_gram1332_checked

private def box17503_8_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1329_right.bind (run row17503Orientation.signs 7 0xa28591a482a0a28582a0a251a041))).map Grid.toRows)
private def box17503_8_gram1333_run0 : Option (Grid 11) := box17503_8_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1333_run0_eq : (box17503_8_gram1329_right.bind (run row17503Orientation.signs 7 0xa28591a482a0a28582a0a251a041)) = box17503_8_gram1333_run0 := by decide +kernel

private theorem box17503_8_gram1333_run : box17503_8_gram1329_right.bind (run row17503Orientation.signs 7 0xa28591a482a0a28582a0a251a041) = box17503_8_gram1333_run0 :=
  box17503_8_gram1333_run0_eq

private def box17503_8_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1333_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1333_left : Option (Grid 11) := box17503_8_gram1333_leftRows.map Grid.ofRows
private theorem box17503_8_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1333_run0 0 0 1 8 (136899671002453) false = box17503_8_gram1333_left := by decide +kernel

private def box17503_8_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1333_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1333_right : Option (Grid 11) := box17503_8_gram1333_rightRows.map Grid.ofRows
private theorem box17503_8_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1333_run0 0 0 1 8 (136899671002453) true = box17503_8_gram1333_right := by decide +kernel

private def box17503_8_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1333_left.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1334_run0 : Option (Grid 11) := box17503_8_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1334_run0_eq : (box17503_8_gram1333_left.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031)) = box17503_8_gram1334_run0 := by decide +kernel

private def box17503_8_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1334_run0.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a89184))).map Grid.toRows)
private def box17503_8_gram1334_run8 : Option (Grid 11) := box17503_8_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1334_run8_eq : (box17503_8_gram1334_run0.bind (run row17503Orientation.signs 8 0x9052504242989285954354a193814381908182a053a851a850a89184)) = box17503_8_gram1334_run8 := by decide +kernel

private def box17503_8_gram1334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1334_run8.bind (run row17503Orientation.signs 6 0x9052504242989285954354a1))).map Grid.toRows)
private def box17503_8_gram1334_run16 : Option (Grid 11) := box17503_8_gram1334_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1334_run16_eq : (box17503_8_gram1334_run8.bind (run row17503Orientation.signs 6 0x9052504242989285954354a1)) = box17503_8_gram1334_run16 := by decide +kernel

private theorem box17503_8_gram1334_run : box17503_8_gram1333_left.bind (run row17503Orientation.signs 22 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031) = box17503_8_gram1334_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031 box17503_8_gram1334_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504242989285954354a193814381908182a053a851a850a89184 box17503_8_gram1334_run8_eq (box17503_8_gram1334_run16_eq))

def box17503_8_gram1334 : Tree 11 := .close 22 0x9052504242989285954354a193814381908182a053a851a850a891849084908384a140a1a3819381a0818031
private theorem box17503_8_gram1334_checked : box17503_8_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1333_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1334_run (by decide +kernel)

private def box17503_8_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1333_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1335_run0 : Option (Grid 11) := box17503_8_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1335_run0_eq : (box17503_8_gram1333_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_8_gram1335_run0 := by decide +kernel

private def box17503_8_gram1335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1335_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0))).map Grid.toRows)
private def box17503_8_gram1335_run8 : Option (Grid 11) := box17503_8_gram1335_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1335_run8_eq : (box17503_8_gram1335_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a0)) = box17503_8_gram1335_run8 := by decide +kernel

private def box17503_8_gram1335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1335_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_8_gram1335_run16 : Option (Grid 11) := box17503_8_gram1335_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1335_run16_eq : (box17503_8_gram1335_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_8_gram1335_run16 := by decide +kernel

private theorem box17503_8_gram1335_run : box17503_8_gram1333_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031) = box17503_8_gram1335_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031 box17503_8_gram1335_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381408182a0 box17503_8_gram1335_run8_eq (box17503_8_gram1335_run16_eq))

def box17503_8_gram1335 : Tree 11 := .close 17 0x809490529285954354a193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1335_checked : box17503_8_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1333_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1335_run (by decide +kernel)

def box17503_8_gram1333 : Tree 11 := .split 7 0xa28591a482a0a28582a0a251a041 1 8 (136899671002453) box17503_8_gram1334 box17503_8_gram1335
private theorem box17503_8_gram1333_checked : box17503_8_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1329_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1333_run box17503_8_gram1333_left_eq box17503_8_gram1333_right_eq box17503_8_gram1334_checked box17503_8_gram1335_checked

def box17503_8_gram1329 : Tree 11 := .split 2 0x51a8a081 1 10 (160217974637284) box17503_8_gram1330 box17503_8_gram1333
private theorem box17503_8_gram1329_checked : box17503_8_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1321_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1329_run box17503_8_gram1329_left_eq box17503_8_gram1329_right_eq box17503_8_gram1330_checked box17503_8_gram1333_checked

def box17503_8_gram1321 : Tree 11 := .split 2 0x51a48031 8 10 (-59235188271883) box17503_8_gram1322 box17503_8_gram1329
private theorem box17503_8_gram1321_checked : box17503_8_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1317_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1321_run box17503_8_gram1321_left_eq box17503_8_gram1321_right_eq box17503_8_gram1322_checked box17503_8_gram1329_checked

def box17503_8_gram1317 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1318 box17503_8_gram1321
theorem box17503_8_gram1317_checked : box17503_8_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1289_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1317_run box17503_8_gram1317_left_eq box17503_8_gram1317_right_eq box17503_8_gram1318_checked box17503_8_gram1321_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
