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
private theorem box17503_8_gram1290_run : box17503_8_gram1289_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1289_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1289_left

private def box17503_8_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1289_left 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram1290_left : Option (Grid 11) := box17503_8_gram1290_leftRows.map Grid.ofRows
private theorem box17503_8_gram1290_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1289_left 0 0 1 8 (124662301298082) false = box17503_8_gram1290_left := by decide +kernel

private def box17503_8_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1289_left 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram1290_right : Option (Grid 11) := box17503_8_gram1290_rightRows.map Grid.ofRows
private theorem box17503_8_gram1290_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1289_left 0 0 1 8 (124662301298082) true = box17503_8_gram1290_right := by decide +kernel

private def box17503_8_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1290_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1291_run0 : Option (Grid 11) := box17503_8_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1291_run0_eq : (box17503_8_gram1290_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1291_run0 := by decide +kernel

private theorem box17503_8_gram1291_run : box17503_8_gram1290_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1291_run0 :=
  box17503_8_gram1291_run0_eq

private def box17503_8_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1291_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1291_left : Option (Grid 11) := box17503_8_gram1291_leftRows.map Grid.ofRows
private theorem box17503_8_gram1291_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1291_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1291_left := by decide +kernel

private def box17503_8_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1291_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1291_right : Option (Grid 11) := box17503_8_gram1291_rightRows.map Grid.ofRows
private theorem box17503_8_gram1291_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1291_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1291_right := by decide +kernel

private def box17503_8_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1291_left.bind (run row17503Orientation.signs 8 0x904191a44081a980904184a051a440a1a081))).map Grid.toRows)
private def box17503_8_gram1292_run0 : Option (Grid 11) := box17503_8_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1292_run0_eq : (box17503_8_gram1291_left.bind (run row17503Orientation.signs 8 0x904191a44081a980904184a051a440a1a081)) = box17503_8_gram1292_run0 := by decide +kernel

private def box17503_8_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1292_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_8_gram1292_run8 : Option (Grid 11) := box17503_8_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1292_run8_eq : (box17503_8_gram1292_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_8_gram1292_run8 := by decide +kernel

private theorem box17503_8_gram1292_run : box17503_8_gram1291_left.bind (run row17503Orientation.signs 9 0x904191a44081a980904184a051a440a1a081) = box17503_8_gram1292_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x904191a44081a980904184a051a440a1a081 box17503_8_gram1292_run0_eq (box17503_8_gram1292_run8_eq)

private def box17503_8_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1292_run8 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1292_left : Option (Grid 11) := box17503_8_gram1292_leftRows.map Grid.ofRows
private theorem box17503_8_gram1292_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1292_run8 0 0 8 10 (-84480884863233) false = box17503_8_gram1292_left := by decide +kernel

private def box17503_8_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1292_run8 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1292_right : Option (Grid 11) := box17503_8_gram1292_rightRows.map Grid.ofRows
private theorem box17503_8_gram1292_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1292_run8 0 0 8 10 (-84480884863233) true = box17503_8_gram1292_right := by decide +kernel

private def box17503_8_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1292_left.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a251215053a851a850a882a59084a381408184a0))).map Grid.toRows)
private def box17503_8_gram1293_run0 : Option (Grid 11) := box17503_8_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1293_run0_eq : (box17503_8_gram1292_left.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a251215053a851a850a882a59084a381408184a0)) = box17503_8_gram1293_run0 := by decide +kernel

private def box17503_8_gram1293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1293_run0.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a2512150))).map Grid.toRows)
private def box17503_8_gram1293_run8 : Option (Grid 11) := box17503_8_gram1293_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1293_run8_eq : (box17503_8_gram1293_run0.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a2512150)) = box17503_8_gram1293_run8 := by decide +kernel

private def box17503_8_gram1293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1293_run8.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980))).map Grid.toRows)
private def box17503_8_gram1293_run16 : Option (Grid 11) := box17503_8_gram1293_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1293_run16_eq : (box17503_8_gram1293_run8.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980)) = box17503_8_gram1293_run16 := by decide +kernel

private def box17503_8_gram1293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1293_run16.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a285928595439062))).map Grid.toRows)
private def box17503_8_gram1293_run24 : Option (Grid 11) := box17503_8_gram1293_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1293_run24_eq : (box17503_8_gram1293_run16.bind (run row17503Orientation.signs 8 0xa921a94021a991a491a2905292a121a0a980a920a285928595439062)) = box17503_8_gram1293_run24 := by decide +kernel

private def box17503_8_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1293_run24.bind (run row17503Orientation.signs 6 0xa921a94021a991a491a29052))).map Grid.toRows)
private def box17503_8_gram1293_run32 : Option (Grid 11) := box17503_8_gram1293_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1293_run32_eq : (box17503_8_gram1293_run24.bind (run row17503Orientation.signs 6 0xa921a94021a991a491a29052)) = box17503_8_gram1293_run32 := by decide +kernel

private theorem box17503_8_gram1293_run : box17503_8_gram1292_left.bind (run row17503Orientation.signs 38 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a251215053a851a850a882a59084a381408184a0) = box17503_8_gram1293_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a251215053a851a850a882a59084a381408184a0 box17503_8_gram1293_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a2512150 box17503_8_gram1293_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980 box17503_8_gram1293_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a94021a991a491a2905292a121a0a980a920a285928595439062 box17503_8_gram1293_run24_eq (box17503_8_gram1293_run32_eq))))

def box17503_8_gram1293 : Tree 11 := .close 38 0xa921a94021a991a491a2905292a121a0a980a920a28592859543906292a1938143819081408182a021a0a980a285918484a082a0605254a1a251215053a851a850a882a59084a381408184a0
private theorem box17503_8_gram1293_checked : box17503_8_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1292_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1293_run (by decide +kernel)

private def box17503_8_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1292_right.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a25184a09580215051a850a8908484a1a081))).map Grid.toRows)
private def box17503_8_gram1294_run0 : Option (Grid 11) := box17503_8_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1294_run0_eq : (box17503_8_gram1292_right.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a25184a09580215051a850a8908484a1a081)) = box17503_8_gram1294_run0 := by decide +kernel

private def box17503_8_gram1294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1294_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a251))).map Grid.toRows)
private def box17503_8_gram1294_run8 : Option (Grid 11) := box17503_8_gram1294_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1294_run8_eq : (box17503_8_gram1294_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a251)) = box17503_8_gram1294_run8 := by decide +kernel

private def box17503_8_gram1294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1294_run8.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a9819081))).map Grid.toRows)
private def box17503_8_gram1294_run16 : Option (Grid 11) := box17503_8_gram1294_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1294_run16_eq : (box17503_8_gram1294_run8.bind (run row17503Orientation.signs 8 0xa9419180a920a285905292a1a9819081)) = box17503_8_gram1294_run16 := by decide +kernel

private theorem box17503_8_gram1294_run : box17503_8_gram1292_right.bind (run row17503Orientation.signs 24 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a25184a09580215051a850a8908484a1a081) = box17503_8_gram1294_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a25184a09580215051a850a8908484a1a081 box17503_8_gram1294_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a251 box17503_8_gram1294_run8_eq (box17503_8_gram1294_run16_eq))

def box17503_8_gram1294 : Tree 11 := .close 24 0xa9419180a920a285905292a1a981908182a021a0a285918484a082a04081a25184a09580215051a850a8908484a1a081
private theorem box17503_8_gram1294_checked : box17503_8_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1292_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1294_run (by decide +kernel)

def box17503_8_gram1292 : Tree 11 := .split 9 0x904191a44081a980904184a051a440a1a081 8 10 (-84480884863233) box17503_8_gram1293 box17503_8_gram1294
private theorem box17503_8_gram1292_checked : box17503_8_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1291_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1292_run box17503_8_gram1292_left_eq box17503_8_gram1292_right_eq box17503_8_gram1293_checked box17503_8_gram1294_checked

private def box17503_8_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1291_right.bind (run row17503Orientation.signs 5 0x938191a451a4a081a041))).map Grid.toRows)
private def box17503_8_gram1295_run0 : Option (Grid 11) := box17503_8_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1295_run0_eq : (box17503_8_gram1291_right.bind (run row17503Orientation.signs 5 0x938191a451a4a081a041)) = box17503_8_gram1295_run0 := by decide +kernel

private theorem box17503_8_gram1295_run : box17503_8_gram1291_right.bind (run row17503Orientation.signs 5 0x938191a451a4a081a041) = box17503_8_gram1295_run0 :=
  box17503_8_gram1295_run0_eq

private def box17503_8_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1295_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1295_left : Option (Grid 11) := box17503_8_gram1295_leftRows.map Grid.ofRows
private theorem box17503_8_gram1295_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1295_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1295_left := by decide +kernel

private def box17503_8_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1295_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1295_right : Option (Grid 11) := box17503_8_gram1295_rightRows.map Grid.ofRows
private theorem box17503_8_gram1295_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1295_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1295_right := by decide +kernel

private def box17503_8_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1295_left.bind (run row17503Orientation.signs 8 0x904121a0a28591a4a98182a0a28591a482a0605254a14081a25153a851a850a882a584a1a981a381))).map Grid.toRows)
private def box17503_8_gram1296_run0 : Option (Grid 11) := box17503_8_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1296_run0_eq : (box17503_8_gram1295_left.bind (run row17503Orientation.signs 8 0x904121a0a28591a4a98182a0a28591a482a0605254a14081a25153a851a850a882a584a1a981a381)) = box17503_8_gram1296_run0 := by decide +kernel

private def box17503_8_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1296_run0.bind (run row17503Orientation.signs 8 0x904121a0a28591a4a98182a0a28591a482a0605254a14081))).map Grid.toRows)
private def box17503_8_gram1296_run8 : Option (Grid 11) := box17503_8_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1296_run8_eq : (box17503_8_gram1296_run0.bind (run row17503Orientation.signs 8 0x904121a0a28591a4a98182a0a28591a482a0605254a14081)) = box17503_8_gram1296_run8 := by decide +kernel

private def box17503_8_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1296_run8.bind (run row17503Orientation.signs 4 0x904121a0a28591a4))).map Grid.toRows)
private def box17503_8_gram1296_run16 : Option (Grid 11) := box17503_8_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1296_run16_eq : (box17503_8_gram1296_run8.bind (run row17503Orientation.signs 4 0x904121a0a28591a4)) = box17503_8_gram1296_run16 := by decide +kernel

private theorem box17503_8_gram1296_run : box17503_8_gram1295_left.bind (run row17503Orientation.signs 20 0x904121a0a28591a4a98182a0a28591a482a0605254a14081a25153a851a850a882a584a1a981a381) = box17503_8_gram1296_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x904121a0a28591a4a98182a0a28591a482a0605254a14081a25153a851a850a882a584a1a981a381 box17503_8_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x904121a0a28591a4a98182a0a28591a482a0605254a14081 box17503_8_gram1296_run8_eq (box17503_8_gram1296_run16_eq))

private def box17503_8_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1296_run16 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1296_left : Option (Grid 11) := box17503_8_gram1296_leftRows.map Grid.ofRows
private theorem box17503_8_gram1296_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1296_run16 0 0 1 8 (112424931593711) false = box17503_8_gram1296_left := by decide +kernel

private def box17503_8_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1296_run16 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1296_right : Option (Grid 11) := box17503_8_gram1296_rightRows.map Grid.ofRows
private theorem box17503_8_gram1296_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1296_run16 0 0 1 8 (112424931593711) true = box17503_8_gram1296_right := by decide +kernel

private def box17503_8_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1296_left.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a192a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_8_gram1297_run0 : Option (Grid 11) := box17503_8_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1297_run0_eq : (box17503_8_gram1296_left.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a192a1a981a38193814381a08190818031)) = box17503_8_gram1297_run0 := by decide +kernel

private def box17503_8_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1297_run0.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a1))).map Grid.toRows)
private def box17503_8_gram1297_run8 : Option (Grid 11) := box17503_8_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1297_run8_eq : (box17503_8_gram1297_run0.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a1)) = box17503_8_gram1297_run8 := by decide +kernel

private def box17503_8_gram1297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1297_run8.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180))).map Grid.toRows)
private def box17503_8_gram1297_run16 : Option (Grid 11) := box17503_8_gram1297_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1297_run16_eq : (box17503_8_gram1297_run8.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180)) = box17503_8_gram1297_run16 := by decide +kernel

private def box17503_8_gram1297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1297_run16.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a1))).map Grid.toRows)
private def box17503_8_gram1297_run24 : Option (Grid 11) := box17503_8_gram1297_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1297_run24_eq : (box17503_8_gram1297_run16.bind (run row17503Orientation.signs 8 0xa2102198a285928591a4954391a2a092905254a1)) = box17503_8_gram1297_run24 := by decide +kernel

private def box17503_8_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1297_run24.bind (run row17503Orientation.signs 2 0xa2102198))).map Grid.toRows)
private def box17503_8_gram1297_run32 : Option (Grid 11) := box17503_8_gram1297_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1297_run32_eq : (box17503_8_gram1297_run24.bind (run row17503Orientation.signs 2 0xa2102198)) = box17503_8_gram1297_run32 := by decide +kernel

private theorem box17503_8_gram1297_run : box17503_8_gram1296_left.bind (run row17503Orientation.signs 34 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a192a1a981a38193814381a08190818031) = box17503_8_gram1297_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a192a1a981a38193814381a08190818031 box17503_8_gram1297_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a1 box17503_8_gram1297_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180 box17503_8_gram1297_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa2102198a285928591a4954391a2a092905254a1 box17503_8_gram1297_run24_eq (box17503_8_gram1297_run32_eq))))

def box17503_8_gram1297 : Tree 11 := .close 34 0xa2102198a285928591a4954391a2a092905254a192a1a98193814381908182a021a09180a92053a851a8928591849543906284a192a1a981a38193814381a08190818031
private theorem box17503_8_gram1297_checked : box17503_8_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1296_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1297_run (by decide +kernel)

private def box17503_8_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1296_right.bind (run row17503Orientation.signs 8 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1298_run0 : Option (Grid 11) := box17503_8_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1298_run0_eq : (box17503_8_gram1296_right.bind (run row17503Orientation.signs 8 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084a943954384a1a38193814381a0818031)) = box17503_8_gram1298_run0 := by decide +kernel

private def box17503_8_gram1298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1298_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084))).map Grid.toRows)
private def box17503_8_gram1298_run8 : Option (Grid 11) := box17503_8_gram1298_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1298_run8_eq : (box17503_8_gram1298_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084)) = box17503_8_gram1298_run8 := by decide +kernel

private def box17503_8_gram1298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1298_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402130a920321032a9409891a4a943a092905292a1))).map Grid.toRows)
private def box17503_8_gram1298_run16 : Option (Grid 11) := box17503_8_gram1298_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1298_run16_eq : (box17503_8_gram1298_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402130a920321032a9409891a4a943a092905292a1)) = box17503_8_gram1298_run16 := by decide +kernel

private def box17503_8_gram1298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1298_run16.bind (run row17503Orientation.signs 5 0xa9219180a9402130a920))).map Grid.toRows)
private def box17503_8_gram1298_run24 : Option (Grid 11) := box17503_8_gram1298_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1298_run24_eq : (box17503_8_gram1298_run16.bind (run row17503Orientation.signs 5 0xa9219180a9402130a920)) = box17503_8_gram1298_run24 := by decide +kernel

private theorem box17503_8_gram1298_run : box17503_8_gram1296_right.bind (run row17503Orientation.signs 29 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084a943954384a1a38193814381a0818031) = box17503_8_gram1298_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084a943954384a1a38193814381a0818031 box17503_8_gram1298_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084 box17503_8_gram1298_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa9219180a9402130a920321032a9409891a4a943a092905292a1 box17503_8_gram1298_run16_eq (box17503_8_gram1298_run24_eq)))

def box17503_8_gram1298 : Tree 11 := .close 29 0xa9219180a9402130a920321032a9409891a4a943a092905292a1938143819081408121a091a891a49084a943954384a1a38193814381a0818031
private theorem box17503_8_gram1298_checked : box17503_8_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1296_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1298_run (by decide +kernel)

def box17503_8_gram1296 : Tree 11 := .split 20 0x904121a0a28591a4a98182a0a28591a482a0605254a14081a25153a851a850a882a584a1a981a381 1 8 (112424931593711) box17503_8_gram1297 box17503_8_gram1298
private theorem box17503_8_gram1296_checked : box17503_8_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1295_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1296_run box17503_8_gram1296_left_eq box17503_8_gram1296_right_eq box17503_8_gram1297_checked box17503_8_gram1298_checked

private def box17503_8_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1295_right.bind (run row17503Orientation.signs 8 0x906282a0a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_8_gram1299_run0 : Option (Grid 11) := box17503_8_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1299_run0_eq : (box17503_8_gram1295_right.bind (run row17503Orientation.signs 8 0x906282a0a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a381a081)) = box17503_8_gram1299_run0 := by decide +kernel

private def box17503_8_gram1299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1299_run0.bind (run row17503Orientation.signs 8 0x906282a0a285928582a0a2859543605254a14381))).map Grid.toRows)
private def box17503_8_gram1299_run8 : Option (Grid 11) := box17503_8_gram1299_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1299_run8_eq : (box17503_8_gram1299_run0.bind (run row17503Orientation.signs 8 0x906282a0a285928582a0a2859543605254a14381)) = box17503_8_gram1299_run8 := by decide +kernel

private def box17503_8_gram1299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1299_run8.bind (run row17503Orientation.signs 2 0x906282a0))).map Grid.toRows)
private def box17503_8_gram1299_run16 : Option (Grid 11) := box17503_8_gram1299_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1299_run16_eq : (box17503_8_gram1299_run8.bind (run row17503Orientation.signs 2 0x906282a0)) = box17503_8_gram1299_run16 := by decide +kernel

private theorem box17503_8_gram1299_run : box17503_8_gram1295_right.bind (run row17503Orientation.signs 18 0x906282a0a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a381a081) = box17503_8_gram1299_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x906282a0a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a381a081 box17503_8_gram1299_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x906282a0a285928582a0a2859543605254a14381 box17503_8_gram1299_run8_eq (box17503_8_gram1299_run16_eq))

private def box17503_8_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1299_run16 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram1299_left : Option (Grid 11) := box17503_8_gram1299_leftRows.map Grid.ofRows
private theorem box17503_8_gram1299_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1299_run16 0 0 1 8 (112424931593711) false = box17503_8_gram1299_left := by decide +kernel

private def box17503_8_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1299_run16 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram1299_right : Option (Grid 11) := box17503_8_gram1299_rightRows.map Grid.ofRows
private theorem box17503_8_gram1299_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1299_run16 0 0 1 8 (112424931593711) true = box17503_8_gram1299_right := by decide +kernel

private def box17503_8_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1299_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908121a091849084908384a1a08140818031))).map Grid.toRows)
private def box17503_8_gram1300_run0 : Option (Grid 11) := box17503_8_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1300_run0_eq : (box17503_8_gram1299_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908121a091849084908384a1a08140818031)) = box17503_8_gram1300_run0 := by decide +kernel

private def box17503_8_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1300_run0.bind (run row17503Orientation.signs 5 0x90a2905292a1a9819081))).map Grid.toRows)
private def box17503_8_gram1300_run8 : Option (Grid 11) := box17503_8_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1300_run8_eq : (box17503_8_gram1300_run0.bind (run row17503Orientation.signs 5 0x90a2905292a1a9819081)) = box17503_8_gram1300_run8 := by decide +kernel

private theorem box17503_8_gram1300_run : box17503_8_gram1299_left.bind (run row17503Orientation.signs 13 0x90a2905292a1a981908121a091849084908384a1a08140818031) = box17503_8_gram1300_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a2905292a1a981908121a091849084908384a1a08140818031 box17503_8_gram1300_run0_eq (box17503_8_gram1300_run8_eq)

def box17503_8_gram1300 : Tree 11 := .close 13 0x90a2905292a1a981908121a091849084908384a1a08140818031
private theorem box17503_8_gram1300_checked : box17503_8_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1299_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1300_run (by decide +kernel)

private def box17503_8_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1299_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a021a0a9209285918490849083954384a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_8_gram1301_run0 : Option (Grid 11) := box17503_8_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1301_run0_eq : (box17503_8_gram1299_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a021a0a9209285918490849083954384a1a981a38193814381a08140818031)) = box17503_8_gram1301_run0 := by decide +kernel

private def box17503_8_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1301_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a021a0a92092859184908490839543))).map Grid.toRows)
private def box17503_8_gram1301_run8 : Option (Grid 11) := box17503_8_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1301_run8_eq : (box17503_8_gram1301_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a9439381438182a021a0a92092859184908490839543)) = box17503_8_gram1301_run8 := by decide +kernel

private def box17503_8_gram1301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1301_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a94393814381))).map Grid.toRows)
private def box17503_8_gram1301_run16 : Option (Grid 11) := box17503_8_gram1301_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1301_run16_eq : (box17503_8_gram1301_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a94393814381)) = box17503_8_gram1301_run16 := by decide +kernel

private def box17503_8_gram1301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1301_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_8_gram1301_run24 : Option (Grid 11) := box17503_8_gram1301_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1301_run24_eq : (box17503_8_gram1301_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_8_gram1301_run24 := by decide +kernel

private theorem box17503_8_gram1301_run : box17503_8_gram1299_right.bind (run row17503Orientation.signs 25 0x321032a921a993a8a28591a4a9439381438182a021a0a9209285918490849083954384a1a981a38193814381a08140818031) = box17503_8_gram1301_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a28591a4a9439381438182a021a0a9209285918490849083954384a1a981a38193814381a08140818031 box17503_8_gram1301_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a28591a4a9439381438182a021a0a92092859184908490839543 box17503_8_gram1301_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a28591a4a94393814381 box17503_8_gram1301_run16_eq (box17503_8_gram1301_run24_eq)))

def box17503_8_gram1301 : Tree 11 := .close 25 0x321032a921a993a8a28591a4a9439381438182a021a0a9209285918490849083954384a1a981a38193814381a08140818031
private theorem box17503_8_gram1301_checked : box17503_8_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1299_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1301_run (by decide +kernel)

def box17503_8_gram1299 : Tree 11 := .split 18 0x906282a0a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a381a081 1 8 (112424931593711) box17503_8_gram1300 box17503_8_gram1301
private theorem box17503_8_gram1299_checked : box17503_8_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1295_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1299_run box17503_8_gram1299_left_eq box17503_8_gram1299_right_eq box17503_8_gram1300_checked box17503_8_gram1301_checked

def box17503_8_gram1295 : Tree 11 := .split 5 0x938191a451a4a081a041 8 10 (-84480884863233) box17503_8_gram1296 box17503_8_gram1299
private theorem box17503_8_gram1295_checked : box17503_8_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1291_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1295_run box17503_8_gram1295_left_eq box17503_8_gram1295_right_eq box17503_8_gram1296_checked box17503_8_gram1299_checked

def box17503_8_gram1291 : Tree 11 := .split 1 0x8031 1 10 (160217974637284) box17503_8_gram1292 box17503_8_gram1295
private theorem box17503_8_gram1291_checked : box17503_8_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1290_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1291_run box17503_8_gram1291_left_eq box17503_8_gram1291_right_eq box17503_8_gram1292_checked box17503_8_gram1295_checked

private def box17503_8_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1290_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1302_run0 : Option (Grid 11) := box17503_8_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1302_run0_eq : (box17503_8_gram1290_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1302_run0 := by decide +kernel

private theorem box17503_8_gram1302_run : box17503_8_gram1290_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1302_run0 :=
  box17503_8_gram1302_run0_eq

private def box17503_8_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1302_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1302_left : Option (Grid 11) := box17503_8_gram1302_leftRows.map Grid.ofRows
private theorem box17503_8_gram1302_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1302_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1302_left := by decide +kernel

private def box17503_8_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1302_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1302_right : Option (Grid 11) := box17503_8_gram1302_rightRows.map Grid.ofRows
private theorem box17503_8_gram1302_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1302_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1302_right := by decide +kernel

private def box17503_8_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1302_left.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_8_gram1303_run0 : Option (Grid 11) := box17503_8_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1303_run0_eq : (box17503_8_gram1302_left.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram1303_run0 := by decide +kernel

private theorem box17503_8_gram1303_run : box17503_8_gram1302_left.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram1303_run0 :=
  box17503_8_gram1303_run0_eq

private def box17503_8_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1303_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1303_left : Option (Grid 11) := box17503_8_gram1303_leftRows.map Grid.ofRows
private theorem box17503_8_gram1303_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1303_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1303_left := by decide +kernel

private def box17503_8_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1303_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1303_right : Option (Grid 11) := box17503_8_gram1303_rightRows.map Grid.ofRows
private theorem box17503_8_gram1303_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1303_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1303_right := by decide +kernel

private def box17503_8_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1303_left.bind (run row17503Orientation.signs 8 0x903154a19381a25153a891a851a882a584a1a381))).map Grid.toRows)
private def box17503_8_gram1304_run0 : Option (Grid 11) := box17503_8_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1304_run0_eq : (box17503_8_gram1303_left.bind (run row17503Orientation.signs 8 0x903154a19381a25153a891a851a882a584a1a381)) = box17503_8_gram1304_run0 := by decide +kernel

private def box17503_8_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1304_run0.bind (run row17503Orientation.signs 2 0x903154a1))).map Grid.toRows)
private def box17503_8_gram1304_run8 : Option (Grid 11) := box17503_8_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1304_run8_eq : (box17503_8_gram1304_run0.bind (run row17503Orientation.signs 2 0x903154a1)) = box17503_8_gram1304_run8 := by decide +kernel

private theorem box17503_8_gram1304_run : box17503_8_gram1303_left.bind (run row17503Orientation.signs 10 0x903154a19381a25153a891a851a882a584a1a381) = box17503_8_gram1304_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903154a19381a25153a891a851a882a584a1a381 box17503_8_gram1304_run0_eq (box17503_8_gram1304_run8_eq)

private def box17503_8_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1304_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1304_left : Option (Grid 11) := box17503_8_gram1304_leftRows.map Grid.ofRows
private theorem box17503_8_gram1304_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1304_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1304_left := by decide +kernel

private def box17503_8_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1304_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1304_right : Option (Grid 11) := box17503_8_gram1304_rightRows.map Grid.ofRows
private theorem box17503_8_gram1304_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1304_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1304_right := by decide +kernel

private def box17503_8_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1304_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1305_run0 : Option (Grid 11) := box17503_8_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1305_run0_eq : (box17503_8_gram1304_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943954384a1a981a38193814381a0818031)) = box17503_8_gram1305_run0 := by decide +kernel

private def box17503_8_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1305_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943))).map Grid.toRows)
private def box17503_8_gram1305_run8 : Option (Grid 11) := box17503_8_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1305_run8_eq : (box17503_8_gram1305_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943)) = box17503_8_gram1305_run8 := by decide +kernel

private def box17503_8_gram1305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1305_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285))).map Grid.toRows)
private def box17503_8_gram1305_run16 : Option (Grid 11) := box17503_8_gram1305_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1305_run16_eq : (box17503_8_gram1305_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285)) = box17503_8_gram1305_run16 := by decide +kernel

private def box17503_8_gram1305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1305_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a285))).map Grid.toRows)
private def box17503_8_gram1305_run24 : Option (Grid 11) := box17503_8_gram1305_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1305_run24_eq : (box17503_8_gram1305_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191802130a920321032a921a993a8a285)) = box17503_8_gram1305_run24 := by decide +kernel

private def box17503_8_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1305_run24.bind (run row17503Orientation.signs 5 0xa092905292a19081a941))).map Grid.toRows)
private def box17503_8_gram1305_run32 : Option (Grid 11) := box17503_8_gram1305_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1305_run32_eq : (box17503_8_gram1305_run24.bind (run row17503Orientation.signs 5 0xa092905292a19081a941)) = box17503_8_gram1305_run32 := by decide +kernel

private theorem box17503_8_gram1305_run : box17503_8_gram1304_left.bind (run row17503Orientation.signs 37 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943954384a1a981a38193814381a0818031) = box17503_8_gram1305_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943954384a1a981a38193814381a0818031 box17503_8_gram1305_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943 box17503_8_gram1305_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285 box17503_8_gram1305_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa092905292a19081a94191802130a920321032a921a993a8a285 box17503_8_gram1305_run24_eq (box17503_8_gram1305_run32_eq))))

def box17503_8_gram1305 : Tree 11 := .close 37 0xa092905292a19081a94191802130a920321032a921a993a8a28591a4905292a1908182a021a095a8a285a9439381438182a090a850a891a4a943954384a1a981a38193814381a0818031
private theorem box17503_8_gram1305_checked : box17503_8_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1304_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1305_run (by decide +kernel)

private def box17503_8_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1304_right.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4a943954384a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1306_run0 : Option (Grid 11) := box17503_8_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1306_run0_eq : (box17503_8_gram1304_right.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4a943954384a1a981a3814381a0818031)) = box17503_8_gram1306_run0 := by decide +kernel

private def box17503_8_gram1306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1306_run0.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4))).map Grid.toRows)
private def box17503_8_gram1306_run8 : Option (Grid 11) := box17503_8_gram1306_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1306_run8_eq : (box17503_8_gram1306_run0.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4)) = box17503_8_gram1306_run8 := by decide +kernel

private def box17503_8_gram1306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1306_run8.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a943))).map Grid.toRows)
private def box17503_8_gram1306_run16 : Option (Grid 11) := box17503_8_gram1306_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1306_run16_eq : (box17503_8_gram1306_run8.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a943)) = box17503_8_gram1306_run16 := by decide +kernel

private def box17503_8_gram1306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1306_run16.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285))).map Grid.toRows)
private def box17503_8_gram1306_run24 : Option (Grid 11) := box17503_8_gram1306_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1306_run24_eq : (box17503_8_gram1306_run16.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285)) = box17503_8_gram1306_run24 := by decide +kernel

private def box17503_8_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1306_run24.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a19381))).map Grid.toRows)
private def box17503_8_gram1306_run32 : Option (Grid 11) := box17503_8_gram1306_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1306_run32_eq : (box17503_8_gram1306_run24.bind (run row17503Orientation.signs 8 0x83213290923021309320321082a932a921a9905292a19381)) = box17503_8_gram1306_run32 := by decide +kernel

private def box17503_8_gram1306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1306_run32.bind (run row17503Orientation.signs 4 0x8321329092302130))).map Grid.toRows)
private def box17503_8_gram1306_run40 : Option (Grid 11) := box17503_8_gram1306_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1306_run40_eq : (box17503_8_gram1306_run32.bind (run row17503Orientation.signs 4 0x8321329092302130)) = box17503_8_gram1306_run40 := by decide +kernel

private theorem box17503_8_gram1306_run : box17503_8_gram1304_right.bind (run row17503Orientation.signs 44 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4a943954384a1a981a3814381a0818031) = box17503_8_gram1306_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4a943954384a1a981a3814381a0818031 box17503_8_gram1306_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4 box17503_8_gram1306_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a943 box17503_8_gram1306_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285 box17503_8_gram1306_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x83213290923021309320321082a932a921a9905292a19381 box17503_8_gram1306_run32_eq (box17503_8_gram1306_run40_eq)))))

def box17503_8_gram1306 : Tree 11 := .close 44 0x83213290923021309320321082a932a921a9905292a193819081a94191802180213032a88295a285905292a1908182a095a8a28591a4a9439381438182a0215091a851a850a891a4a943954384a1a981a3814381a0818031
private theorem box17503_8_gram1306_checked : box17503_8_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1304_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1306_run (by decide +kernel)

def box17503_8_gram1304 : Tree 11 := .split 10 0x903154a19381a25153a891a851a882a584a1a381 1 8 (136899671002453) box17503_8_gram1305 box17503_8_gram1306
private theorem box17503_8_gram1304_checked : box17503_8_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1303_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1304_run box17503_8_gram1304_left_eq box17503_8_gram1304_right_eq box17503_8_gram1305_checked box17503_8_gram1306_checked

private def box17503_8_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1303_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a09381a25191a851a8a081))).map Grid.toRows)
private def box17503_8_gram1307_run0 : Option (Grid 11) := box17503_8_gram1307_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1307_run0_eq : (box17503_8_gram1303_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285903182a09381a25191a851a8a081)) = box17503_8_gram1307_run0 := by decide +kernel

private def box17503_8_gram1307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1307_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1307_run8 : Option (Grid 11) := box17503_8_gram1307_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1307_run8_eq : (box17503_8_gram1307_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_8_gram1307_run8 := by decide +kernel

private theorem box17503_8_gram1307_run : box17503_8_gram1303_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a285903182a09381a25191a851a8a081) = box17503_8_gram1307_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a285903182a09381a25191a851a8a081 box17503_8_gram1307_run0_eq (box17503_8_gram1307_run8_eq)

private def box17503_8_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1307_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1307_left : Option (Grid 11) := box17503_8_gram1307_leftRows.map Grid.ofRows
private theorem box17503_8_gram1307_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1307_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1307_left := by decide +kernel

private def box17503_8_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1307_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1307_right : Option (Grid 11) := box17503_8_gram1307_rightRows.map Grid.ofRows
private theorem box17503_8_gram1307_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1307_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1307_right := by decide +kernel

private def box17503_8_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1307_left.bind (run row17503Orientation.signs 8 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a89184908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram1308_run0 : Option (Grid 11) := box17503_8_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1308_run0_eq : (box17503_8_gram1307_left.bind (run row17503Orientation.signs 8 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a89184908484a140a1a981a381a0818031)) = box17503_8_gram1308_run0 := by decide +kernel

private def box17503_8_gram1308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1308_run0.bind (run row17503Orientation.signs 8 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a8))).map Grid.toRows)
private def box17503_8_gram1308_run8 : Option (Grid 11) := box17503_8_gram1308_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1308_run8_eq : (box17503_8_gram1308_run0.bind (run row17503Orientation.signs 8 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a8)) = box17503_8_gram1308_run8 := by decide +kernel

private def box17503_8_gram1308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1308_run8.bind (run row17503Orientation.signs 8 0xa0929052a042a9204298a2859285a94395439062605254a1))).map Grid.toRows)
private def box17503_8_gram1308_run16 : Option (Grid 11) := box17503_8_gram1308_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1308_run16_eq : (box17503_8_gram1308_run8.bind (run row17503Orientation.signs 8 0xa0929052a042a9204298a2859285a94395439062605254a1)) = box17503_8_gram1308_run16 := by decide +kernel

private def box17503_8_gram1308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1308_run16.bind (run row17503Orientation.signs 4 0xa0929052a042a920))).map Grid.toRows)
private def box17503_8_gram1308_run24 : Option (Grid 11) := box17503_8_gram1308_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1308_run24_eq : (box17503_8_gram1308_run16.bind (run row17503Orientation.signs 4 0xa0929052a042a920)) = box17503_8_gram1308_run24 := by decide +kernel

private theorem box17503_8_gram1308_run : box17503_8_gram1307_left.bind (run row17503Orientation.signs 28 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a89184908484a140a1a981a381a0818031) = box17503_8_gram1308_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a89184908484a140a1a981a381a0818031 box17503_8_gram1308_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a8 box17503_8_gram1308_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa0929052a042a9204298a2859285a94395439062605254a1 box17503_8_gram1308_run16_eq (box17503_8_gram1308_run24_eq)))

def box17503_8_gram1308 : Tree 11 := .close 28 0xa0929052a042a9204298a2859285a94395439062605254a1938143819081408182a053a851a850a89184908484a140a1a981a381a0818031
private theorem box17503_8_gram1308_checked : box17503_8_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1307_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1308_run (by decide +kernel)

private def box17503_8_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1307_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a053a891a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram1309_run0 : Option (Grid 11) := box17503_8_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1309_run0_eq : (box17503_8_gram1307_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a053a891a850a884a1a981a381a0818031)) = box17503_8_gram1309_run0 := by decide +kernel

private def box17503_8_gram1309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1309_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_8_gram1309_run8 : Option (Grid 11) := box17503_8_gram1309_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1309_run8_eq : (box17503_8_gram1309_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a0)) = box17503_8_gram1309_run8 := by decide +kernel

private def box17503_8_gram1309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1309_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a285))).map Grid.toRows)
private def box17503_8_gram1309_run16 : Option (Grid 11) := box17503_8_gram1309_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1309_run16_eq : (box17503_8_gram1309_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1213032a993a8a285)) = box17503_8_gram1309_run16 := by decide +kernel

private theorem box17503_8_gram1309_run : box17503_8_gram1307_right.bind (run row17503Orientation.signs 24 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a053a891a850a884a1a981a381a0818031) = box17503_8_gram1309_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a053a891a850a884a1a981a381a0818031 box17503_8_gram1309_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a0 box17503_8_gram1309_run8_eq (box17503_8_gram1309_run16_eq))

def box17503_8_gram1309 : Tree 11 := .close 24 0x809490a2905292a1213032a993a8a28591a4a943954354a193814381408182a053a891a850a884a1a981a381a0818031
private theorem box17503_8_gram1309_checked : box17503_8_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1307_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1309_run (by decide +kernel)

def box17503_8_gram1307 : Tree 11 := .split 12 0xa28582a0a28582a0a285903182a09381a25191a851a8a081 1 8 (136899671002453) box17503_8_gram1308 box17503_8_gram1309
private theorem box17503_8_gram1307_checked : box17503_8_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1303_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1307_run box17503_8_gram1307_left_eq box17503_8_gram1307_right_eq box17503_8_gram1308_checked box17503_8_gram1309_checked

def box17503_8_gram1303 : Tree 11 := .split 2 0x91a451a4 8 10 (-84480884863233) box17503_8_gram1304 box17503_8_gram1307
private theorem box17503_8_gram1303_checked : box17503_8_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1302_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1303_run box17503_8_gram1303_left_eq box17503_8_gram1303_right_eq box17503_8_gram1304_checked box17503_8_gram1307_checked

private def box17503_8_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1302_right.bind (run row17503Orientation.signs 8 0x54a191a451a454a1a9819381438153a851a891a451a4a371a031))).map Grid.toRows)
private def box17503_8_gram1310_run0 : Option (Grid 11) := box17503_8_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1310_run0_eq : (box17503_8_gram1302_right.bind (run row17503Orientation.signs 8 0x54a191a451a454a1a9819381438153a851a891a451a4a371a031)) = box17503_8_gram1310_run0 := by decide +kernel

private def box17503_8_gram1310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1310_run0.bind (run row17503Orientation.signs 5 0x54a191a451a454a1a981))).map Grid.toRows)
private def box17503_8_gram1310_run8 : Option (Grid 11) := box17503_8_gram1310_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1310_run8_eq : (box17503_8_gram1310_run0.bind (run row17503Orientation.signs 5 0x54a191a451a454a1a981)) = box17503_8_gram1310_run8 := by decide +kernel

private theorem box17503_8_gram1310_run : box17503_8_gram1302_right.bind (run row17503Orientation.signs 13 0x54a191a451a454a1a9819381438153a851a891a451a4a371a031) = box17503_8_gram1310_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x54a191a451a454a1a9819381438153a851a891a451a4a371a031 box17503_8_gram1310_run0_eq (box17503_8_gram1310_run8_eq)

private def box17503_8_gram1310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1310_run8 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1310_left : Option (Grid 11) := box17503_8_gram1310_leftRows.map Grid.ofRows
private theorem box17503_8_gram1310_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1310_run8 0 0 8 10 (-84480884863233) false = box17503_8_gram1310_left := by decide +kernel

private def box17503_8_gram1310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1310_run8 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1310_right : Option (Grid 11) := box17503_8_gram1310_rightRows.map Grid.ofRows
private theorem box17503_8_gram1310_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1310_run8 0 0 8 10 (-84480884863233) true = box17503_8_gram1310_right := by decide +kernel

private def box17503_8_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1310_left.bind (run row17503Orientation.signs 8 0xa941903153a891a891a450a140a1a981a081))).map Grid.toRows)
private def box17503_8_gram1311_run0 : Option (Grid 11) := box17503_8_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1311_run0_eq : (box17503_8_gram1310_left.bind (run row17503Orientation.signs 8 0xa941903153a891a891a450a140a1a981a081)) = box17503_8_gram1311_run0 := by decide +kernel

private def box17503_8_gram1311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1311_run0.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_8_gram1311_run8 : Option (Grid 11) := box17503_8_gram1311_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1311_run8_eq : (box17503_8_gram1311_run0.bind (run row17503Orientation.signs 1 0xa941)) = box17503_8_gram1311_run8 := by decide +kernel

private theorem box17503_8_gram1311_run : box17503_8_gram1310_left.bind (run row17503Orientation.signs 9 0xa941903153a891a891a450a140a1a981a081) = box17503_8_gram1311_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa941903153a891a891a450a140a1a981a081 box17503_8_gram1311_run0_eq (box17503_8_gram1311_run8_eq)

private def box17503_8_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1311_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1311_left : Option (Grid 11) := box17503_8_gram1311_leftRows.map Grid.ofRows
private theorem box17503_8_gram1311_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1311_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1311_left := by decide +kernel

private def box17503_8_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1311_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1311_right : Option (Grid 11) := box17503_8_gram1311_rightRows.map Grid.ofRows
private theorem box17503_8_gram1311_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1311_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1311_right := by decide +kernel

private def box17503_8_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1311_left.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a850a891a495a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1312_run0 : Option (Grid 11) := box17503_8_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1312_run0_eq : (box17503_8_gram1311_left.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a850a891a495a384a1a3819381a0818031)) = box17503_8_gram1312_run0 := by decide +kernel

private def box17503_8_gram1312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1312_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a8))).map Grid.toRows)
private def box17503_8_gram1312_run8 : Option (Grid 11) := box17503_8_gram1312_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1312_run8_eq : (box17503_8_gram1312_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a8)) = box17503_8_gram1312_run8 := by decide +kernel

private def box17503_8_gram1312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1312_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a285))).map Grid.toRows)
private def box17503_8_gram1312_run16 : Option (Grid 11) := box17503_8_gram1312_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1312_run16_eq : (box17503_8_gram1312_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a285)) = box17503_8_gram1312_run16 := by decide +kernel

private def box17503_8_gram1312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1312_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94191802130))).map Grid.toRows)
private def box17503_8_gram1312_run24 : Option (Grid 11) := box17503_8_gram1312_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1312_run24_eq : (box17503_8_gram1312_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a94191802130)) = box17503_8_gram1312_run24 := by decide +kernel

private theorem box17503_8_gram1312_run : box17503_8_gram1311_left.bind (run row17503Orientation.signs 32 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a850a891a495a384a1a3819381a0818031) = box17503_8_gram1312_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a850a891a495a384a1a3819381a0818031 box17503_8_gram1312_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a8 box17503_8_gram1312_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a285 box17503_8_gram1312_run16_eq (box17503_8_gram1312_run24_eq)))

def box17503_8_gram1312 : Tree 11 := .close 32 0x321032a921a993a891a4a9419180213032a9a285905292a1908182a095a8a28591a4a9439381438182a0a250215051a850a891a495a384a1a3819381a0818031
private theorem box17503_8_gram1312_checked : box17503_8_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1311_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1312_run (by decide +kernel)

private def box17503_8_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1311_right.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a3718387a184a18491a981a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1313_run0 : Option (Grid 11) := box17503_8_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run0_eq : (box17503_8_gram1311_right.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a3718387a184a18491a981a3819381a0818031)) = box17503_8_gram1313_run0 := by decide +kernel

private def box17503_8_gram1313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1313_run0.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a37183))).map Grid.toRows)
private def box17503_8_gram1313_run8 : Option (Grid 11) := box17503_8_gram1313_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run8_eq : (box17503_8_gram1313_run0.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a37183)) = box17503_8_gram1313_run8 := by decide +kernel

private def box17503_8_gram1313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1313_run8.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a8))).map Grid.toRows)
private def box17503_8_gram1313_run16 : Option (Grid 11) := box17503_8_gram1313_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run16_eq : (box17503_8_gram1313_run8.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a8)) = box17503_8_gram1313_run16 := by decide +kernel

private def box17503_8_gram1313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1313_run16.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3))).map Grid.toRows)
private def box17503_8_gram1313_run24 : Option (Grid 11) := box17503_8_gram1313_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run24_eq : (box17503_8_gram1313_run16.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3)) = box17503_8_gram1313_run24 := by decide +kernel

private def box17503_8_gram1313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1313_run24.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a2514251))).map Grid.toRows)
private def box17503_8_gram1313_run32 : Option (Grid 11) := box17503_8_gram1313_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run32_eq : (box17503_8_gram1313_run24.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a2514251)) = box17503_8_gram1313_run32 := by decide +kernel

private def box17503_8_gram1313_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1313_run32.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253))).map Grid.toRows)
private def box17503_8_gram1313_run40 : Option (Grid 11) := box17503_8_gram1313_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run40_eq : (box17503_8_gram1313_run32.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253)) = box17503_8_gram1313_run40 := by decide +kernel

private def box17503_8_gram1313_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1313_run40.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a24191802180))).map Grid.toRows)
private def box17503_8_gram1313_run48 : Option (Grid 11) := box17503_8_gram1313_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1313_run48_eq : (box17503_8_gram1313_run40.bind (run row17503Orientation.signs 8 0x914292a142a1a251a941a24191802180)) = box17503_8_gram1313_run48 := by decide +kernel

private theorem box17503_8_gram1313_run : box17503_8_gram1311_right.bind (run row17503Orientation.signs 56 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a3718387a184a18491a981a3819381a0818031) = box17503_8_gram1313_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a3718387a184a18491a981a3819381a0818031 box17503_8_gram1313_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a37183 box17503_8_gram1313_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a8 box17503_8_gram1313_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3 box17503_8_gram1313_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a2514251 box17503_8_gram1313_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253 box17503_8_gram1313_run40_eq (box17503_8_gram1313_run48_eq))))))

def box17503_8_gram1313 : Tree 11 := .close 56 0x914292a142a1a251a941a2419180218082404230213032a94296829592a3a253a943905292a1938143819081a251425164802150321095a853a8519891a454a3a9436052849193814381a371215095a891a851a850a886a791a451a495a3718387a184a18491a981a3819381a0818031
private theorem box17503_8_gram1313_checked : box17503_8_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1311_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1313_run (by decide +kernel)

def box17503_8_gram1311 : Tree 11 := .split 9 0xa941903153a891a891a450a140a1a981a081 1 8 (136899671002453) box17503_8_gram1312 box17503_8_gram1313
private theorem box17503_8_gram1311_checked : box17503_8_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1310_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1311_run box17503_8_gram1311_left_eq box17503_8_gram1311_right_eq box17503_8_gram1312_checked box17503_8_gram1313_checked

private def box17503_8_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1310_right.bind (run row17503Orientation.signs 8 0x903184a554a1938191a851a8504340a1a081))).map Grid.toRows)
private def box17503_8_gram1314_run0 : Option (Grid 11) := box17503_8_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1314_run0_eq : (box17503_8_gram1310_right.bind (run row17503Orientation.signs 8 0x903184a554a1938191a851a8504340a1a081)) = box17503_8_gram1314_run0 := by decide +kernel

private def box17503_8_gram1314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1314_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_8_gram1314_run8 : Option (Grid 11) := box17503_8_gram1314_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1314_run8_eq : (box17503_8_gram1314_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_8_gram1314_run8 := by decide +kernel

private theorem box17503_8_gram1314_run : box17503_8_gram1310_right.bind (run row17503Orientation.signs 9 0x903184a554a1938191a851a8504340a1a081) = box17503_8_gram1314_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903184a554a1938191a851a8504340a1a081 box17503_8_gram1314_run0_eq (box17503_8_gram1314_run8_eq)

private def box17503_8_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1314_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram1314_left : Option (Grid 11) := box17503_8_gram1314_leftRows.map Grid.ofRows
private theorem box17503_8_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1314_run8 0 0 1 8 (136899671002453) false = box17503_8_gram1314_left := by decide +kernel

private def box17503_8_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1314_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram1314_right : Option (Grid 11) := box17503_8_gram1314_rightRows.map Grid.ofRows
private theorem box17503_8_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1314_run8 0 0 1 8 (136899671002453) true = box17503_8_gram1314_right := by decide +kernel

private def box17503_8_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1314_left.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a9439543438182a0a25050a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1315_run0 : Option (Grid 11) := box17503_8_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1315_run0_eq : (box17503_8_gram1314_left.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a9439543438182a0a25050a884a1a3819381a0818031)) = box17503_8_gram1315_run0 := by decide +kernel

private def box17503_8_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1315_run0.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a94395434381))).map Grid.toRows)
private def box17503_8_gram1315_run8 : Option (Grid 11) := box17503_8_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1315_run8_eq : (box17503_8_gram1315_run0.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a94395434381)) = box17503_8_gram1315_run8 := by decide +kernel

private def box17503_8_gram1315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1315_run8.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a0))).map Grid.toRows)
private def box17503_8_gram1315_run16 : Option (Grid 11) := box17503_8_gram1315_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1315_run16_eq : (box17503_8_gram1315_run8.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a0)) = box17503_8_gram1315_run16 := by decide +kernel

private def box17503_8_gram1315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1315_run16.bind (run row17503Orientation.signs 6 0xa92191802130a920321032a9))).map Grid.toRows)
private def box17503_8_gram1315_run24 : Option (Grid 11) := box17503_8_gram1315_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1315_run24_eq : (box17503_8_gram1315_run16.bind (run row17503Orientation.signs 6 0xa92191802130a920321032a9)) = box17503_8_gram1315_run24 := by decide +kernel

private theorem box17503_8_gram1315_run : box17503_8_gram1314_left.bind (run row17503Orientation.signs 30 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a9439543438182a0a25050a884a1a3819381a0818031) = box17503_8_gram1315_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a9439543438182a0a25050a884a1a3819381a0818031 box17503_8_gram1315_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a94395434381 box17503_8_gram1315_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a0 box17503_8_gram1315_run16_eq (box17503_8_gram1315_run24_eq)))

def box17503_8_gram1315 : Tree 11 := .close 30 0xa92191802130a920321032a993a8a28591a4a943905292a1908182a021a095a893a8a28591a4a9439543438182a0a25050a884a1a3819381a0818031
private theorem box17503_8_gram1315_checked : box17503_8_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1314_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1315_run (by decide +kernel)

private def box17503_8_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1314_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a851a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram1316_run0 : Option (Grid 11) := box17503_8_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1316_run0_eq : (box17503_8_gram1314_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a851a850a891a484a1a981a381a0818031)) = box17503_8_gram1316_run0 := by decide +kernel

private def box17503_8_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1316_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a8))).map Grid.toRows)
private def box17503_8_gram1316_run8 : Option (Grid 11) := box17503_8_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1316_run8_eq : (box17503_8_gram1316_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a8)) = box17503_8_gram1316_run8 := by decide +kernel

private def box17503_8_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1316_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a0))).map Grid.toRows)
private def box17503_8_gram1316_run16 : Option (Grid 11) := box17503_8_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1316_run16_eq : (box17503_8_gram1316_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a0)) = box17503_8_gram1316_run16 := by decide +kernel

private def box17503_8_gram1316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1316_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a8))).map Grid.toRows)
private def box17503_8_gram1316_run24 : Option (Grid 11) := box17503_8_gram1316_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1316_run24_eq : (box17503_8_gram1316_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a941a2809180213093a832a8)) = box17503_8_gram1316_run24 := by decide +kernel

private def box17503_8_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1316_run24.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_8_gram1316_run32 : Option (Grid 11) := box17503_8_gram1316_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1316_run32_eq : (box17503_8_gram1316_run24.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_8_gram1316_run32 := by decide +kernel

private theorem box17503_8_gram1316_run : box17503_8_gram1314_right.bind (run row17503Orientation.signs 35 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a851a850a891a484a1a981a381a0818031) = box17503_8_gram1316_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a851a850a891a484a1a981a381a0818031 box17503_8_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a8 box17503_8_gram1316_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a0 box17503_8_gram1316_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a28591a4a941a2809180213093a832a8 box17503_8_gram1316_run24_eq (box17503_8_gram1316_run32_eq))))

def box17503_8_gram1316 : Tree 11 := .close 35 0x321032a921a9a28591a4a941a2809180213093a832a88295a285928591a4905292a1908182a095a8a943954393814381a251215091a851a850a891a484a1a981a381a0818031
private theorem box17503_8_gram1316_checked : box17503_8_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1314_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1316_run (by decide +kernel)

def box17503_8_gram1314 : Tree 11 := .split 9 0x903184a554a1938191a851a8504340a1a081 1 8 (136899671002453) box17503_8_gram1315 box17503_8_gram1316
private theorem box17503_8_gram1314_checked : box17503_8_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1310_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1314_run box17503_8_gram1314_left_eq box17503_8_gram1314_right_eq box17503_8_gram1315_checked box17503_8_gram1316_checked

def box17503_8_gram1310 : Tree 11 := .split 13 0x54a191a451a454a1a9819381438153a851a891a451a4a371a031 8 10 (-84480884863233) box17503_8_gram1311 box17503_8_gram1314
private theorem box17503_8_gram1310_checked : box17503_8_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1302_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1310_run box17503_8_gram1310_left_eq box17503_8_gram1310_right_eq box17503_8_gram1311_checked box17503_8_gram1314_checked

def box17503_8_gram1302 : Tree 11 := .split 1 0x8031 1 10 (160217974637284) box17503_8_gram1303 box17503_8_gram1310
private theorem box17503_8_gram1302_checked : box17503_8_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1290_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1302_run box17503_8_gram1302_left_eq box17503_8_gram1302_right_eq box17503_8_gram1303_checked box17503_8_gram1310_checked

def box17503_8_gram1290 : Tree 11 := .split 0 0x0 1 8 (124662301298082) box17503_8_gram1291 box17503_8_gram1302
theorem box17503_8_gram1290_checked : box17503_8_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1289_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1290_run box17503_8_gram1290_left_eq box17503_8_gram1290_right_eq box17503_8_gram1291_checked box17503_8_gram1302_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
