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
private def box17503_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram293_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_13_gram294_run0 : Option (Grid 11) := box17503_13_gram294_run0Rows.map Grid.ofRows
private theorem box17503_13_gram294_run0_eq : (box17503_13_gram293_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_13_gram294_run0 := by decide +kernel

private theorem box17503_13_gram294_run : box17503_13_gram293_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_13_gram294_run0 :=
  box17503_13_gram294_run0_eq

private def box17503_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram294_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram294_left : Option (Grid 11) := box17503_13_gram294_leftRows.map Grid.ofRows
private theorem box17503_13_gram294_left_eq : splitChild? row17503Orientation.signs box17503_13_gram294_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram294_left := by decide +kernel

private def box17503_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram294_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram294_right : Option (Grid 11) := box17503_13_gram294_rightRows.map Grid.ofRows
private theorem box17503_13_gram294_right_eq : splitChild? row17503Orientation.signs box17503_13_gram294_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram294_right := by decide +kernel

private def box17503_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram294_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_13_gram295_run0 : Option (Grid 11) := box17503_13_gram295_run0Rows.map Grid.ofRows
private theorem box17503_13_gram295_run0_eq : (box17503_13_gram294_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_13_gram295_run0 := by decide +kernel

private theorem box17503_13_gram295_run : box17503_13_gram294_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_13_gram295_run0 :=
  box17503_13_gram295_run0_eq

private def box17503_13_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram295_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram295_left : Option (Grid 11) := box17503_13_gram295_leftRows.map Grid.ofRows
private theorem box17503_13_gram295_left_eq : splitChild? row17503Orientation.signs box17503_13_gram295_run0 0 0 1 8 (128102879811978) false = box17503_13_gram295_left := by decide +kernel

private def box17503_13_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram295_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram295_right : Option (Grid 11) := box17503_13_gram295_rightRows.map Grid.ofRows
private theorem box17503_13_gram295_right_eq : splitChild? row17503Orientation.signs box17503_13_gram295_run0 0 0 1 8 (128102879811978) true = box17503_13_gram295_right := by decide +kernel

private def box17503_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram295_left.bind (run row17503Orientation.signs 7 0x904175a851a85183408187318031))).map Grid.toRows)
private def box17503_13_gram296_run0 : Option (Grid 11) := box17503_13_gram296_run0Rows.map Grid.ofRows
private theorem box17503_13_gram296_run0_eq : (box17503_13_gram295_left.bind (run row17503Orientation.signs 7 0x904175a851a85183408187318031)) = box17503_13_gram296_run0 := by decide +kernel

private theorem box17503_13_gram296_run : box17503_13_gram295_left.bind (run row17503Orientation.signs 7 0x904175a851a85183408187318031) = box17503_13_gram296_run0 :=
  box17503_13_gram296_run0_eq

private def box17503_13_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram296_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram296_left : Option (Grid 11) := box17503_13_gram296_leftRows.map Grid.ofRows
private theorem box17503_13_gram296_left_eq : splitChild? row17503Orientation.signs box17503_13_gram296_run0 0 0 1 10 (64079977208826) false = box17503_13_gram296_left := by decide +kernel

private def box17503_13_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram296_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram296_right : Option (Grid 11) := box17503_13_gram296_rightRows.map Grid.ofRows
private theorem box17503_13_gram296_right_eq : splitChild? row17503Orientation.signs box17503_13_gram296_run0 0 0 1 10 (64079977208826) true = box17503_13_gram296_right := by decide +kernel

private def box17503_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram296_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a285918490847183708387a175a184a182a1a081a251))).map Grid.toRows)
private def box17503_13_gram297_run0 : Option (Grid 11) := box17503_13_gram297_run0Rows.map Grid.ofRows
private theorem box17503_13_gram297_run0_eq : (box17503_13_gram296_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a285918490847183708387a175a184a182a1a081a251)) = box17503_13_gram297_run0 := by decide +kernel

private def box17503_13_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram297_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a28591849084))).map Grid.toRows)
private def box17503_13_gram297_run8 : Option (Grid 11) := box17503_13_gram297_run8Rows.map Grid.ofRows
private theorem box17503_13_gram297_run8_eq : (box17503_13_gram297_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a28591849084)) = box17503_13_gram297_run8 := by decide +kernel

private def box17503_13_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram297_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a19781a25182a0))).map Grid.toRows)
private def box17503_13_gram297_run16 : Option (Grid 11) := box17503_13_gram297_run16Rows.map Grid.ofRows
private theorem box17503_13_gram297_run16_eq : (box17503_13_gram297_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285728592a19781a25182a0)) = box17503_13_gram297_run16 := by decide +kernel

private def box17503_13_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram297_run16.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_13_gram297_run24 : Option (Grid 11) := box17503_13_gram297_run24Rows.map Grid.ofRows
private theorem box17503_13_gram297_run24_eq : (box17503_13_gram297_run16.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_13_gram297_run24 := by decide +kernel

private theorem box17503_13_gram297_run : box17503_13_gram296_left.bind (run row17503Orientation.signs 26 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a285918490847183708387a175a184a182a1a081a251) = box17503_13_gram297_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a285918490847183708387a175a184a182a1a081a251 box17503_13_gram297_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a28591849084 box17503_13_gram297_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a772969276a285728592a19781a25182a0 box17503_13_gram297_run16_eq (box17503_13_gram297_run24_eq)))

def box17503_13_gram297 : Tree 11 := .close 26 0x21a921a772969276a285728592a19781a25182a021a0a98021a85187a087a285918490847183708387a175a184a182a1a081a251
private theorem box17503_13_gram297_checked : box17503_13_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram296_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram297_run (by decide +kernel)

private def box17503_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram296_right.bind (run row17503Orientation.signs 8 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031518791847183708387a175a184a1a081))).map Grid.toRows)
private def box17503_13_gram298_run0 : Option (Grid 11) := box17503_13_gram298_run0Rows.map Grid.ofRows
private theorem box17503_13_gram298_run0_eq : (box17503_13_gram296_right.bind (run row17503Orientation.signs 8 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031518791847183708387a175a184a1a081)) = box17503_13_gram298_run0 := by decide +kernel

private def box17503_13_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram298_run0.bind (run row17503Orientation.signs 8 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031))).map Grid.toRows)
private def box17503_13_gram298_run8 : Option (Grid 11) := box17503_13_gram298_run8Rows.map Grid.ofRows
private theorem box17503_13_gram298_run8_eq : (box17503_13_gram298_run0.bind (run row17503Orientation.signs 8 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031)) = box17503_13_gram298_run8 := by decide +kernel

private def box17503_13_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram298_run8.bind (run row17503Orientation.signs 8 0xa42042989276a285728592a184a082a042a021a0a980))).map Grid.toRows)
private def box17503_13_gram298_run16 : Option (Grid 11) := box17503_13_gram298_run16Rows.map Grid.ofRows
private theorem box17503_13_gram298_run16_eq : (box17503_13_gram298_run8.bind (run row17503Orientation.signs 8 0xa42042989276a285728592a184a082a042a021a0a980)) = box17503_13_gram298_run16 := by decide +kernel

private def box17503_13_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram298_run16.bind (run row17503Orientation.signs 3 0xa42042989276))).map Grid.toRows)
private def box17503_13_gram298_run24 : Option (Grid 11) := box17503_13_gram298_run24Rows.map Grid.ofRows
private theorem box17503_13_gram298_run24_eq : (box17503_13_gram298_run16.bind (run row17503Orientation.signs 3 0xa42042989276)) = box17503_13_gram298_run24 := by decide +kernel

private theorem box17503_13_gram298_run : box17503_13_gram296_right.bind (run row17503Orientation.signs 27 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031518791847183708387a175a184a1a081) = box17503_13_gram298_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031518791847183708387a175a184a1a081 box17503_13_gram298_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031 box17503_13_gram298_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa42042989276a285728592a184a082a042a021a0a980 box17503_13_gram298_run16_eq (box17503_13_gram298_run24_eq)))

def box17503_13_gram298 : Tree 11 := .close 27 0xa42042989276a285728592a184a082a042a021a0a980a087a28582a197814081a25187317031518791847183708387a175a184a1a081
private theorem box17503_13_gram298_checked : box17503_13_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram296_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram298_run (by decide +kernel)

def box17503_13_gram296 : Tree 11 := .split 7 0x904175a851a85183408187318031 1 10 (64079977208826) box17503_13_gram297 box17503_13_gram298
private theorem box17503_13_gram296_checked : box17503_13_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram295_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram296_run box17503_13_gram296_left_eq box17503_13_gram296_right_eq box17503_13_gram297_checked box17503_13_gram298_checked

private def box17503_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram295_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram299_run0 : Option (Grid 11) := box17503_13_gram299_run0Rows.map Grid.ofRows
private theorem box17503_13_gram299_run0_eq : (box17503_13_gram295_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram299_run0 := by decide +kernel

private theorem box17503_13_gram299_run : box17503_13_gram295_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram299_run0 :=
  box17503_13_gram299_run0_eq

private def box17503_13_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram299_run0 0 0 1 10 (64079977208826) false).map Grid.toRows)
private def box17503_13_gram299_left : Option (Grid 11) := box17503_13_gram299_leftRows.map Grid.ofRows
private theorem box17503_13_gram299_left_eq : splitChild? row17503Orientation.signs box17503_13_gram299_run0 0 0 1 10 (64079977208826) false = box17503_13_gram299_left := by decide +kernel

private def box17503_13_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram299_run0 0 0 1 10 (64079977208826) true).map Grid.toRows)
private def box17503_13_gram299_right : Option (Grid 11) := box17503_13_gram299_rightRows.map Grid.ofRows
private theorem box17503_13_gram299_right_eq : splitChild? row17503Orientation.signs box17503_13_gram299_run0 0 0 1 10 (64079977208826) true = box17503_13_gram299_right := by decide +kernel

private def box17503_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram299_left.bind (run row17503Orientation.signs 8 0xa251518775a1904151a8518787a175a1408151a075a851a850a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_13_gram300_run0 : Option (Grid 11) := box17503_13_gram300_run0Rows.map Grid.ofRows
private theorem box17503_13_gram300_run0_eq : (box17503_13_gram299_left.bind (run row17503Orientation.signs 8 0xa251518775a1904151a8518787a175a1408151a075a851a850a887a384a1a381a081a371)) = box17503_13_gram300_run0 := by decide +kernel

private def box17503_13_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram300_run0.bind (run row17503Orientation.signs 8 0xa251518775a1904151a8518787a175a1408151a0))).map Grid.toRows)
private def box17503_13_gram300_run8 : Option (Grid 11) := box17503_13_gram300_run8Rows.map Grid.ofRows
private theorem box17503_13_gram300_run8_eq : (box17503_13_gram300_run0.bind (run row17503Orientation.signs 8 0xa251518775a1904151a8518787a175a1408151a0)) = box17503_13_gram300_run8 := by decide +kernel

private def box17503_13_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram300_run8.bind (run row17503Orientation.signs 2 0xa2515187))).map Grid.toRows)
private def box17503_13_gram300_run16 : Option (Grid 11) := box17503_13_gram300_run16Rows.map Grid.ofRows
private theorem box17503_13_gram300_run16_eq : (box17503_13_gram300_run8.bind (run row17503Orientation.signs 2 0xa2515187)) = box17503_13_gram300_run16 := by decide +kernel

private theorem box17503_13_gram300_run : box17503_13_gram299_left.bind (run row17503Orientation.signs 18 0xa251518775a1904151a8518787a175a1408151a075a851a850a887a384a1a381a081a371) = box17503_13_gram300_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa251518775a1904151a8518787a175a1408151a075a851a850a887a384a1a381a081a371 box17503_13_gram300_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa251518775a1904151a8518787a175a1408151a0 box17503_13_gram300_run8_eq (box17503_13_gram300_run16_eq))

private def box17503_13_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram300_run16 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram300_left : Option (Grid 11) := box17503_13_gram300_leftRows.map Grid.ofRows
private theorem box17503_13_gram300_left_eq : splitChild? row17503Orientation.signs box17503_13_gram300_run16 0 0 8 10 (-138346814106351) false = box17503_13_gram300_left := by decide +kernel

private def box17503_13_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram300_run16 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram300_right : Option (Grid 11) := box17503_13_gram300_rightRows.map Grid.ofRows
private theorem box17503_13_gram300_right_eq : splitChild? row17503Orientation.signs box17503_13_gram300_run16 0 0 8 10 (-138346814106351) true = box17503_13_gram300_right := by decide +kernel

private def box17503_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram300_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a98051a882a59184904384a14381a08184a0))).map Grid.toRows)
private def box17503_13_gram301_run0 : Option (Grid 11) := box17503_13_gram301_run0Rows.map Grid.ofRows
private theorem box17503_13_gram301_run0_eq : (box17503_13_gram300_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a98051a882a59184904384a14381a08184a0)) = box17503_13_gram301_run0 := by decide +kernel

private def box17503_13_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram301_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a980))).map Grid.toRows)
private def box17503_13_gram301_run8 : Option (Grid 11) := box17503_13_gram301_run8Rows.map Grid.ofRows
private theorem box17503_13_gram301_run8_eq : (box17503_13_gram301_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a980)) = box17503_13_gram301_run8 := by decide +kernel

private def box17503_13_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram301_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a92142a021802130321021a932a84298))).map Grid.toRows)
private def box17503_13_gram301_run16 : Option (Grid 11) := box17503_13_gram301_run16Rows.map Grid.ofRows
private theorem box17503_13_gram301_run16_eq : (box17503_13_gram301_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a92142a021802130321021a932a84298)) = box17503_13_gram301_run16 := by decide +kernel

private def box17503_13_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram301_run16.bind (run row17503Orientation.signs 4 0xa192a94292a142a1))).map Grid.toRows)
private def box17503_13_gram301_run24 : Option (Grid 11) := box17503_13_gram301_run24Rows.map Grid.ofRows
private theorem box17503_13_gram301_run24_eq : (box17503_13_gram301_run16.bind (run row17503Orientation.signs 4 0xa192a94292a142a1)) = box17503_13_gram301_run24 := by decide +kernel

private theorem box17503_13_gram301_run : box17503_13_gram300_left.bind (run row17503Orientation.signs 28 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a98051a882a59184904384a14381a08184a0) = box17503_13_gram301_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a98051a882a59184904384a14381a08184a0 box17503_13_gram301_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a980 box17503_13_gram301_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa192a94292a142a1a92142a021802130321021a932a84298 box17503_13_gram301_run16_eq (box17503_13_gram301_run24_eq)))

def box17503_13_gram301 : Tree 11 := .close 28 0xa192a94292a142a1a92142a021802130321021a932a84298927672a5a28597a175a182a021a0a98051a882a59184904384a14381a08184a0
private theorem box17503_13_gram301_checked : box17503_13_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram300_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram301_run (by decide +kernel)

private def box17503_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram300_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a05187a087a285a9849184708387a184a182a0))).map Grid.toRows)
private def box17503_13_gram302_run0 : Option (Grid 11) := box17503_13_gram302_run0Rows.map Grid.ofRows
private theorem box17503_13_gram302_run0_eq : (box17503_13_gram300_right.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a05187a087a285a9849184708387a184a182a0)) = box17503_13_gram302_run0 := by decide +kernel

private def box17503_13_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram302_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a05187))).map Grid.toRows)
private def box17503_13_gram302_run8 : Option (Grid 11) := box17503_13_gram302_run8Rows.map Grid.ofRows
private theorem box17503_13_gram302_run8_eq : (box17503_13_gram302_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a05187)) = box17503_13_gram302_run8 := by decide +kernel

private def box17503_13_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram302_run8.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_13_gram302_run16 : Option (Grid 11) := box17503_13_gram302_run16Rows.map Grid.ofRows
private theorem box17503_13_gram302_run16_eq : (box17503_13_gram302_run8.bind (run row17503Orientation.signs 1 0x7296)) = box17503_13_gram302_run16 := by decide +kernel

private theorem box17503_13_gram302_run : box17503_13_gram300_right.bind (run row17503Orientation.signs 17 0x7296728575a192a19781a25182a021a05187a087a285a9849184708387a184a182a0) = box17503_13_gram302_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x7296728575a192a19781a25182a021a05187a087a285a9849184708387a184a182a0 box17503_13_gram302_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x7296728575a192a19781a25182a021a05187 box17503_13_gram302_run8_eq (box17503_13_gram302_run16_eq))

def box17503_13_gram302 : Tree 11 := .close 17 0x7296728575a192a19781a25182a021a05187a087a285a9849184708387a184a182a0
private theorem box17503_13_gram302_checked : box17503_13_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram300_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram302_run (by decide +kernel)

def box17503_13_gram300 : Tree 11 := .split 18 0xa251518775a1904151a8518787a175a1408151a075a851a850a887a384a1a381a081a371 8 10 (-138346814106351) box17503_13_gram301 box17503_13_gram302
private theorem box17503_13_gram300_checked : box17503_13_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram299_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram300_run box17503_13_gram300_left_eq box17503_13_gram300_right_eq box17503_13_gram301_checked box17503_13_gram302_checked

private def box17503_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram299_right.bind (run row17503Orientation.signs 3 0x51a050a8a081))).map Grid.toRows)
private def box17503_13_gram303_run0 : Option (Grid 11) := box17503_13_gram303_run0Rows.map Grid.ofRows
private theorem box17503_13_gram303_run0_eq : (box17503_13_gram299_right.bind (run row17503Orientation.signs 3 0x51a050a8a081)) = box17503_13_gram303_run0 := by decide +kernel

private theorem box17503_13_gram303_run : box17503_13_gram299_right.bind (run row17503Orientation.signs 3 0x51a050a8a081) = box17503_13_gram303_run0 :=
  box17503_13_gram303_run0_eq

private def box17503_13_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram303_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram303_left : Option (Grid 11) := box17503_13_gram303_leftRows.map Grid.ofRows
private theorem box17503_13_gram303_left_eq : splitChild? row17503Orientation.signs box17503_13_gram303_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram303_left := by decide +kernel

private def box17503_13_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram303_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram303_right : Option (Grid 11) := box17503_13_gram303_rightRows.map Grid.ofRows
private theorem box17503_13_gram303_right_eq : splitChild? row17503Orientation.signs box17503_13_gram303_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram303_right := by decide +kernel

private def box17503_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram303_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081))).map Grid.toRows)
private def box17503_13_gram304_run0 : Option (Grid 11) := box17503_13_gram304_run0Rows.map Grid.ofRows
private theorem box17503_13_gram304_run0_eq : (box17503_13_gram303_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081)) = box17503_13_gram304_run0 := by decide +kernel

private def box17503_13_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram304_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a980))).map Grid.toRows)
private def box17503_13_gram304_run8 : Option (Grid 11) := box17503_13_gram304_run8Rows.map Grid.ofRows
private theorem box17503_13_gram304_run8_eq : (box17503_13_gram304_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a980)) = box17503_13_gram304_run8 := by decide +kernel

private def box17503_13_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram304_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a285a082))).map Grid.toRows)
private def box17503_13_gram304_run16 : Option (Grid 11) := box17503_13_gram304_run16Rows.map Grid.ofRows
private theorem box17503_13_gram304_run16_eq : (box17503_13_gram304_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a285a082)) = box17503_13_gram304_run16 := by decide +kernel

private theorem box17503_13_gram304_run : box17503_13_gram303_left.bind (run row17503Orientation.signs 21 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081) = box17503_13_gram304_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081 box17503_13_gram304_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a980 box17503_13_gram304_run8_eq (box17503_13_gram304_run16_eq))

def box17503_13_gram304 : Tree 11 := .close 21 0xa21021a99276a285a08272a182a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081
private theorem box17503_13_gram304_checked : box17503_13_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram303_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram304_run (by decide +kernel)

private def box17503_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram303_right.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a097814081a25151a8918487a184a1a081))).map Grid.toRows)
private def box17503_13_gram305_run0 : Option (Grid 11) := box17503_13_gram305_run0Rows.map Grid.ofRows
private theorem box17503_13_gram305_run0_eq : (box17503_13_gram303_right.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a097814081a25151a8918487a184a1a081)) = box17503_13_gram305_run0 := by decide +kernel

private def box17503_13_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram305_run0.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a0))).map Grid.toRows)
private def box17503_13_gram305_run8 : Option (Grid 11) := box17503_13_gram305_run8Rows.map Grid.ofRows
private theorem box17503_13_gram305_run8_eq : (box17503_13_gram305_run0.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a0)) = box17503_13_gram305_run8 := by decide +kernel

private def box17503_13_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram305_run8.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a182a042a021a0))).map Grid.toRows)
private def box17503_13_gram305_run16 : Option (Grid 11) := box17503_13_gram305_run16Rows.map Grid.ofRows
private theorem box17503_13_gram305_run16_eq : (box17503_13_gram305_run8.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a182a042a021a0)) = box17503_13_gram305_run16 := by decide +kernel

private def box17503_13_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram305_run16.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_13_gram305_run24 : Option (Grid 11) := box17503_13_gram305_run24Rows.map Grid.ofRows
private theorem box17503_13_gram305_run24_eq : (box17503_13_gram305_run16.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_13_gram305_run24 := by decide +kernel

private theorem box17503_13_gram305_run : box17503_13_gram303_right.bind (run row17503Orientation.signs 27 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a097814081a25151a8918487a184a1a081) = box17503_13_gram305_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a097814081a25151a8918487a184a1a081 box17503_13_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a0 box17503_13_gram305_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a2858294219491a292a142a182a042a021a0 box17503_13_gram305_run16_eq (box17503_13_gram305_run24_eq)))

def box17503_13_gram305 : Tree 11 := .close 27 0x21a77296a2858294219491a292a142a182a042a021a0a98042989276a285728575a1904182a097814081a25151a8918487a184a1a081
private theorem box17503_13_gram305_checked : box17503_13_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram303_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram305_run (by decide +kernel)

def box17503_13_gram303 : Tree 11 := .split 3 0x51a050a8a081 8 10 (-138346814106351) box17503_13_gram304 box17503_13_gram305
private theorem box17503_13_gram303_checked : box17503_13_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram299_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram303_run box17503_13_gram303_left_eq box17503_13_gram303_right_eq box17503_13_gram304_checked box17503_13_gram305_checked

def box17503_13_gram299 : Tree 11 := .split 1 0x8031 1 10 (64079977208826) box17503_13_gram300 box17503_13_gram303
private theorem box17503_13_gram299_checked : box17503_13_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram295_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram299_run box17503_13_gram299_left_eq box17503_13_gram299_right_eq box17503_13_gram300_checked box17503_13_gram303_checked

def box17503_13_gram295 : Tree 11 := .split 2 0x53a882a5 1 8 (128102879811978) box17503_13_gram296 box17503_13_gram299
private theorem box17503_13_gram295_checked : box17503_13_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram294_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram295_run box17503_13_gram295_left_eq box17503_13_gram295_right_eq box17503_13_gram296_checked box17503_13_gram299_checked

private def box17503_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram294_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_13_gram306_run0 : Option (Grid 11) := box17503_13_gram306_run0Rows.map Grid.ofRows
private theorem box17503_13_gram306_run0_eq : (box17503_13_gram294_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_13_gram306_run0 := by decide +kernel

private theorem box17503_13_gram306_run : box17503_13_gram294_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_13_gram306_run0 :=
  box17503_13_gram306_run0_eq

private def box17503_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram306_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram306_left : Option (Grid 11) := box17503_13_gram306_leftRows.map Grid.ofRows
private theorem box17503_13_gram306_left_eq : splitChild? row17503Orientation.signs box17503_13_gram306_run0 0 0 1 8 (128102879811978) false = box17503_13_gram306_left := by decide +kernel

private def box17503_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram306_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram306_right : Option (Grid 11) := box17503_13_gram306_rightRows.map Grid.ofRows
private theorem box17503_13_gram306_right_eq : splitChild? row17503Orientation.signs box17503_13_gram306_run0 0 0 1 8 (128102879811978) true = box17503_13_gram306_right := by decide +kernel

private def box17503_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram306_left.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a887a3518350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_13_gram307_run0 : Option (Grid 11) := box17503_13_gram307_run0Rows.map Grid.ofRows
private theorem box17503_13_gram307_run0_eq : (box17503_13_gram306_left.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a887a3518350a284a1a381a08187318031)) = box17503_13_gram307_run0 := by decide +kernel

private def box17503_13_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram307_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a8))).map Grid.toRows)
private def box17503_13_gram307_run8 : Option (Grid 11) := box17503_13_gram307_run8Rows.map Grid.ofRows
private theorem box17503_13_gram307_run8_eq : (box17503_13_gram307_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a8)) = box17503_13_gram307_run8 := by decide +kernel

private def box17503_13_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram307_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873182a0a25051a850a8))).map Grid.toRows)
private def box17503_13_gram307_run16 : Option (Grid 11) := box17503_13_gram307_run16Rows.map Grid.ofRows
private theorem box17503_13_gram307_run16_eq : (box17503_13_gram307_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a154a197817481873182a0a25051a850a8)) = box17503_13_gram307_run16 := by decide +kernel

private def box17503_13_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram307_run16.bind (run row17503Orientation.signs 5 0x927692857285957475a1))).map Grid.toRows)
private def box17503_13_gram307_run24 : Option (Grid 11) := box17503_13_gram307_run24Rows.map Grid.ofRows
private theorem box17503_13_gram307_run24_eq : (box17503_13_gram307_run16.bind (run row17503Orientation.signs 5 0x927692857285957475a1)) = box17503_13_gram307_run24 := by decide +kernel

private theorem box17503_13_gram307_run : box17503_13_gram306_left.bind (run row17503Orientation.signs 29 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a887a3518350a284a1a381a08187318031) = box17503_13_gram307_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a887a3518350a284a1a381a08187318031 box17503_13_gram307_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a8 box17503_13_gram307_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927692857285957475a154a197817481873182a0a25051a850a8 box17503_13_gram307_run16_eq (box17503_13_gram307_run24_eq)))

def box17503_13_gram307 : Tree 11 := .close 29 0x927692857285957475a154a197817481873182a0a25051a850a8a1875187a08791847183817387a170a887a3518350a284a1a381a08187318031
private theorem box17503_13_gram307_checked : box17503_13_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram306_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram307_run (by decide +kernel)

private def box17503_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram306_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a85183904343814081904153a884a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram308_run0 : Option (Grid 11) := box17503_13_gram308_run0Rows.map Grid.ofRows
private theorem box17503_13_gram308_run0_eq : (box17503_13_gram306_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a85183904343814081904153a884a1a381a0818031)) = box17503_13_gram308_run0 := by decide +kernel

private def box17503_13_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram308_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a851839043))).map Grid.toRows)
private def box17503_13_gram308_run8 : Option (Grid 11) := box17503_13_gram308_run8Rows.map Grid.ofRows
private theorem box17503_13_gram308_run8_eq : (box17503_13_gram308_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a851839043)) = box17503_13_gram308_run8 := by decide +kernel

private def box17503_13_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram308_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a087))).map Grid.toRows)
private def box17503_13_gram308_run16 : Option (Grid 11) := box17503_13_gram308_run16Rows.map Grid.ofRows
private theorem box17503_13_gram308_run16_eq : (box17503_13_gram308_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a087)) = box17503_13_gram308_run16 := by decide +kernel

private def box17503_13_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram308_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285))).map Grid.toRows)
private def box17503_13_gram308_run24 : Option (Grid 11) := box17503_13_gram308_run24Rows.map Grid.ofRows
private theorem box17503_13_gram308_run24_eq : (box17503_13_gram308_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a92142a021a0a98042989276a285)) = box17503_13_gram308_run24 := by decide +kernel

private def box17503_13_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram308_run24.bind (run row17503Orientation.signs 2 0xa94292a1))).map Grid.toRows)
private def box17503_13_gram308_run32 : Option (Grid 11) := box17503_13_gram308_run32Rows.map Grid.ofRows
private theorem box17503_13_gram308_run32_eq : (box17503_13_gram308_run24.bind (run row17503Orientation.signs 2 0xa94292a1)) = box17503_13_gram308_run32 := by decide +kernel

private theorem box17503_13_gram308_run : box17503_13_gram306_right.bind (run row17503Orientation.signs 34 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a85183904343814081904153a884a1a381a0818031) = box17503_13_gram308_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a85183904343814081904153a884a1a381a0818031 box17503_13_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a851839043 box17503_13_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a087 box17503_13_gram308_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa94292a142a1a92142a021a0a98042989276a285 box17503_13_gram308_run24_eq (box17503_13_gram308_run32_eq))))

def box17503_13_gram308 : Tree 11 := .close 34 0xa94292a142a1a92142a021a0a98042989276a285728575a1978182a0a25184a05187a0877183708387a187a575a151a85183904343814081904153a884a1a381a0818031
private theorem box17503_13_gram308_checked : box17503_13_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram306_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram308_run (by decide +kernel)

def box17503_13_gram306 : Tree 11 := .split 1 0x75a8 1 8 (128102879811978) box17503_13_gram307 box17503_13_gram308
private theorem box17503_13_gram306_checked : box17503_13_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram294_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram306_run box17503_13_gram306_left_eq box17503_13_gram306_right_eq box17503_13_gram307_checked box17503_13_gram308_checked

def box17503_13_gram294 : Tree 11 := .split 3 0xa041408184a1 8 10 (-125969007956764) box17503_13_gram295 box17503_13_gram306
theorem box17503_13_gram294_checked : box17503_13_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram294_run box17503_13_gram294_left_eq box17503_13_gram294_right_eq box17503_13_gram295_checked box17503_13_gram306_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
