module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram771_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram785_run0 : Option (Grid 11) := box17503_2_gram785_run0Rows.map Grid.ofRows
private theorem box17503_2_gram785_run0_eq : (box17503_2_gram771_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram785_run0 := by decide +kernel

private theorem box17503_2_gram785_run : box17503_2_gram771_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram785_run0 :=
  box17503_2_gram785_run0_eq

private def box17503_2_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram785_run0 0 0 8 10 (-14746568900761) false).map Grid.toRows)
private def box17503_2_gram785_left : Option (Grid 11) := box17503_2_gram785_leftRows.map Grid.ofRows
private theorem box17503_2_gram785_left_eq : splitChild? row17503Orientation.signs box17503_2_gram785_run0 0 0 8 10 (-14746568900761) false = box17503_2_gram785_left := by decide +kernel

private def box17503_2_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram785_run0 0 0 8 10 (-14746568900761) true).map Grid.toRows)
private def box17503_2_gram785_right : Option (Grid 11) := box17503_2_gram785_rightRows.map Grid.ofRows
private theorem box17503_2_gram785_right_eq : splitChild? row17503Orientation.signs box17503_2_gram785_run0 0 0 8 10 (-14746568900761) true = box17503_2_gram785_right := by decide +kernel

private theorem box17503_2_gram786_run : box17503_2_gram785_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram785_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram785_left

private def box17503_2_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram785_left 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram786_left : Option (Grid 11) := box17503_2_gram786_leftRows.map Grid.ofRows
private theorem box17503_2_gram786_left_eq : splitChild? row17503Orientation.signs box17503_2_gram785_left 0 0 1 10 (118038431887946) false = box17503_2_gram786_left := by decide +kernel

private def box17503_2_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram785_left 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram786_right : Option (Grid 11) := box17503_2_gram786_rightRows.map Grid.ofRows
private theorem box17503_2_gram786_right_eq : splitChild? row17503Orientation.signs box17503_2_gram785_left 0 0 1 10 (118038431887946) true = box17503_2_gram786_right := by decide +kernel

private def box17503_2_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram786_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram787_run0 : Option (Grid 11) := box17503_2_gram787_run0Rows.map Grid.ofRows
private theorem box17503_2_gram787_run0_eq : (box17503_2_gram786_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram787_run0 := by decide +kernel

private theorem box17503_2_gram787_run : box17503_2_gram786_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram787_run0 :=
  box17503_2_gram787_run0_eq

private def box17503_2_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram787_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram787_left : Option (Grid 11) := box17503_2_gram787_leftRows.map Grid.ofRows
private theorem box17503_2_gram787_left_eq : splitChild? row17503Orientation.signs box17503_2_gram787_run0 0 0 1 8 (170531361739392) false = box17503_2_gram787_left := by decide +kernel

private def box17503_2_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram787_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram787_right : Option (Grid 11) := box17503_2_gram787_rightRows.map Grid.ofRows
private theorem box17503_2_gram787_right_eq : splitChild? row17503Orientation.signs box17503_2_gram787_run0 0 0 1 8 (170531361739392) true = box17503_2_gram787_right := by decide +kernel

private def box17503_2_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram787_left.bind (run row17503Orientation.signs 8 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a853a871a8918487a3918384a1a3819381))).map Grid.toRows)
private def box17503_2_gram788_run0 : Option (Grid 11) := box17503_2_gram788_run0Rows.map Grid.ofRows
private theorem box17503_2_gram788_run0_eq : (box17503_2_gram787_left.bind (run row17503Orientation.signs 8 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a853a871a8918487a3918384a1a3819381)) = box17503_2_gram788_run0 := by decide +kernel

private def box17503_2_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram788_run0.bind (run row17503Orientation.signs 8 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a8))).map Grid.toRows)
private def box17503_2_gram788_run8 : Option (Grid 11) := box17503_2_gram788_run8Rows.map Grid.ofRows
private theorem box17503_2_gram788_run8_eq : (box17503_2_gram788_run0.bind (run row17503Orientation.signs 8 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a8)) = box17503_2_gram788_run8 := by decide +kernel

private def box17503_2_gram788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram788_run8.bind (run row17503Orientation.signs 8 0x312021a99276a97474a197817451a251725175a871a8))).map Grid.toRows)
private def box17503_2_gram788_run16 : Option (Grid 11) := box17503_2_gram788_run16Rows.map Grid.ofRows
private theorem box17503_2_gram788_run16_eq : (box17503_2_gram788_run8.bind (run row17503Orientation.signs 8 0x312021a99276a97474a197817451a251725175a871a8)) = box17503_2_gram788_run16 := by decide +kernel

private def box17503_2_gram788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram788_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_2_gram788_run24 : Option (Grid 11) := box17503_2_gram788_run24Rows.map Grid.ofRows
private theorem box17503_2_gram788_run24_eq : (box17503_2_gram788_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_2_gram788_run24 := by decide +kernel

private theorem box17503_2_gram788_run : box17503_2_gram787_left.bind (run row17503Orientation.signs 27 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a853a871a8918487a3918384a1a3819381) = box17503_2_gram788_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a853a871a8918487a3918384a1a3819381 box17503_2_gram788_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a8 box17503_2_gram788_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a97474a197817451a251725175a871a8 box17503_2_gram788_run16_eq (box17503_2_gram788_run24_eq)))

def box17503_2_gram788 : Tree 11 := .close 27 0x312021a99276a97474a197817451a251725175a871a851a8a18751877183518387a175a854a853a871a8918487a3918384a1a3819381
private theorem box17503_2_gram788_checked : box17503_2_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram787_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram788_run (by decide +kernel)

private def box17503_2_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram787_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381a08191849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_2_gram789_run0 : Option (Grid 11) := box17503_2_gram789_run0Rows.map Grid.ofRows
private theorem box17503_2_gram789_run0_eq : (box17503_2_gram787_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381a08191849183a08384a1a38184318031)) = box17503_2_gram789_run0 := by decide +kernel

private def box17503_2_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram789_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393814381))).map Grid.toRows)
private def box17503_2_gram789_run8 : Option (Grid 11) := box17503_2_gram789_run8Rows.map Grid.ofRows
private theorem box17503_2_gram789_run8_eq : (box17503_2_gram789_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393814381)) = box17503_2_gram789_run8 := by decide +kernel

private theorem box17503_2_gram789_run : box17503_2_gram787_right.bind (run row17503Orientation.signs 15 0x9183938191839381918393814381a08191849183a08384a1a38184318031) = box17503_2_gram789_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9183938191839381918393814381a08191849183a08384a1a38184318031 box17503_2_gram789_run0_eq (box17503_2_gram789_run8_eq)

private def box17503_2_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram789_run8 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram789_left : Option (Grid 11) := box17503_2_gram789_leftRows.map Grid.ofRows
private theorem box17503_2_gram789_left_eq : splitChild? row17503Orientation.signs box17503_2_gram789_run8 0 0 8 10 (-27658051774160) false = box17503_2_gram789_left := by decide +kernel

private def box17503_2_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram789_run8 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram789_right : Option (Grid 11) := box17503_2_gram789_rightRows.map Grid.ofRows
private theorem box17503_2_gram789_right_eq : splitChild? row17503Orientation.signs box17503_2_gram789_run8 0 0 8 10 (-27658051774160) true = box17503_2_gram789_right := by decide +kernel

private def box17503_2_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram789_left.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a08787a575a154a1a251a94151a891839381))).map Grid.toRows)
private def box17503_2_gram790_run0 : Option (Grid 11) := box17503_2_gram790_run0Rows.map Grid.ofRows
private theorem box17503_2_gram790_run0_eq : (box17503_2_gram789_left.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a08787a575a154a1a251a94151a891839381)) = box17503_2_gram790_run0 := by decide +kernel

private def box17503_2_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram790_run0.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a087))).map Grid.toRows)
private def box17503_2_gram790_run8 : Option (Grid 11) := box17503_2_gram790_run8Rows.map Grid.ofRows
private theorem box17503_2_gram790_run8_eq : (box17503_2_gram790_run0.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a087)) = box17503_2_gram790_run8 := by decide +kernel

private def box17503_2_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram790_run8.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a0))).map Grid.toRows)
private def box17503_2_gram790_run16 : Option (Grid 11) := box17503_2_gram790_run16Rows.map Grid.ofRows
private theorem box17503_2_gram790_run16_eq : (box17503_2_gram790_run8.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a0)) = box17503_2_gram790_run16 := by decide +kernel

private def box17503_2_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram790_run16.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a0))).map Grid.toRows)
private def box17503_2_gram790_run24 : Option (Grid 11) := box17503_2_gram790_run24Rows.map Grid.ofRows
private theorem box17503_2_gram790_run24_eq : (box17503_2_gram790_run16.bind (run row17503Orientation.signs 8 0x9183934242a1321021a942989276a285728592a182a0)) = box17503_2_gram790_run24 := by decide +kernel

private def box17503_2_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram790_run24.bind (run row17503Orientation.signs 3 0x9183934242a1))).map Grid.toRows)
private def box17503_2_gram790_run32 : Option (Grid 11) := box17503_2_gram790_run32Rows.map Grid.ofRows
private theorem box17503_2_gram790_run32_eq : (box17503_2_gram790_run24.bind (run row17503Orientation.signs 3 0x9183934242a1)) = box17503_2_gram790_run32 := by decide +kernel

private theorem box17503_2_gram790_run : box17503_2_gram789_left.bind (run row17503Orientation.signs 35 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a08787a575a154a1a251a94151a891839381) = box17503_2_gram790_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a08787a575a154a1a251a94151a891839381 box17503_2_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a087 box17503_2_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a0 box17503_2_gram790_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9183934242a1321021a942989276a285728592a182a0 box17503_2_gram790_run24_eq (box17503_2_gram790_run32_eq))))

def box17503_2_gram790 : Tree 11 := .close 35 0x9183934242a1321021a942989276a285728592a182a042a021a0a28582a0a28540a1978182a075a8a087a28571a487a1745182a0a08787a575a154a1a251a94151a891839381
private theorem box17503_2_gram790_checked : box17503_2_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram789_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram790_run (by decide +kernel)

private def box17503_2_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram789_right.bind (run row17503Orientation.signs 8 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5918375a19381a25151a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram791_run0 : Option (Grid 11) := box17503_2_gram791_run0Rows.map Grid.ofRows
private theorem box17503_2_gram791_run0_eq : (box17503_2_gram789_right.bind (run row17503Orientation.signs 8 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5918375a19381a25151a8918484a1a081)) = box17503_2_gram791_run0 := by decide +kernel

private def box17503_2_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram791_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5))).map Grid.toRows)
private def box17503_2_gram791_run8 : Option (Grid 11) := box17503_2_gram791_run8Rows.map Grid.ofRows
private theorem box17503_2_gram791_run8_eq : (box17503_2_gram791_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5)) = box17503_2_gram791_run8 := by decide +kernel

private def box17503_2_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram791_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a28572859783a94182a075a893a8a387a087))).map Grid.toRows)
private def box17503_2_gram791_run16 : Option (Grid 11) := box17503_2_gram791_run16Rows.map Grid.ofRows
private theorem box17503_2_gram791_run16_eq : (box17503_2_gram791_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a28572859783a94182a075a893a8a387a087)) = box17503_2_gram791_run16 := by decide +kernel

private def box17503_2_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram791_run16.bind (run row17503Orientation.signs 5 0x312032a921a99276a285))).map Grid.toRows)
private def box17503_2_gram791_run24 : Option (Grid 11) := box17503_2_gram791_run24Rows.map Grid.ofRows
private theorem box17503_2_gram791_run24_eq : (box17503_2_gram791_run16.bind (run row17503Orientation.signs 5 0x312032a921a99276a285)) = box17503_2_gram791_run24 := by decide +kernel

private theorem box17503_2_gram791_run : box17503_2_gram789_right.bind (run row17503Orientation.signs 29 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5918375a19381a25151a8918484a1a081) = box17503_2_gram791_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5918375a19381a25151a8918484a1a081 box17503_2_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5 box17503_2_gram791_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a99276a28572859783a94182a075a893a8a387a087 box17503_2_gram791_run16_eq (box17503_2_gram791_run24_eq)))

def box17503_2_gram791 : Tree 11 := .close 29 0x312032a921a99276a28572859783a94182a075a893a8a387a087a285918387a19381a94182a0a08787a5918375a19381a25151a8918484a1a081
private theorem box17503_2_gram791_checked : box17503_2_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram789_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram791_run (by decide +kernel)

def box17503_2_gram789 : Tree 11 := .split 15 0x9183938191839381918393814381a08191849183a08384a1a38184318031 8 10 (-27658051774160) box17503_2_gram790 box17503_2_gram791
private theorem box17503_2_gram789_checked : box17503_2_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram787_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram789_run box17503_2_gram789_left_eq box17503_2_gram789_right_eq box17503_2_gram790_checked box17503_2_gram791_checked

def box17503_2_gram787 : Tree 11 := .split 1 0xa371 1 8 (170531361739392) box17503_2_gram788 box17503_2_gram789
private theorem box17503_2_gram787_checked : box17503_2_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram786_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram787_run box17503_2_gram787_left_eq box17503_2_gram787_right_eq box17503_2_gram788_checked box17503_2_gram789_checked

private def box17503_2_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram786_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_2_gram792_run0 : Option (Grid 11) := box17503_2_gram792_run0Rows.map Grid.ofRows
private theorem box17503_2_gram792_run0_eq : (box17503_2_gram786_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_2_gram792_run0 := by decide +kernel

private theorem box17503_2_gram792_run : box17503_2_gram786_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_2_gram792_run0 :=
  box17503_2_gram792_run0_eq

private def box17503_2_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram792_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram792_left : Option (Grid 11) := box17503_2_gram792_leftRows.map Grid.ofRows
private theorem box17503_2_gram792_left_eq : splitChild? row17503Orientation.signs box17503_2_gram792_run0 0 0 1 8 (170531361739392) false = box17503_2_gram792_left := by decide +kernel

private def box17503_2_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram792_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram792_right : Option (Grid 11) := box17503_2_gram792_rightRows.map Grid.ofRows
private theorem box17503_2_gram792_right_eq : splitChild? row17503Orientation.signs box17503_2_gram792_run0 0 0 1 8 (170531361739392) true = box17503_2_gram792_right := by decide +kernel

private def box17503_2_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram792_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_2_gram793_run0 : Option (Grid 11) := box17503_2_gram793_run0Rows.map Grid.ofRows
private theorem box17503_2_gram793_run0_eq : (box17503_2_gram792_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_2_gram793_run0 := by decide +kernel

private theorem box17503_2_gram793_run : box17503_2_gram792_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_2_gram793_run0 :=
  box17503_2_gram793_run0_eq

private def box17503_2_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram793_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram793_left : Option (Grid 11) := box17503_2_gram793_leftRows.map Grid.ofRows
private theorem box17503_2_gram793_left_eq : splitChild? row17503Orientation.signs box17503_2_gram793_run0 0 0 1 10 (130949914761344) false = box17503_2_gram793_left := by decide +kernel

private def box17503_2_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram793_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram793_right : Option (Grid 11) := box17503_2_gram793_rightRows.map Grid.ofRows
private theorem box17503_2_gram793_right_eq : splitChild? row17503Orientation.signs box17503_2_gram793_run0 0 0 1 10 (130949914761344) true = box17503_2_gram793_right := by decide +kernel

private def box17503_2_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram793_left.bind (run row17503Orientation.signs 8 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_2_gram794_run0 : Option (Grid 11) := box17503_2_gram794_run0Rows.map Grid.ofRows
private theorem box17503_2_gram794_run0_eq : (box17503_2_gram793_left.bind (run row17503Orientation.signs 8 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1a25151a8918487a384a1a381a081a371)) = box17503_2_gram794_run0 := by decide +kernel

private def box17503_2_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram794_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1))).map Grid.toRows)
private def box17503_2_gram794_run8 : Option (Grid 11) := box17503_2_gram794_run8Rows.map Grid.ofRows
private theorem box17503_2_gram794_run8_eq : (box17503_2_gram794_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1)) = box17503_2_gram794_run8 := by decide +kernel

private def box17503_2_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram794_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2857285a97475a174a19781))).map Grid.toRows)
private def box17503_2_gram794_run16 : Option (Grid 11) := box17503_2_gram794_run16Rows.map Grid.ofRows
private theorem box17503_2_gram794_run16_eq : (box17503_2_gram794_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2857285a97475a174a19781)) = box17503_2_gram794_run16 := by decide +kernel

private def box17503_2_gram794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram794_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_2_gram794_run24 : Option (Grid 11) := box17503_2_gram794_run24Rows.map Grid.ofRows
private theorem box17503_2_gram794_run24_eq : (box17503_2_gram794_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_2_gram794_run24 := by decide +kernel

private theorem box17503_2_gram794_run : box17503_2_gram793_left.bind (run row17503Orientation.signs 25 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1a25151a8918487a384a1a381a081a371) = box17503_2_gram794_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1a25151a8918487a384a1a381a081a371 box17503_2_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1 box17503_2_gram794_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a99276a2857285a97475a174a19781 box17503_2_gram794_run16_eq (box17503_2_gram794_run24_eq)))

def box17503_2_gram794 : Tree 11 := .close 25 0x312021a99276a2857285a97475a174a19781745182a075a871a8a087918387a154a1a25151a8918487a384a1a381a081a371
private theorem box17503_2_gram794_checked : box17503_2_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram793_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram794_run (by decide +kernel)

private def box17503_2_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram793_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a193814381a25151a851a4918484a1a371a041))).map Grid.toRows)
private def box17503_2_gram795_run0 : Option (Grid 11) := box17503_2_gram795_run0Rows.map Grid.ofRows
private theorem box17503_2_gram795_run0_eq : (box17503_2_gram793_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a193814381a25151a851a4918484a1a371a041)) = box17503_2_gram795_run0 := by decide +kernel

private def box17503_2_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram795_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a19381))).map Grid.toRows)
private def box17503_2_gram795_run8 : Option (Grid 11) := box17503_2_gram795_run8Rows.map Grid.ofRows
private theorem box17503_2_gram795_run8_eq : (box17503_2_gram795_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a19381)) = box17503_2_gram795_run8 := by decide +kernel

private def box17503_2_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram795_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_2_gram795_run16 : Option (Grid 11) := box17503_2_gram795_run16Rows.map Grid.ofRows
private theorem box17503_2_gram795_run16_eq : (box17503_2_gram795_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0)) = box17503_2_gram795_run16 := by decide +kernel

private def box17503_2_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram795_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_2_gram795_run24 : Option (Grid 11) := box17503_2_gram795_run24Rows.map Grid.ofRows
private theorem box17503_2_gram795_run24_eq : (box17503_2_gram795_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_2_gram795_run24 := by decide +kernel

private theorem box17503_2_gram795_run : box17503_2_gram793_right.bind (run row17503Orientation.signs 29 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a193814381a25151a851a4918484a1a371a041) = box17503_2_gram795_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a193814381a25151a851a4918484a1a371a041 box17503_2_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a19381 box17503_2_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0 box17503_2_gram795_run16_eq (box17503_2_gram795_run24_eq)))

private def box17503_2_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram795_run24 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram795_left : Option (Grid 11) := box17503_2_gram795_leftRows.map Grid.ofRows
private theorem box17503_2_gram795_left_eq : splitChild? row17503Orientation.signs box17503_2_gram795_run24 0 0 8 10 (-27658051774160) false = box17503_2_gram795_left := by decide +kernel

private def box17503_2_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram795_run24 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram795_right : Option (Grid 11) := box17503_2_gram795_rightRows.map Grid.ofRows
private theorem box17503_2_gram795_right_eq : splitChild? row17503Orientation.signs box17503_2_gram795_run24 0 0 8 10 (-27658051774160) true = box17503_2_gram795_right := by decide +kernel

private def box17503_2_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram795_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4a98287a175a174a192a1745182a021a075a851a8a28587a3a381))).map Grid.toRows)
private def box17503_2_gram796_run0 : Option (Grid 11) := box17503_2_gram796_run0Rows.map Grid.ofRows
private theorem box17503_2_gram796_run0_eq : (box17503_2_gram795_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4a98287a175a174a192a1745182a021a075a851a8a28587a3a381)) = box17503_2_gram796_run0 := by decide +kernel

private def box17503_2_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram796_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4a98287a175a174a192a1))).map Grid.toRows)
private def box17503_2_gram796_run8 : Option (Grid 11) := box17503_2_gram796_run8Rows.map Grid.ofRows
private theorem box17503_2_gram796_run8_eq : (box17503_2_gram796_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4a98287a175a174a192a1)) = box17503_2_gram796_run8 := by decide +kernel

private def box17503_2_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram796_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_2_gram796_run16 : Option (Grid 11) := box17503_2_gram796_run16Rows.map Grid.ofRows
private theorem box17503_2_gram796_run16_eq : (box17503_2_gram796_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_2_gram796_run16 := by decide +kernel

private theorem box17503_2_gram796_run : box17503_2_gram795_left.bind (run row17503Orientation.signs 21 0x21a7219772969276a285728597a491a4a98287a175a174a192a1745182a021a075a851a8a28587a3a381) = box17503_2_gram796_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285728597a491a4a98287a175a174a192a1745182a021a075a851a8a28587a3a381 box17503_2_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285728597a491a4a98287a175a174a192a1 box17503_2_gram796_run8_eq (box17503_2_gram796_run16_eq))

def box17503_2_gram796 : Tree 11 := .close 21 0x21a7219772969276a285728597a491a4a98287a175a174a192a1745182a021a075a851a8a28587a3a381
private theorem box17503_2_gram796_checked : box17503_2_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram795_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram796_run (by decide +kernel)

private def box17503_2_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram795_right.bind (run row17503Orientation.signs 8 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a487a3a98284a142a140a1a381a08182a0))).map Grid.toRows)
private def box17503_2_gram797_run0 : Option (Grid 11) := box17503_2_gram797_run0Rows.map Grid.ofRows
private theorem box17503_2_gram797_run0_eq : (box17503_2_gram795_right.bind (run row17503Orientation.signs 8 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a487a3a98284a142a140a1a381a08182a0)) = box17503_2_gram797_run0 := by decide +kernel

private def box17503_2_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram797_run0.bind (run row17503Orientation.signs 8 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a4))).map Grid.toRows)
private def box17503_2_gram797_run8 : Option (Grid 11) := box17503_2_gram797_run8Rows.map Grid.ofRows
private theorem box17503_2_gram797_run8_eq : (box17503_2_gram797_run0.bind (run row17503Orientation.signs 8 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a4)) = box17503_2_gram797_run8 := by decide +kernel

private def box17503_2_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram797_run8.bind (run row17503Orientation.signs 8 0x927697a472a44293a98274a17451923182a0))).map Grid.toRows)
private def box17503_2_gram797_run16 : Option (Grid 11) := box17503_2_gram797_run16Rows.map Grid.ofRows
private theorem box17503_2_gram797_run16_eq : (box17503_2_gram797_run8.bind (run row17503Orientation.signs 8 0x927697a472a44293a98274a17451923182a0)) = box17503_2_gram797_run16 := by decide +kernel

private def box17503_2_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram797_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_2_gram797_run24 : Option (Grid 11) := box17503_2_gram797_run24Rows.map Grid.ofRows
private theorem box17503_2_gram797_run24_eq : (box17503_2_gram797_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_2_gram797_run24 := by decide +kernel

private theorem box17503_2_gram797_run : box17503_2_gram795_right.bind (run row17503Orientation.signs 25 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a487a3a98284a142a140a1a381a08182a0) = box17503_2_gram797_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a487a3a98284a142a140a1a381a08182a0 box17503_2_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a4 box17503_2_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a472a44293a98274a17451923182a0 box17503_2_gram797_run16_eq (box17503_2_gram797_run24_eq)))

def box17503_2_gram797 : Tree 11 := .close 25 0x927697a472a44293a98274a17451923182a021a0324075a893a851a84398429891a487a3a98284a142a140a1a381a08182a0
private theorem box17503_2_gram797_checked : box17503_2_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram795_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram797_run (by decide +kernel)

def box17503_2_gram795 : Tree 11 := .split 29 0xa28582a0a28582a0a28592a1a94182a021a0a28582a0a28582a0a285918382a0a285425182a054a193814381a25151a851a4918484a1a371a041 8 10 (-27658051774160) box17503_2_gram796 box17503_2_gram797
private theorem box17503_2_gram795_checked : box17503_2_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram793_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram795_run box17503_2_gram795_left_eq box17503_2_gram795_right_eq box17503_2_gram796_checked box17503_2_gram797_checked

def box17503_2_gram793 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (130949914761344) box17503_2_gram794 box17503_2_gram795
private theorem box17503_2_gram793_checked : box17503_2_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram792_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram793_run box17503_2_gram793_left_eq box17503_2_gram793_right_eq box17503_2_gram794_checked box17503_2_gram795_checked

private def box17503_2_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram792_right.bind (run row17503Orientation.signs 5 0x91839381918384318031))).map Grid.toRows)
private def box17503_2_gram798_run0 : Option (Grid 11) := box17503_2_gram798_run0Rows.map Grid.ofRows
private theorem box17503_2_gram798_run0_eq : (box17503_2_gram792_right.bind (run row17503Orientation.signs 5 0x91839381918384318031)) = box17503_2_gram798_run0 := by decide +kernel

private theorem box17503_2_gram798_run : box17503_2_gram792_right.bind (run row17503Orientation.signs 5 0x91839381918384318031) = box17503_2_gram798_run0 :=
  box17503_2_gram798_run0_eq

private def box17503_2_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram798_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram798_left : Option (Grid 11) := box17503_2_gram798_leftRows.map Grid.ofRows
private theorem box17503_2_gram798_left_eq : splitChild? row17503Orientation.signs box17503_2_gram798_run0 0 0 1 10 (130949914761344) false = box17503_2_gram798_left := by decide +kernel

private def box17503_2_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram798_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram798_right : Option (Grid 11) := box17503_2_gram798_rightRows.map Grid.ofRows
private theorem box17503_2_gram798_right_eq : splitChild? row17503Orientation.signs box17503_2_gram798_run0 0 0 1 10 (130949914761344) true = box17503_2_gram798_right := by decide +kernel

private def box17503_2_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram798_left.bind (run row17503Orientation.signs 8 0x87a1a371a94171a491839381745187a5918375a154a19381438151a89184a08384a1a381))).map Grid.toRows)
private def box17503_2_gram799_run0 : Option (Grid 11) := box17503_2_gram799_run0Rows.map Grid.ofRows
private theorem box17503_2_gram799_run0_eq : (box17503_2_gram798_left.bind (run row17503Orientation.signs 8 0x87a1a371a94171a491839381745187a5918375a154a19381438151a89184a08384a1a381)) = box17503_2_gram799_run0 := by decide +kernel

private def box17503_2_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram799_run0.bind (run row17503Orientation.signs 8 0x87a1a371a94171a491839381745187a5918375a1))).map Grid.toRows)
private def box17503_2_gram799_run8 : Option (Grid 11) := box17503_2_gram799_run8Rows.map Grid.ofRows
private theorem box17503_2_gram799_run8_eq : (box17503_2_gram799_run0.bind (run row17503Orientation.signs 8 0x87a1a371a94171a491839381745187a5918375a1)) = box17503_2_gram799_run8 := by decide +kernel

private def box17503_2_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram799_run8.bind (run row17503Orientation.signs 2 0x87a1a371))).map Grid.toRows)
private def box17503_2_gram799_run16 : Option (Grid 11) := box17503_2_gram799_run16Rows.map Grid.ofRows
private theorem box17503_2_gram799_run16_eq : (box17503_2_gram799_run8.bind (run row17503Orientation.signs 2 0x87a1a371)) = box17503_2_gram799_run16 := by decide +kernel

private theorem box17503_2_gram799_run : box17503_2_gram798_left.bind (run row17503Orientation.signs 18 0x87a1a371a94171a491839381745187a5918375a154a19381438151a89184a08384a1a381) = box17503_2_gram799_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x87a1a371a94171a491839381745187a5918375a154a19381438151a89184a08384a1a381 box17503_2_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x87a1a371a94171a491839381745187a5918375a1 box17503_2_gram799_run8_eq (box17503_2_gram799_run16_eq))

private def box17503_2_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram799_run16 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram799_left : Option (Grid 11) := box17503_2_gram799_leftRows.map Grid.ofRows
private theorem box17503_2_gram799_left_eq : splitChild? row17503Orientation.signs box17503_2_gram799_run16 0 0 8 10 (-27658051774160) false = box17503_2_gram799_left := by decide +kernel

private def box17503_2_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram799_run16 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram799_right : Option (Grid 11) := box17503_2_gram799_rightRows.map Grid.ofRows
private theorem box17503_2_gram799_right_eq : splitChild? row17503Orientation.signs box17503_2_gram799_run16 0 0 8 10 (-27658051774160) true = box17503_2_gram799_right := by decide +kernel

private def box17503_2_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram799_left.bind (run row17503Orientation.signs 8 0x92a1a25121303294a94142969276918397a893a872514251a9419783918375a154a193a851a8a381))).map Grid.toRows)
private def box17503_2_gram800_run0 : Option (Grid 11) := box17503_2_gram800_run0Rows.map Grid.ofRows
private theorem box17503_2_gram800_run0_eq : (box17503_2_gram799_left.bind (run row17503Orientation.signs 8 0x92a1a25121303294a94142969276918397a893a872514251a9419783918375a154a193a851a8a381)) = box17503_2_gram800_run0 := by decide +kernel

private def box17503_2_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram800_run0.bind (run row17503Orientation.signs 8 0x92a1a25121303294a94142969276918397a893a872514251))).map Grid.toRows)
private def box17503_2_gram800_run8 : Option (Grid 11) := box17503_2_gram800_run8Rows.map Grid.ofRows
private theorem box17503_2_gram800_run8_eq : (box17503_2_gram800_run0.bind (run row17503Orientation.signs 8 0x92a1a25121303294a94142969276918397a893a872514251)) = box17503_2_gram800_run8 := by decide +kernel

private def box17503_2_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram800_run8.bind (run row17503Orientation.signs 4 0x92a1a25121303294))).map Grid.toRows)
private def box17503_2_gram800_run16 : Option (Grid 11) := box17503_2_gram800_run16Rows.map Grid.ofRows
private theorem box17503_2_gram800_run16_eq : (box17503_2_gram800_run8.bind (run row17503Orientation.signs 4 0x92a1a25121303294)) = box17503_2_gram800_run16 := by decide +kernel

private theorem box17503_2_gram800_run : box17503_2_gram799_left.bind (run row17503Orientation.signs 20 0x92a1a25121303294a94142969276918397a893a872514251a9419783918375a154a193a851a8a381) = box17503_2_gram800_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92a1a25121303294a94142969276918397a893a872514251a9419783918375a154a193a851a8a381 box17503_2_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a25121303294a94142969276918397a893a872514251 box17503_2_gram800_run8_eq (box17503_2_gram800_run16_eq))

def box17503_2_gram800 : Tree 11 := .close 20 0x92a1a25121303294a94142969276918397a893a872514251a9419783918375a154a193a851a8a381
private theorem box17503_2_gram800_checked : box17503_2_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram799_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram800_run (by decide +kernel)

private def box17503_2_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram799_right.bind (run row17503Orientation.signs 8 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a94193a851a84398a087918487a184a1a081))).map Grid.toRows)
private def box17503_2_gram801_run0 : Option (Grid 11) := box17503_2_gram801_run0Rows.map Grid.ofRows
private theorem box17503_2_gram801_run0_eq : (box17503_2_gram799_right.bind (run row17503Orientation.signs 8 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a94193a851a84398a087918487a184a1a081)) = box17503_2_gram801_run0 := by decide +kernel

private def box17503_2_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram801_run0.bind (run row17503Orientation.signs 8 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a941))).map Grid.toRows)
private def box17503_2_gram801_run8 : Option (Grid 11) := box17503_2_gram801_run8Rows.map Grid.ofRows
private theorem box17503_2_gram801_run8_eq : (box17503_2_gram801_run0.bind (run row17503Orientation.signs 8 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a941)) = box17503_2_gram801_run8 := by decide +kernel

private def box17503_2_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram801_run8.bind (run row17503Orientation.signs 8 0x3294429392434392324093a84298927692a172514251a94182a0))).map Grid.toRows)
private def box17503_2_gram801_run16 : Option (Grid 11) := box17503_2_gram801_run16Rows.map Grid.ofRows
private theorem box17503_2_gram801_run16_eq : (box17503_2_gram801_run8.bind (run row17503Orientation.signs 8 0x3294429392434392324093a84298927692a172514251a94182a0)) = box17503_2_gram801_run16 := by decide +kernel

private def box17503_2_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram801_run16.bind (run row17503Orientation.signs 5 0x32944293924343923240))).map Grid.toRows)
private def box17503_2_gram801_run24 : Option (Grid 11) := box17503_2_gram801_run24Rows.map Grid.ofRows
private theorem box17503_2_gram801_run24_eq : (box17503_2_gram801_run16.bind (run row17503Orientation.signs 5 0x32944293924343923240)) = box17503_2_gram801_run24 := by decide +kernel

private theorem box17503_2_gram801_run : box17503_2_gram799_right.bind (run row17503Orientation.signs 29 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a94193a851a84398a087918487a184a1a081) = box17503_2_gram801_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a94193a851a84398a087918487a184a1a081 box17503_2_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a941 box17503_2_gram801_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x3294429392434392324093a84298927692a172514251a94182a0 box17503_2_gram801_run16_eq (box17503_2_gram801_run24_eq)))

def box17503_2_gram801 : Tree 11 := .close 29 0x3294429392434392324093a84298927692a172514251a94182a097a8918375a154a140a19781a251a94193a851a84398a087918487a184a1a081
private theorem box17503_2_gram801_checked : box17503_2_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram799_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram801_run (by decide +kernel)

def box17503_2_gram799 : Tree 11 := .split 18 0x87a1a371a94171a491839381745187a5918375a154a19381438151a89184a08384a1a381 8 10 (-27658051774160) box17503_2_gram800 box17503_2_gram801
private theorem box17503_2_gram799_checked : box17503_2_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram798_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram799_run box17503_2_gram799_left_eq box17503_2_gram799_right_eq box17503_2_gram800_checked box17503_2_gram801_checked

private def box17503_2_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram798_right.bind (run row17503Orientation.signs 2 0x91a49381))).map Grid.toRows)
private def box17503_2_gram802_run0 : Option (Grid 11) := box17503_2_gram802_run0Rows.map Grid.ofRows
private theorem box17503_2_gram802_run0_eq : (box17503_2_gram798_right.bind (run row17503Orientation.signs 2 0x91a49381)) = box17503_2_gram802_run0 := by decide +kernel

private theorem box17503_2_gram802_run : box17503_2_gram798_right.bind (run row17503Orientation.signs 2 0x91a49381) = box17503_2_gram802_run0 :=
  box17503_2_gram802_run0_eq

private def box17503_2_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram802_run0 0 0 8 10 (-27658051774160) false).map Grid.toRows)
private def box17503_2_gram802_left : Option (Grid 11) := box17503_2_gram802_leftRows.map Grid.ofRows
private theorem box17503_2_gram802_left_eq : splitChild? row17503Orientation.signs box17503_2_gram802_run0 0 0 8 10 (-27658051774160) false = box17503_2_gram802_left := by decide +kernel

private def box17503_2_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram802_run0 0 0 8 10 (-27658051774160) true).map Grid.toRows)
private def box17503_2_gram802_right : Option (Grid 11) := box17503_2_gram802_rightRows.map Grid.ofRows
private theorem box17503_2_gram802_right_eq : splitChild? row17503Orientation.signs box17503_2_gram802_run0 0 0 8 10 (-27658051774160) true = box17503_2_gram802_right := by decide +kernel

private def box17503_2_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram802_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a371a251a941903151a8a381))).map Grid.toRows)
private def box17503_2_gram803_run0 : Option (Grid 11) := box17503_2_gram803_run0Rows.map Grid.ofRows
private theorem box17503_2_gram803_run0_eq : (box17503_2_gram802_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a371a251a941903151a8a381)) = box17503_2_gram803_run0 := by decide +kernel

private def box17503_2_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram803_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_2_gram803_run8 : Option (Grid 11) := box17503_2_gram803_run8Rows.map Grid.ofRows
private theorem box17503_2_gram803_run8_eq : (box17503_2_gram803_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_2_gram803_run8 := by decide +kernel

private theorem box17503_2_gram803_run : box17503_2_gram802_left.bind (run row17503Orientation.signs 10 0x93a8a941918393a8a371a251a941903151a8a381) = box17503_2_gram803_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a8a371a251a941903151a8a381 box17503_2_gram803_run0_eq (box17503_2_gram803_run8_eq)

private def box17503_2_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram803_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram803_left : Option (Grid 11) := box17503_2_gram803_leftRows.map Grid.ofRows
private theorem box17503_2_gram803_left_eq : splitChild? row17503Orientation.signs box17503_2_gram803_run8 0 0 1 8 (183019345433864) false = box17503_2_gram803_left := by decide +kernel

private def box17503_2_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram803_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram803_right : Option (Grid 11) := box17503_2_gram803_rightRows.map Grid.ofRows
private theorem box17503_2_gram803_right_eq : splitChild? row17503Orientation.signs box17503_2_gram803_run8 0 0 1 8 (183019345433864) true = box17503_2_gram803_right := by decide +kernel

private def box17503_2_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram803_left.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a89285954354a1a94182a053a851a850a8918484a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_2_gram804_run0 : Option (Grid 11) := box17503_2_gram804_run0Rows.map Grid.ofRows
private theorem box17503_2_gram804_run0_eq : (box17503_2_gram803_left.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a89285954354a1a94182a053a851a850a8918484a140a1a3814381a0818031)) = box17503_2_gram804_run0 := by decide +kernel

private def box17503_2_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram804_run0.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a89285954354a1a94182a053a851a8))).map Grid.toRows)
private def box17503_2_gram804_run8 : Option (Grid 11) := box17503_2_gram804_run8Rows.map Grid.ofRows
private theorem box17503_2_gram804_run8_eq : (box17503_2_gram804_run0.bind (run row17503Orientation.signs 8 0x8094849340939052438195a893a89285954354a1a94182a053a851a8)) = box17503_2_gram804_run8 := by decide +kernel

private def box17503_2_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram804_run8.bind (run row17503Orientation.signs 6 0x8094849340939052438195a8))).map Grid.toRows)
private def box17503_2_gram804_run16 : Option (Grid 11) := box17503_2_gram804_run16Rows.map Grid.ofRows
private theorem box17503_2_gram804_run16_eq : (box17503_2_gram804_run8.bind (run row17503Orientation.signs 6 0x8094849340939052438195a8)) = box17503_2_gram804_run16 := by decide +kernel

private theorem box17503_2_gram804_run : box17503_2_gram803_left.bind (run row17503Orientation.signs 22 0x8094849340939052438195a893a89285954354a1a94182a053a851a850a8918484a140a1a3814381a0818031) = box17503_2_gram804_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094849340939052438195a893a89285954354a1a94182a053a851a850a8918484a140a1a3814381a0818031 box17503_2_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094849340939052438195a893a89285954354a1a94182a053a851a8 box17503_2_gram804_run8_eq (box17503_2_gram804_run16_eq))

def box17503_2_gram804 : Tree 11 := .close 22 0x8094849340939052438195a893a89285954354a1a94182a053a851a850a8918484a140a1a3814381a0818031
private theorem box17503_2_gram804_checked : box17503_2_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram803_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram804_run (by decide +kernel)

private def box17503_2_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram803_right.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a887a3918384a150a140a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram805_run0 : Option (Grid 11) := box17503_2_gram805_run0Rows.map Grid.ofRows
private theorem box17503_2_gram805_run0_eq : (box17503_2_gram803_right.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a887a3918384a150a140a1a381a0818031)) = box17503_2_gram805_run0 := by decide +kernel

private def box17503_2_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram805_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a8))).map Grid.toRows)
private def box17503_2_gram805_run8 : Option (Grid 11) := box17503_2_gram805_run8Rows.map Grid.ofRows
private theorem box17503_2_gram805_run8_eq : (box17503_2_gram805_run0.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a8)) = box17503_2_gram805_run8 := by decide +kernel

private def box17503_2_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram805_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a1))).map Grid.toRows)
private def box17503_2_gram805_run16 : Option (Grid 11) := box17503_2_gram805_run16Rows.map Grid.ofRows
private theorem box17503_2_gram805_run16_eq : (box17503_2_gram805_run8.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a1)) = box17503_2_gram805_run16 := by decide +kernel

private def box17503_2_gram805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram805_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a8))).map Grid.toRows)
private def box17503_2_gram805_run24 : Option (Grid 11) := box17503_2_gram805_run24Rows.map Grid.ofRows
private theorem box17503_2_gram805_run24_eq : (box17503_2_gram805_run16.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a8)) = box17503_2_gram805_run24 := by decide +kernel

private def box17503_2_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram805_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4))).map Grid.toRows)
private def box17503_2_gram805_run32 : Option (Grid 11) := box17503_2_gram805_run32Rows.map Grid.ofRows
private theorem box17503_2_gram805_run32_eq : (box17503_2_gram805_run24.bind (run row17503Orientation.signs 8 0x5420421021a950a8a29842982198a098409892768295a285928591a4)) = box17503_2_gram805_run32 := by decide +kernel

private def box17503_2_gram805_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram805_run32.bind (run row17503Orientation.signs 6 0x5420421021a950a8a2984298))).map Grid.toRows)
private def box17503_2_gram805_run40 : Option (Grid 11) := box17503_2_gram805_run40Rows.map Grid.ofRows
private theorem box17503_2_gram805_run40_eq : (box17503_2_gram805_run32.bind (run row17503Orientation.signs 6 0x5420421021a950a8a2984298)) = box17503_2_gram805_run40 := by decide +kernel

private theorem box17503_2_gram805_run : box17503_2_gram803_right.bind (run row17503Orientation.signs 46 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a887a3918384a150a140a1a381a0818031) = box17503_2_gram805_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a887a3918384a150a140a1a381a0818031 box17503_2_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a8 box17503_2_gram805_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a1 box17503_2_gram805_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a8 box17503_2_gram805_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x5420421021a950a8a29842982198a098409892768295a285928591a4 box17503_2_gram805_run32_eq (box17503_2_gram805_run40_eq)))))

def box17503_2_gram805 : Tree 11 := .close 46 0x5420421021a950a8a29842982198a098409892768295a285928591a4918390527251a94182a021a097a895a893a8a985a28592859183954387a175a154a14381a94182a093a853a851a850a887a3918384a150a140a1a381a0818031
private theorem box17503_2_gram805_checked : box17503_2_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram803_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram805_run (by decide +kernel)

def box17503_2_gram803 : Tree 11 := .split 10 0x93a8a941918393a8a371a251a941903151a8a381 1 8 (183019345433864) box17503_2_gram804 box17503_2_gram805
private theorem box17503_2_gram803_checked : box17503_2_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram802_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram803_run box17503_2_gram803_left_eq box17503_2_gram803_right_eq box17503_2_gram804_checked box17503_2_gram805_checked

private def box17503_2_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram802_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a94187a5918375a1a25151a884a1a3819031))).map Grid.toRows)
private def box17503_2_gram806_run0 : Option (Grid 11) := box17503_2_gram806_run0Rows.map Grid.ofRows
private theorem box17503_2_gram806_run0_eq : (box17503_2_gram802_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a94187a5918375a1a25151a884a1a3819031)) = box17503_2_gram806_run0 := by decide +kernel

private def box17503_2_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram806_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a941))).map Grid.toRows)
private def box17503_2_gram806_run8 : Option (Grid 11) := box17503_2_gram806_run8Rows.map Grid.ofRows
private theorem box17503_2_gram806_run8_eq : (box17503_2_gram806_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a941)) = box17503_2_gram806_run8 := by decide +kernel

private def box17503_2_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram806_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183))).map Grid.toRows)
private def box17503_2_gram806_run16 : Option (Grid 11) := box17503_2_gram806_run16Rows.map Grid.ofRows
private theorem box17503_2_gram806_run16_eq : (box17503_2_gram806_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183)) = box17503_2_gram806_run16 := by decide +kernel

private def box17503_2_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram806_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_2_gram806_run24 : Option (Grid 11) := box17503_2_gram806_run24Rows.map Grid.ofRows
private theorem box17503_2_gram806_run24_eq : (box17503_2_gram806_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a8)) = box17503_2_gram806_run24 := by decide +kernel

private def box17503_2_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram806_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_2_gram806_run32 : Option (Grid 11) := box17503_2_gram806_run32Rows.map Grid.ofRows
private theorem box17503_2_gram806_run32_eq : (box17503_2_gram806_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_2_gram806_run32 := by decide +kernel

private theorem box17503_2_gram806_run : box17503_2_gram802_right.bind (run row17503Orientation.signs 33 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a94187a5918375a1a25151a884a1a3819031) = box17503_2_gram806_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a94187a5918375a1a25151a884a1a3819031 box17503_2_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a941 box17503_2_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183 box17503_2_gram806_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a891a89183a94193a891a89183a94193a8 box17503_2_gram806_run24_eq (box17503_2_gram806_run32_eq))))

private def box17503_2_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram806_run32 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram806_left : Option (Grid 11) := box17503_2_gram806_leftRows.map Grid.ofRows
private theorem box17503_2_gram806_left_eq : splitChild? row17503Orientation.signs box17503_2_gram806_run32 0 0 1 8 (183019345433864) false = box17503_2_gram806_left := by decide +kernel

private def box17503_2_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram806_run32 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram806_right : Option (Grid 11) := box17503_2_gram806_rightRows.map Grid.ofRows
private theorem box17503_2_gram806_right_eq : splitChild? row17503Orientation.signs box17503_2_gram806_run32 0 0 1 8 (183019345433864) true = box17503_2_gram806_right := by decide +kernel

private def box17503_2_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram806_left.bind (run row17503Orientation.signs 8 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a88493918387a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_2_gram807_run0 : Option (Grid 11) := box17503_2_gram807_run0Rows.map Grid.ofRows
private theorem box17503_2_gram807_run0_eq : (box17503_2_gram806_left.bind (run row17503Orientation.signs 8 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a88493918387a1a3814381a081a9418031)) = box17503_2_gram807_run0 := by decide +kernel

private def box17503_2_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram807_run0.bind (run row17503Orientation.signs 8 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a8))).map Grid.toRows)
private def box17503_2_gram807_run8 : Option (Grid 11) := box17503_2_gram807_run8Rows.map Grid.ofRows
private theorem box17503_2_gram807_run8_eq : (box17503_2_gram807_run0.bind (run row17503Orientation.signs 8 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a8)) = box17503_2_gram807_run8 := by decide +kernel

private def box17503_2_gram807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram807_run8.bind (run row17503Orientation.signs 8 0x21a991a8a29882a7729692769285954354a14381a2517251a941))).map Grid.toRows)
private def box17503_2_gram807_run16 : Option (Grid 11) := box17503_2_gram807_run16Rows.map Grid.ofRows
private theorem box17503_2_gram807_run16_eq : (box17503_2_gram807_run8.bind (run row17503Orientation.signs 8 0x21a991a8a29882a7729692769285954354a14381a2517251a941)) = box17503_2_gram807_run16 := by decide +kernel

private def box17503_2_gram807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram807_run16.bind (run row17503Orientation.signs 5 0x21a991a8a29882a77296))).map Grid.toRows)
private def box17503_2_gram807_run24 : Option (Grid 11) := box17503_2_gram807_run24Rows.map Grid.ofRows
private theorem box17503_2_gram807_run24_eq : (box17503_2_gram807_run16.bind (run row17503Orientation.signs 5 0x21a991a8a29882a77296)) = box17503_2_gram807_run24 := by decide +kernel

private theorem box17503_2_gram807_run : box17503_2_gram806_left.bind (run row17503Orientation.signs 29 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a88493918387a1a3814381a081a9418031) = box17503_2_gram807_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a88493918387a1a3814381a081a9418031 box17503_2_gram807_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a8 box17503_2_gram807_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a991a8a29882a7729692769285954354a14381a2517251a941 box17503_2_gram807_run16_eq (box17503_2_gram807_run24_eq)))

def box17503_2_gram807 : Tree 11 := .close 29 0x21a991a8a29882a7729692769285954354a14381a2517251a94182a0215097a875a853a891a851a850a88493918387a1a3814381a081a9418031
private theorem box17503_2_gram807_checked : box17503_2_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram806_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram807_run (by decide +kernel)

private def box17503_2_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram806_right.bind (run row17503Orientation.signs 8 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a891848493918387a184a14381a08150818031))).map Grid.toRows)
private def box17503_2_gram808_run0 : Option (Grid 11) := box17503_2_gram808_run0Rows.map Grid.ofRows
private theorem box17503_2_gram808_run0_eq : (box17503_2_gram806_right.bind (run row17503Orientation.signs 8 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a891848493918387a184a14381a08150818031)) = box17503_2_gram808_run0 := by decide +kernel

private def box17503_2_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram808_run0.bind (run row17503Orientation.signs 8 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a89184))).map Grid.toRows)
private def box17503_2_gram808_run8 : Option (Grid 11) := box17503_2_gram808_run8Rows.map Grid.ofRows
private theorem box17503_2_gram808_run8_eq : (box17503_2_gram808_run0.bind (run row17503Orientation.signs 8 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a89184)) = box17503_2_gram808_run8 := by decide +kernel

private def box17503_2_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram808_run8.bind (run row17503Orientation.signs 8 0x905292a890a89276a2859285954354a17251))).map Grid.toRows)
private def box17503_2_gram808_run16 : Option (Grid 11) := box17503_2_gram808_run16Rows.map Grid.ofRows
private theorem box17503_2_gram808_run16_eq : (box17503_2_gram808_run8.bind (run row17503Orientation.signs 8 0x905292a890a89276a2859285954354a17251)) = box17503_2_gram808_run16 := by decide +kernel

private def box17503_2_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram808_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_2_gram808_run24 : Option (Grid 11) := box17503_2_gram808_run24Rows.map Grid.ofRows
private theorem box17503_2_gram808_run24_eq : (box17503_2_gram808_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_2_gram808_run24 := by decide +kernel

private theorem box17503_2_gram808_run : box17503_2_gram806_right.bind (run row17503Orientation.signs 25 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a891848493918387a184a14381a08150818031) = box17503_2_gram808_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a891848493918387a184a14381a08150818031 box17503_2_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a89184 box17503_2_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a890a89276a2859285954354a17251 box17503_2_gram808_run16_eq (box17503_2_gram808_run24_eq)))

def box17503_2_gram808 : Tree 11 := .close 25 0x905292a890a89276a2859285954354a17251a94182a0215097a853a851a850a891848493918387a184a14381a08150818031
private theorem box17503_2_gram808_checked : box17503_2_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram806_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram808_run (by decide +kernel)

def box17503_2_gram806 : Tree 11 := .split 33 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a371a94187a5918375a1a25151a884a1a3819031 1 8 (183019345433864) box17503_2_gram807 box17503_2_gram808
private theorem box17503_2_gram806_checked : box17503_2_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram802_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram806_run box17503_2_gram806_left_eq box17503_2_gram806_right_eq box17503_2_gram807_checked box17503_2_gram808_checked

def box17503_2_gram802 : Tree 11 := .split 2 0x91a49381 8 10 (-27658051774160) box17503_2_gram803 box17503_2_gram806
private theorem box17503_2_gram802_checked : box17503_2_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram798_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram802_run box17503_2_gram802_left_eq box17503_2_gram802_right_eq box17503_2_gram803_checked box17503_2_gram806_checked

def box17503_2_gram798 : Tree 11 := .split 5 0x91839381918384318031 1 10 (130949914761344) box17503_2_gram799 box17503_2_gram802
private theorem box17503_2_gram798_checked : box17503_2_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram792_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram798_run box17503_2_gram798_left_eq box17503_2_gram798_right_eq box17503_2_gram799_checked box17503_2_gram802_checked

def box17503_2_gram792 : Tree 11 := .split 2 0x91a451a4 1 8 (170531361739392) box17503_2_gram793 box17503_2_gram798
private theorem box17503_2_gram792_checked : box17503_2_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram786_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram792_run box17503_2_gram792_left_eq box17503_2_gram792_right_eq box17503_2_gram793_checked box17503_2_gram798_checked

def box17503_2_gram786 : Tree 11 := .split 0 0x0 1 10 (118038431887946) box17503_2_gram787 box17503_2_gram792
private theorem box17503_2_gram786_checked : box17503_2_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram785_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram786_run box17503_2_gram786_left_eq box17503_2_gram786_right_eq box17503_2_gram787_checked box17503_2_gram792_checked

private def box17503_2_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram785_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_2_gram809_run0 : Option (Grid 11) := box17503_2_gram809_run0Rows.map Grid.ofRows
private theorem box17503_2_gram809_run0_eq : (box17503_2_gram785_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_2_gram809_run0 := by decide +kernel

private theorem box17503_2_gram809_run : box17503_2_gram785_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_2_gram809_run0 :=
  box17503_2_gram809_run0_eq

private def box17503_2_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram809_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram809_left : Option (Grid 11) := box17503_2_gram809_leftRows.map Grid.ofRows
private theorem box17503_2_gram809_left_eq : splitChild? row17503Orientation.signs box17503_2_gram809_run0 0 0 1 10 (118038431887946) false = box17503_2_gram809_left := by decide +kernel

private def box17503_2_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram809_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram809_right : Option (Grid 11) := box17503_2_gram809_rightRows.map Grid.ofRows
private theorem box17503_2_gram809_right_eq : splitChild? row17503Orientation.signs box17503_2_gram809_run0 0 0 1 10 (118038431887946) true = box17503_2_gram809_right := by decide +kernel

private def box17503_2_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram809_left.bind (run row17503Orientation.signs 4 0xa38787a3a387a381))).map Grid.toRows)
private def box17503_2_gram810_run0 : Option (Grid 11) := box17503_2_gram810_run0Rows.map Grid.ofRows
private theorem box17503_2_gram810_run0_eq : (box17503_2_gram809_left.bind (run row17503Orientation.signs 4 0xa38787a3a387a381)) = box17503_2_gram810_run0 := by decide +kernel

private theorem box17503_2_gram810_run : box17503_2_gram809_left.bind (run row17503Orientation.signs 4 0xa38787a3a387a381) = box17503_2_gram810_run0 :=
  box17503_2_gram810_run0_eq

private def box17503_2_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram810_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram810_left : Option (Grid 11) := box17503_2_gram810_leftRows.map Grid.ofRows
private theorem box17503_2_gram810_left_eq : splitChild? row17503Orientation.signs box17503_2_gram810_run0 0 0 1 8 (170531361739392) false = box17503_2_gram810_left := by decide +kernel

private def box17503_2_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram810_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram810_right : Option (Grid 11) := box17503_2_gram810_rightRows.map Grid.ofRows
private theorem box17503_2_gram810_right_eq : splitChild? row17503Orientation.signs box17503_2_gram810_run0 0 0 1 8 (170531361739392) true = box17503_2_gram810_right := by decide +kernel

private def box17503_2_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram810_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_2_gram811_run0 : Option (Grid 11) := box17503_2_gram811_run0Rows.map Grid.ofRows
private theorem box17503_2_gram811_run0_eq : (box17503_2_gram810_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_2_gram811_run0 := by decide +kernel

private theorem box17503_2_gram811_run : box17503_2_gram810_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_2_gram811_run0 :=
  box17503_2_gram811_run0_eq

def box17503_2_gram811 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_2_gram811_checked : box17503_2_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram810_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram811_run (by decide +kernel)

private def box17503_2_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram810_right.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481938171a8918487a3918384a1a3818431))).map Grid.toRows)
private def box17503_2_gram812_run0 : Option (Grid 11) := box17503_2_gram812_run0Rows.map Grid.ofRows
private theorem box17503_2_gram812_run0_eq : (box17503_2_gram810_right.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481938171a8918487a3918384a1a3818431)) = box17503_2_gram812_run0 := by decide +kernel

private def box17503_2_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram812_run0.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481))).map Grid.toRows)
private def box17503_2_gram812_run8 : Option (Grid 11) := box17503_2_gram812_run8Rows.map Grid.ofRows
private theorem box17503_2_gram812_run8_eq : (box17503_2_gram812_run0.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481)) = box17503_2_gram812_run8 := by decide +kernel

private def box17503_2_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram812_run8.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a37192313270723093a8a941))).map Grid.toRows)
private def box17503_2_gram812_run16 : Option (Grid 11) := box17503_2_gram812_run16Rows.map Grid.ofRows
private theorem box17503_2_gram812_run16_eq : (box17503_2_gram812_run8.bind (run row17503Orientation.signs 8 0x312021977296927697a491a4a98374a1a37192313270723093a8a941)) = box17503_2_gram812_run16 := by decide +kernel

private def box17503_2_gram812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram812_run16.bind (run row17503Orientation.signs 6 0x312021977296927697a491a4))).map Grid.toRows)
private def box17503_2_gram812_run24 : Option (Grid 11) := box17503_2_gram812_run24Rows.map Grid.ofRows
private theorem box17503_2_gram812_run24_eq : (box17503_2_gram812_run16.bind (run row17503Orientation.signs 6 0x312021977296927697a491a4)) = box17503_2_gram812_run24 := by decide +kernel

private theorem box17503_2_gram812_run : box17503_2_gram810_right.bind (run row17503Orientation.signs 30 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481938171a8918487a3918384a1a3818431) = box17503_2_gram812_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481938171a8918487a3918384a1a3818431 box17503_2_gram812_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481 box17503_2_gram812_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021977296927697a491a4a98374a1a37192313270723093a8a941 box17503_2_gram812_run16_eq (box17503_2_gram812_run24_eq)))

def box17503_2_gram812 : Tree 11 := .close 30 0x312021977296927697a491a4a98374a1a37192313270723093a8a941703171a8a387a1879183708387a17481938171a8918487a3918384a1a3818431
private theorem box17503_2_gram812_checked : box17503_2_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram810_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram812_run (by decide +kernel)

def box17503_2_gram810 : Tree 11 := .split 4 0xa38787a3a387a381 1 8 (170531361739392) box17503_2_gram811 box17503_2_gram812
private theorem box17503_2_gram810_checked : box17503_2_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram809_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram810_run box17503_2_gram810_left_eq box17503_2_gram810_right_eq box17503_2_gram811_checked box17503_2_gram812_checked

private def box17503_2_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram809_right.bind (run row17503Orientation.signs 3 0x51a4a371a041))).map Grid.toRows)
private def box17503_2_gram813_run0 : Option (Grid 11) := box17503_2_gram813_run0Rows.map Grid.ofRows
private theorem box17503_2_gram813_run0_eq : (box17503_2_gram809_right.bind (run row17503Orientation.signs 3 0x51a4a371a041)) = box17503_2_gram813_run0 := by decide +kernel

private theorem box17503_2_gram813_run : box17503_2_gram809_right.bind (run row17503Orientation.signs 3 0x51a4a371a041) = box17503_2_gram813_run0 :=
  box17503_2_gram813_run0_eq

private def box17503_2_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram813_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram813_left : Option (Grid 11) := box17503_2_gram813_leftRows.map Grid.ofRows
private theorem box17503_2_gram813_left_eq : splitChild? row17503Orientation.signs box17503_2_gram813_run0 0 0 1 8 (170531361739392) false = box17503_2_gram813_left := by decide +kernel

private def box17503_2_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram813_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram813_right : Option (Grid 11) := box17503_2_gram813_rightRows.map Grid.ofRows
private theorem box17503_2_gram813_right_eq : splitChild? row17503Orientation.signs box17503_2_gram813_run0 0 0 1 8 (170531361739392) true = box17503_2_gram813_right := by decide +kernel

private def box17503_2_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram813_left.bind (run row17503Orientation.signs 8 0x918393819184918384a04031439884a04031439884a09381408184a0a38040a14381a0818031))).map Grid.toRows)
private def box17503_2_gram814_run0 : Option (Grid 11) := box17503_2_gram814_run0Rows.map Grid.ofRows
private theorem box17503_2_gram814_run0_eq : (box17503_2_gram813_left.bind (run row17503Orientation.signs 8 0x918393819184918384a04031439884a04031439884a09381408184a0a38040a14381a0818031)) = box17503_2_gram814_run0 := by decide +kernel

private def box17503_2_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram814_run0.bind (run row17503Orientation.signs 8 0x918393819184918384a04031439884a04031439884a0))).map Grid.toRows)
private def box17503_2_gram814_run8 : Option (Grid 11) := box17503_2_gram814_run8Rows.map Grid.ofRows
private theorem box17503_2_gram814_run8_eq : (box17503_2_gram814_run0.bind (run row17503Orientation.signs 8 0x918393819184918384a04031439884a04031439884a0)) = box17503_2_gram814_run8 := by decide +kernel

private def box17503_2_gram814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram814_run8.bind (run row17503Orientation.signs 3 0x918393819184))).map Grid.toRows)
private def box17503_2_gram814_run16 : Option (Grid 11) := box17503_2_gram814_run16Rows.map Grid.ofRows
private theorem box17503_2_gram814_run16_eq : (box17503_2_gram814_run8.bind (run row17503Orientation.signs 3 0x918393819184)) = box17503_2_gram814_run16 := by decide +kernel

private theorem box17503_2_gram814_run : box17503_2_gram813_left.bind (run row17503Orientation.signs 19 0x918393819184918384a04031439884a04031439884a09381408184a0a38040a14381a0818031) = box17503_2_gram814_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x918393819184918384a04031439884a04031439884a09381408184a0a38040a14381a0818031 box17503_2_gram814_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x918393819184918384a04031439884a04031439884a0 box17503_2_gram814_run8_eq (box17503_2_gram814_run16_eq))

private def box17503_2_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram814_run16 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram814_left : Option (Grid 11) := box17503_2_gram814_leftRows.map Grid.ofRows
private theorem box17503_2_gram814_left_eq : splitChild? row17503Orientation.signs box17503_2_gram814_run16 0 0 1 10 (130949914761344) false = box17503_2_gram814_left := by decide +kernel

private def box17503_2_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram814_run16 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram814_right : Option (Grid 11) := box17503_2_gram814_rightRows.map Grid.ofRows
private theorem box17503_2_gram814_right_eq : splitChild? row17503Orientation.signs box17503_2_gram814_run16 0 0 1 10 (130949914761344) true = box17503_2_gram814_right := by decide +kernel

private def box17503_2_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram814_left.bind (run row17503Orientation.signs 8 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1923184a093a887a3a981a381a081a941))).map Grid.toRows)
private def box17503_2_gram815_run0 : Option (Grid 11) := box17503_2_gram815_run0Rows.map Grid.ofRows
private theorem box17503_2_gram815_run0_eq : (box17503_2_gram814_left.bind (run row17503Orientation.signs 8 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1923184a093a887a3a981a381a081a941)) = box17503_2_gram815_run0 := by decide +kernel

private def box17503_2_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram815_run0.bind (run row17503Orientation.signs 8 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1))).map Grid.toRows)
private def box17503_2_gram815_run8 : Option (Grid 11) := box17503_2_gram815_run8Rows.map Grid.ofRows
private theorem box17503_2_gram815_run8_eq : (box17503_2_gram815_run0.bind (run row17503Orientation.signs 8 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1)) = box17503_2_gram815_run8 := by decide +kernel

private def box17503_2_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram815_run8.bind (run row17503Orientation.signs 8 0x97629781923172302130321093a871a881a7a3872187))).map Grid.toRows)
private def box17503_2_gram815_run16 : Option (Grid 11) := box17503_2_gram815_run16Rows.map Grid.ofRows
private theorem box17503_2_gram815_run16_eq : (box17503_2_gram815_run8.bind (run row17503Orientation.signs 8 0x97629781923172302130321093a871a881a7a3872187)) = box17503_2_gram815_run16 := by decide +kernel

private def box17503_2_gram815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram815_run16.bind (run row17503Orientation.signs 3 0x976297819231))).map Grid.toRows)
private def box17503_2_gram815_run24 : Option (Grid 11) := box17503_2_gram815_run24Rows.map Grid.ofRows
private theorem box17503_2_gram815_run24_eq : (box17503_2_gram815_run16.bind (run row17503Orientation.signs 3 0x976297819231)) = box17503_2_gram815_run24 := by decide +kernel

private theorem box17503_2_gram815_run : box17503_2_gram814_left.bind (run row17503Orientation.signs 27 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1923184a093a887a3a981a381a081a941) = box17503_2_gram815_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1923184a093a887a3a981a381a081a941 box17503_2_gram815_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1 box17503_2_gram815_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x97629781923172302130321093a871a881a7a3872187 box17503_2_gram815_run16_eq (box17503_2_gram815_run24_eq)))

def box17503_2_gram815 : Tree 11 := .close 27 0x97629781923172302130321093a871a881a7a3872187729691849783918371837083817387a1923184a093a887a3a981a381a081a941
private theorem box17503_2_gram815_checked : box17503_2_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram814_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram815_run (by decide +kernel)

private def box17503_2_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram814_right.bind (run row17503Orientation.signs 8 0x918393a8a981a941918487a39183a25184a0a38093a851a851a4a981a381a941a341a041))).map Grid.toRows)
private def box17503_2_gram816_run0 : Option (Grid 11) := box17503_2_gram816_run0Rows.map Grid.ofRows
private theorem box17503_2_gram816_run0_eq : (box17503_2_gram814_right.bind (run row17503Orientation.signs 8 0x918393a8a981a941918487a39183a25184a0a38093a851a851a4a981a381a941a341a041)) = box17503_2_gram816_run0 := by decide +kernel

private def box17503_2_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram816_run0.bind (run row17503Orientation.signs 8 0x918393a8a981a941918487a39183a25184a0a380))).map Grid.toRows)
private def box17503_2_gram816_run8 : Option (Grid 11) := box17503_2_gram816_run8Rows.map Grid.ofRows
private theorem box17503_2_gram816_run8_eq : (box17503_2_gram816_run0.bind (run row17503Orientation.signs 8 0x918393a8a981a941918487a39183a25184a0a380)) = box17503_2_gram816_run8 := by decide +kernel

private def box17503_2_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram816_run8.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_2_gram816_run16 : Option (Grid 11) := box17503_2_gram816_run16Rows.map Grid.ofRows
private theorem box17503_2_gram816_run16_eq : (box17503_2_gram816_run8.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_2_gram816_run16 := by decide +kernel

private theorem box17503_2_gram816_run : box17503_2_gram814_right.bind (run row17503Orientation.signs 18 0x918393a8a981a941918487a39183a25184a0a38093a851a851a4a981a381a941a341a041) = box17503_2_gram816_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918393a8a981a941918487a39183a25184a0a38093a851a851a4a981a381a941a341a041 box17503_2_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x918393a8a981a941918487a39183a25184a0a380 box17503_2_gram816_run8_eq (box17503_2_gram816_run16_eq))

private def box17503_2_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram816_run16 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram816_left : Option (Grid 11) := box17503_2_gram816_leftRows.map Grid.ofRows
private theorem box17503_2_gram816_left_eq : splitChild? row17503Orientation.signs box17503_2_gram816_run16 0 0 8 10 (-1835086027363) false = box17503_2_gram816_left := by decide +kernel

private def box17503_2_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram816_run16 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram816_right : Option (Grid 11) := box17503_2_gram816_rightRows.map Grid.ofRows
private theorem box17503_2_gram816_right_eq : splitChild? row17503Orientation.signs box17503_2_gram816_run16 0 0 8 10 (-1835086027363) true = box17503_2_gram816_right := by decide +kernel

private def box17503_2_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram816_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a0877296a285978387a1a981a941923182a0))).map Grid.toRows)
private def box17503_2_gram817_run0 : Option (Grid 11) := box17503_2_gram817_run0Rows.map Grid.ofRows
private theorem box17503_2_gram817_run0_eq : (box17503_2_gram816_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a0877296a285978387a1a981a941923182a0)) = box17503_2_gram817_run0 := by decide +kernel

private def box17503_2_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram817_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a087))).map Grid.toRows)
private def box17503_2_gram817_run8 : Option (Grid 11) := box17503_2_gram817_run8Rows.map Grid.ofRows
private theorem box17503_2_gram817_run8_eq : (box17503_2_gram817_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a087)) = box17503_2_gram817_run8 := by decide +kernel

private def box17503_2_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram817_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859762))).map Grid.toRows)
private def box17503_2_gram817_run16 : Option (Grid 11) := box17503_2_gram817_run16Rows.map Grid.ofRows
private theorem box17503_2_gram817_run16_eq : (box17503_2_gram817_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859762)) = box17503_2_gram817_run16 := by decide +kernel

private theorem box17503_2_gram817_run : box17503_2_gram816_left.bind (run row17503Orientation.signs 23 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a0877296a285978387a1a981a941923182a0) = box17503_2_gram817_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a0877296a285978387a1a981a941923182a0 box17503_2_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a087 box17503_2_gram817_run8_eq (box17503_2_gram817_run16_eq))

def box17503_2_gram817 : Tree 11 := .close 23 0x21a72197a28772969276a28597629271725182a097a875a871a851a8a0877296a285978387a1a981a941923182a0
private theorem box17503_2_gram817_checked : box17503_2_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram816_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram817_run (by decide +kernel)

private def box17503_2_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram816_right.bind (run row17503Orientation.signs 2 0x41a881a4))).map Grid.toRows)
private def box17503_2_gram818_run0 : Option (Grid 11) := box17503_2_gram818_run0Rows.map Grid.ofRows
private theorem box17503_2_gram818_run0_eq : (box17503_2_gram816_right.bind (run row17503Orientation.signs 2 0x41a881a4)) = box17503_2_gram818_run0 := by decide +kernel

private theorem box17503_2_gram818_run : box17503_2_gram816_right.bind (run row17503Orientation.signs 2 0x41a881a4) = box17503_2_gram818_run0 :=
  box17503_2_gram818_run0_eq

def box17503_2_gram818 : Tree 11 := .close 2 0x41a881a4
private theorem box17503_2_gram818_checked : box17503_2_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram816_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram818_run (by decide +kernel)

def box17503_2_gram816 : Tree 11 := .split 18 0x918393a8a981a941918487a39183a25184a0a38093a851a851a4a981a381a941a341a041 8 10 (-1835086027363) box17503_2_gram817 box17503_2_gram818
private theorem box17503_2_gram816_checked : box17503_2_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram816_run box17503_2_gram816_left_eq box17503_2_gram816_right_eq box17503_2_gram817_checked box17503_2_gram818_checked

def box17503_2_gram814 : Tree 11 := .split 19 0x918393819184918384a04031439884a04031439884a09381408184a0a38040a14381a0818031 1 10 (130949914761344) box17503_2_gram815 box17503_2_gram816
private theorem box17503_2_gram814_checked : box17503_2_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram813_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram814_run box17503_2_gram814_left_eq box17503_2_gram814_right_eq box17503_2_gram815_checked box17503_2_gram816_checked

private def box17503_2_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram813_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a081904151a891849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_2_gram819_run0 : Option (Grid 11) := box17503_2_gram819_run0Rows.map Grid.ofRows
private theorem box17503_2_gram819_run0_eq : (box17503_2_gram813_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a081904151a891849183a08384a1a38184318031)) = box17503_2_gram819_run0 := by decide +kernel

private def box17503_2_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram819_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a0819041))).map Grid.toRows)
private def box17503_2_gram819_run8 : Option (Grid 11) := box17503_2_gram819_run8Rows.map Grid.ofRows
private theorem box17503_2_gram819_run8_eq : (box17503_2_gram819_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a0819041)) = box17503_2_gram819_run8 := by decide +kernel

private def box17503_2_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram819_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381))).map Grid.toRows)
private def box17503_2_gram819_run16 : Option (Grid 11) := box17503_2_gram819_run16Rows.map Grid.ofRows
private theorem box17503_2_gram819_run16_eq : (box17503_2_gram819_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381)) = box17503_2_gram819_run16 := by decide +kernel

private def box17503_2_gram819_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram819_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_2_gram819_run24 : Option (Grid 11) := box17503_2_gram819_run24Rows.map Grid.ofRows
private theorem box17503_2_gram819_run24_eq : (box17503_2_gram819_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8)) = box17503_2_gram819_run24 := by decide +kernel

private def box17503_2_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram819_run24.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_2_gram819_run32 : Option (Grid 11) := box17503_2_gram819_run32Rows.map Grid.ofRows
private theorem box17503_2_gram819_run32_eq : (box17503_2_gram819_run24.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_2_gram819_run32 := by decide +kernel

private theorem box17503_2_gram819_run : box17503_2_gram813_right.bind (run row17503Orientation.signs 34 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a081904151a891849183a08384a1a38184318031) = box17503_2_gram819_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a081904151a891849183a08384a1a38184318031 box17503_2_gram819_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a0819041 box17503_2_gram819_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381 box17503_2_gram819_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a89183a94193a891a89183a94193a891a8 box17503_2_gram819_run24_eq (box17503_2_gram819_run32_eq))))

private def box17503_2_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram819_run32 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram819_left : Option (Grid 11) := box17503_2_gram819_leftRows.map Grid.ofRows
private theorem box17503_2_gram819_left_eq : splitChild? row17503Orientation.signs box17503_2_gram819_run32 0 0 1 10 (130949914761344) false = box17503_2_gram819_left := by decide +kernel

private def box17503_2_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram819_run32 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram819_right : Option (Grid 11) := box17503_2_gram819_rightRows.map Grid.ofRows
private theorem box17503_2_gram819_right_eq : splitChild? row17503Orientation.signs box17503_2_gram819_run32 0 0 1 10 (130949914761344) true = box17503_2_gram819_right := by decide +kernel

private def box17503_2_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram819_left.bind (run row17503Orientation.signs 8 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a8439887a571a4918375a184a174a1a081a941))).map Grid.toRows)
private def box17503_2_gram820_run0 : Option (Grid 11) := box17503_2_gram820_run0Rows.map Grid.ofRows
private theorem box17503_2_gram820_run0_eq : (box17503_2_gram819_left.bind (run row17503Orientation.signs 8 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a8439887a571a4918375a184a174a1a081a941)) = box17503_2_gram820_run0 := by decide +kernel

private def box17503_2_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram820_run0.bind (run row17503Orientation.signs 8 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a84398))).map Grid.toRows)
private def box17503_2_gram820_run8 : Option (Grid 11) := box17503_2_gram820_run8Rows.map Grid.ofRows
private theorem box17503_2_gram820_run8_eq : (box17503_2_gram820_run0.bind (run row17503Orientation.signs 8 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a84398)) = box17503_2_gram820_run8 := by decide +kernel

private def box17503_2_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram820_run8.bind (run row17503Orientation.signs 8 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1))).map Grid.toRows)
private def box17503_2_gram820_run16 : Option (Grid 11) := box17503_2_gram820_run16Rows.map Grid.ofRows
private theorem box17503_2_gram820_run16_eq : (box17503_2_gram820_run8.bind (run row17503Orientation.signs 8 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1)) = box17503_2_gram820_run16 := by decide +kernel

private def box17503_2_gram820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram820_run16.bind (run row17503Orientation.signs 7 0x40989076607297a872969271a941))).map Grid.toRows)
private def box17503_2_gram820_run24 : Option (Grid 11) := box17503_2_gram820_run24Rows.map Grid.ofRows
private theorem box17503_2_gram820_run24_eq : (box17503_2_gram820_run16.bind (run row17503Orientation.signs 7 0x40989076607297a872969271a941)) = box17503_2_gram820_run24 := by decide +kernel

private theorem box17503_2_gram820_run : box17503_2_gram819_left.bind (run row17503Orientation.signs 31 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a8439887a571a4918375a184a174a1a081a941) = box17503_2_gram820_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a8439887a571a4918375a184a174a1a081a941 box17503_2_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a84398 box17503_2_gram820_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1 box17503_2_gram820_run16_eq (box17503_2_gram820_run24_eq)))

def box17503_2_gram820 : Tree 11 := .close 31 0x40989076607297a872969271a941703197a891a871a8729697a187a192a1a2517251a941403191a851a870a8439887a571a4918375a184a174a1a081a941
private theorem box17503_2_gram820_checked : box17503_2_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram820_run (by decide +kernel)

private def box17503_2_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram819_right.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a851a8439871a451a484a174a1a371a941))).map Grid.toRows)
private def box17503_2_gram821_run0 : Option (Grid 11) := box17503_2_gram821_run0Rows.map Grid.ofRows
private theorem box17503_2_gram821_run0_eq : (box17503_2_gram819_right.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a851a8439871a451a484a174a1a371a941)) = box17503_2_gram821_run0 := by decide +kernel

private def box17503_2_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram821_run0.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a8))).map Grid.toRows)
private def box17503_2_gram821_run8 : Option (Grid 11) := box17503_2_gram821_run8Rows.map Grid.ofRows
private theorem box17503_2_gram821_run8_eq : (box17503_2_gram821_run0.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a8)) = box17503_2_gram821_run8 := by decide +kernel

private def box17503_2_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram821_run8.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5))).map Grid.toRows)
private def box17503_2_gram821_run16 : Option (Grid 11) := box17503_2_gram821_run16Rows.map Grid.ofRows
private theorem box17503_2_gram821_run16_eq : (box17503_2_gram821_run8.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5)) = box17503_2_gram821_run16 := by decide +kernel

private def box17503_2_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram821_run16.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a8))).map Grid.toRows)
private def box17503_2_gram821_run24 : Option (Grid 11) := box17503_2_gram821_run24Rows.map Grid.ofRows
private theorem box17503_2_gram821_run24_eq : (box17503_2_gram821_run16.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a8)) = box17503_2_gram821_run24 := by decide +kernel

private def box17503_2_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram821_run24.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a8))).map Grid.toRows)
private def box17503_2_gram821_run32 : Option (Grid 11) := box17503_2_gram821_run32Rows.map Grid.ofRows
private theorem box17503_2_gram821_run32_eq : (box17503_2_gram821_run24.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a8)) = box17503_2_gram821_run32 := by decide +kernel

private def box17503_2_gram821_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram821_run32.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a8729692766072))).map Grid.toRows)
private def box17503_2_gram821_run40 : Option (Grid 11) := box17503_2_gram821_run40Rows.map Grid.ofRows
private theorem box17503_2_gram821_run40_eq : (box17503_2_gram821_run32.bind (run row17503Orientation.signs 8 0xa84084304310a09840989062927191a8729692766072)) = box17503_2_gram821_run40 := by decide +kernel

private def box17503_2_gram821_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram821_run40.bind (run row17503Orientation.signs 3 0xa84084304310))).map Grid.toRows)
private def box17503_2_gram821_run48 : Option (Grid 11) := box17503_2_gram821_run48Rows.map Grid.ofRows
private theorem box17503_2_gram821_run48_eq : (box17503_2_gram821_run40.bind (run row17503Orientation.signs 3 0xa84084304310)) = box17503_2_gram821_run48 := by decide +kernel

private theorem box17503_2_gram821_run : box17503_2_gram819_right.bind (run row17503Orientation.signs 51 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a851a8439871a451a484a174a1a371a941) = box17503_2_gram821_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a851a8439871a451a484a174a1a371a941 box17503_2_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a8 box17503_2_gram821_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5 box17503_2_gram821_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a8 box17503_2_gram821_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a8 box17503_2_gram821_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa84084304310a09840989062927191a8729692766072 box17503_2_gram821_run40_eq (box17503_2_gram821_run48_eq))))))

def box17503_2_gram821 : Tree 11 := .close 51 0xa84084304310a09840989062927191a87296927660729271a94197a891a872969271a94197a891a87296918392a17251a94197a893a891a89183708387a1a94193a891a887a5918375a1a371a251a941403193a891a851a8439871a451a484a174a1a371a941
private theorem box17503_2_gram821_checked : box17503_2_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram819_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram821_run (by decide +kernel)

def box17503_2_gram819 : Tree 11 := .split 34 0x93a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918393817451a941918354a193814381a081904151a891849183a08384a1a38184318031 1 10 (130949914761344) box17503_2_gram820 box17503_2_gram821
private theorem box17503_2_gram819_checked : box17503_2_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram813_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram819_run box17503_2_gram819_left_eq box17503_2_gram819_right_eq box17503_2_gram820_checked box17503_2_gram821_checked

def box17503_2_gram813 : Tree 11 := .split 3 0x51a4a371a041 1 8 (170531361739392) box17503_2_gram814 box17503_2_gram819
private theorem box17503_2_gram813_checked : box17503_2_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram809_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram813_run box17503_2_gram813_left_eq box17503_2_gram813_right_eq box17503_2_gram814_checked box17503_2_gram819_checked

def box17503_2_gram809 : Tree 11 := .split 1 0xa083 1 10 (118038431887946) box17503_2_gram810 box17503_2_gram813
private theorem box17503_2_gram809_checked : box17503_2_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram785_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram809_run box17503_2_gram809_left_eq box17503_2_gram809_right_eq box17503_2_gram810_checked box17503_2_gram813_checked

def box17503_2_gram785 : Tree 11 := .split 1 0x8431 8 10 (-14746568900761) box17503_2_gram786 box17503_2_gram809
theorem box17503_2_gram785_checked : box17503_2_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram771_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram785_run box17503_2_gram785_left_eq box17503_2_gram785_right_eq box17503_2_gram786_checked box17503_2_gram809_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
