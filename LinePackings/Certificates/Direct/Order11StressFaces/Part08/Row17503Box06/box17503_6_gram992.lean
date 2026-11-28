module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram992_run : box17503_6_gram991_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram991_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram991_left

private def box17503_6_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram991_left 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram992_left : Option (Grid 11) := box17503_6_gram992_leftRows.map Grid.ofRows
private theorem box17503_6_gram992_left_eq : splitChild? row17503Orientation.signs box17503_6_gram991_left 0 0 8 10 (-19150761106381) false = box17503_6_gram992_left := by decide +kernel

private def box17503_6_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram991_left 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram992_right : Option (Grid 11) := box17503_6_gram992_rightRows.map Grid.ofRows
private theorem box17503_6_gram992_right_eq : splitChild? row17503Orientation.signs box17503_6_gram991_left 0 0 8 10 (-19150761106381) true = box17503_6_gram992_right := by decide +kernel

private theorem box17503_6_gram993_run : box17503_6_gram992_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram992_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram992_left

private def box17503_6_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram992_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram993_left : Option (Grid 11) := box17503_6_gram993_leftRows.map Grid.ofRows
private theorem box17503_6_gram993_left_eq : splitChild? row17503Orientation.signs box17503_6_gram992_left 0 0 1 8 (172583114980650) false = box17503_6_gram993_left := by decide +kernel

private def box17503_6_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram992_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram993_right : Option (Grid 11) := box17503_6_gram993_rightRows.map Grid.ofRows
private theorem box17503_6_gram993_right_eq : splitChild? row17503Orientation.signs box17503_6_gram992_left 0 0 1 8 (172583114980650) true = box17503_6_gram993_right := by decide +kernel

private def box17503_6_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram993_left.bind (run row17503Orientation.signs 7 0x91835183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_6_gram994_run0 : Option (Grid 11) := box17503_6_gram994_run0Rows.map Grid.ofRows
private theorem box17503_6_gram994_run0_eq : (box17503_6_gram993_left.bind (run row17503Orientation.signs 7 0x91835183a08153a8a083a3818031)) = box17503_6_gram994_run0 := by decide +kernel

private theorem box17503_6_gram994_run : box17503_6_gram993_left.bind (run row17503Orientation.signs 7 0x91835183a08153a8a083a3818031) = box17503_6_gram994_run0 :=
  box17503_6_gram994_run0_eq

private def box17503_6_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram994_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram994_left : Option (Grid 11) := box17503_6_gram994_leftRows.map Grid.ofRows
private theorem box17503_6_gram994_left_eq : splitChild? row17503Orientation.signs box17503_6_gram994_run0 0 0 1 10 (108188775249349) false = box17503_6_gram994_left := by decide +kernel

private def box17503_6_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram994_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram994_right : Option (Grid 11) := box17503_6_gram994_rightRows.map Grid.ofRows
private theorem box17503_6_gram994_right_eq : splitChild? row17503Orientation.signs box17503_6_gram994_run0 0 0 1 10 (108188775249349) true = box17503_6_gram994_right := by decide +kernel

private def box17503_6_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram994_left.bind (run row17503Orientation.signs 8 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a25175a871a851a8918487a384a1a381a371))).map Grid.toRows)
private def box17503_6_gram995_run0 : Option (Grid 11) := box17503_6_gram995_run0Rows.map Grid.ofRows
private theorem box17503_6_gram995_run0_eq : (box17503_6_gram994_left.bind (run row17503Orientation.signs 8 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a25175a871a851a8918487a384a1a381a371)) = box17503_6_gram995_run0 := by decide +kernel

private def box17503_6_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram995_run0.bind (run row17503Orientation.signs 8 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a251))).map Grid.toRows)
private def box17503_6_gram995_run8 : Option (Grid 11) := box17503_6_gram995_run8Rows.map Grid.ofRows
private theorem box17503_6_gram995_run8_eq : (box17503_6_gram995_run0.bind (run row17503Orientation.signs 8 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a251)) = box17503_6_gram995_run8 := by decide +kernel

private def box17503_6_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram995_run8.bind (run row17503Orientation.signs 8 0x9276728592a19781a25182a021a071a85187a087a974))).map Grid.toRows)
private def box17503_6_gram995_run16 : Option (Grid 11) := box17503_6_gram995_run16Rows.map Grid.ofRows
private theorem box17503_6_gram995_run16_eq : (box17503_6_gram995_run8.bind (run row17503Orientation.signs 8 0x9276728592a19781a25182a021a071a85187a087a974)) = box17503_6_gram995_run16 := by decide +kernel

private def box17503_6_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram995_run16.bind (run row17503Orientation.signs 3 0x9276728592a1))).map Grid.toRows)
private def box17503_6_gram995_run24 : Option (Grid 11) := box17503_6_gram995_run24Rows.map Grid.ofRows
private theorem box17503_6_gram995_run24_eq : (box17503_6_gram995_run16.bind (run row17503Orientation.signs 3 0x9276728592a1)) = box17503_6_gram995_run24 := by decide +kernel

private theorem box17503_6_gram995_run : box17503_6_gram994_left.bind (run row17503Orientation.signs 27 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a25175a871a851a8918487a384a1a381a371) = box17503_6_gram995_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a25175a871a851a8918487a384a1a381a371 box17503_6_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a251 box17503_6_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9276728592a19781a25182a021a071a85187a087a974 box17503_6_gram995_run16_eq (box17503_6_gram995_run24_eq)))

def box17503_6_gram995 : Tree 11 := .close 27 0x9276728592a19781a25182a021a071a85187a087a9749783708387a175a174a174819381a25175a871a851a8918487a384a1a381a371
private theorem box17503_6_gram995_checked : box17503_6_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram994_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram995_run (by decide +kernel)

private def box17503_6_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram994_right.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a19381a25151a851a4918487a384a1a371))).map Grid.toRows)
private def box17503_6_gram996_run0 : Option (Grid 11) := box17503_6_gram996_run0Rows.map Grid.ofRows
private theorem box17503_6_gram996_run0_eq : (box17503_6_gram994_right.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a19381a25151a851a4918487a384a1a371)) = box17503_6_gram996_run0 := by decide +kernel

private def box17503_6_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram996_run0.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a1))).map Grid.toRows)
private def box17503_6_gram996_run8 : Option (Grid 11) := box17503_6_gram996_run8Rows.map Grid.ofRows
private theorem box17503_6_gram996_run8_eq : (box17503_6_gram996_run0.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a1)) = box17503_6_gram996_run8 := by decide +kernel

private def box17503_6_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram996_run8.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97474a19781))).map Grid.toRows)
private def box17503_6_gram996_run16 : Option (Grid 11) := box17503_6_gram996_run16Rows.map Grid.ofRows
private theorem box17503_6_gram996_run16_eq : (box17503_6_gram996_run8.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97474a19781)) = box17503_6_gram996_run16 := by decide +kernel

private def box17503_6_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram996_run16.bind (run row17503Orientation.signs 3 0x923193212130))).map Grid.toRows)
private def box17503_6_gram996_run24 : Option (Grid 11) := box17503_6_gram996_run24Rows.map Grid.ofRows
private theorem box17503_6_gram996_run24_eq : (box17503_6_gram996_run16.bind (run row17503Orientation.signs 3 0x923193212130)) = box17503_6_gram996_run24 := by decide +kernel

private theorem box17503_6_gram996_run : box17503_6_gram994_right.bind (run row17503Orientation.signs 27 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a19381a25151a851a4918487a384a1a371) = box17503_6_gram996_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a19381a25151a851a4918487a384a1a371 box17503_6_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a1 box17503_6_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x923193212130321021a99276a2857285a97474a19781 box17503_6_gram996_run16_eq (box17503_6_gram996_run24_eq)))

def box17503_6_gram996 : Tree 11 := .close 27 0x923193212130321021a99276a2857285a97474a19781745182a071a8a087918387a175a154a19381a25151a851a4918487a384a1a371
private theorem box17503_6_gram996_checked : box17503_6_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram996_run (by decide +kernel)

def box17503_6_gram994 : Tree 11 := .split 7 0x91835183a08153a8a083a3818031 1 10 (108188775249349) box17503_6_gram995 box17503_6_gram996
private theorem box17503_6_gram994_checked : box17503_6_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram993_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram994_run box17503_6_gram994_left_eq box17503_6_gram994_right_eq box17503_6_gram995_checked box17503_6_gram996_checked

private def box17503_6_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram993_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_6_gram997_run0 : Option (Grid 11) := box17503_6_gram997_run0Rows.map Grid.ofRows
private theorem box17503_6_gram997_run0_eq : (box17503_6_gram993_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_6_gram997_run0 := by decide +kernel

private theorem box17503_6_gram997_run : box17503_6_gram993_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_6_gram997_run0 :=
  box17503_6_gram997_run0_eq

private def box17503_6_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram997_run0 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram997_left : Option (Grid 11) := box17503_6_gram997_leftRows.map Grid.ofRows
private theorem box17503_6_gram997_left_eq : splitChild? row17503Orientation.signs box17503_6_gram997_run0 0 0 1 10 (108188775249349) false = box17503_6_gram997_left := by decide +kernel

private def box17503_6_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram997_run0 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram997_right : Option (Grid 11) := box17503_6_gram997_rightRows.map Grid.ofRows
private theorem box17503_6_gram997_right_eq : splitChild? row17503Orientation.signs box17503_6_gram997_run0 0 0 1 10 (108188775249349) true = box17503_6_gram997_right := by decide +kernel

private def box17503_6_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram997_left.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183708387a19381745187a5918375a154a151a8918484a1a081))).map Grid.toRows)
private def box17503_6_gram998_run0 : Option (Grid 11) := box17503_6_gram998_run0Rows.map Grid.ofRows
private theorem box17503_6_gram998_run0_eq : (box17503_6_gram997_left.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183708387a19381745187a5918375a154a151a8918484a1a081)) = box17503_6_gram998_run0 := by decide +kernel

private def box17503_6_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram998_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183708387a193817451))).map Grid.toRows)
private def box17503_6_gram998_run8 : Option (Grid 11) := box17503_6_gram998_run8Rows.map Grid.ofRows
private theorem box17503_6_gram998_run8_eq : (box17503_6_gram998_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183708387a193817451)) = box17503_6_gram998_run8 := by decide +kernel

private def box17503_6_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram998_run8.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_6_gram998_run16 : Option (Grid 11) := box17503_6_gram998_run16Rows.map Grid.ofRows
private theorem box17503_6_gram998_run16_eq : (box17503_6_gram998_run8.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_6_gram998_run16 := by decide +kernel

private theorem box17503_6_gram998_run : box17503_6_gram997_left.bind (run row17503Orientation.signs 19 0x9183938191839381918393819183708387a19381745187a5918375a154a151a8918484a1a081) = box17503_6_gram998_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9183938191839381918393819183708387a19381745187a5918375a154a151a8918484a1a081 box17503_6_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9183938191839381918393819183708387a193817451 box17503_6_gram998_run8_eq (box17503_6_gram998_run16_eq))

private def box17503_6_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram998_run16 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram998_left : Option (Grid 11) := box17503_6_gram998_leftRows.map Grid.ofRows
private theorem box17503_6_gram998_left_eq : splitChild? row17503Orientation.signs box17503_6_gram998_run16 0 0 8 10 (-31870477412520) false = box17503_6_gram998_left := by decide +kernel

private def box17503_6_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram998_run16 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram998_right : Option (Grid 11) := box17503_6_gram998_rightRows.map Grid.ofRows
private theorem box17503_6_gram998_right_eq : splitChild? row17503Orientation.signs box17503_6_gram998_run16 0 0 8 10 (-31870477412520) true = box17503_6_gram998_right := by decide +kernel

private def box17503_6_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram998_left.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a08775a174a19781a25175a871a851a8a941))).map Grid.toRows)
private def box17503_6_gram999_run0 : Option (Grid 11) := box17503_6_gram999_run0Rows.map Grid.ofRows
private theorem box17503_6_gram999_run0_eq : (box17503_6_gram998_left.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a08775a174a19781a25175a871a851a8a941)) = box17503_6_gram999_run0 := by decide +kernel

private def box17503_6_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram999_run0.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a087))).map Grid.toRows)
private def box17503_6_gram999_run8 : Option (Grid 11) := box17503_6_gram999_run8Rows.map Grid.ofRows
private theorem box17503_6_gram999_run8_eq : (box17503_6_gram999_run0.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a087)) = box17503_6_gram999_run8 := by decide +kernel

private def box17503_6_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram999_run8.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a2857285))).map Grid.toRows)
private def box17503_6_gram999_run16 : Option (Grid 11) := box17503_6_gram999_run16Rows.map Grid.ofRows
private theorem box17503_6_gram999_run16_eq : (box17503_6_gram999_run8.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a2857285)) = box17503_6_gram999_run16 := by decide +kernel

private def box17503_6_gram999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram999_run16.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a1))).map Grid.toRows)
private def box17503_6_gram999_run24 : Option (Grid 11) := box17503_6_gram999_run24Rows.map Grid.ofRows
private theorem box17503_6_gram999_run24_eq : (box17503_6_gram999_run16.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a285728597a4829491a2a98292a1)) = box17503_6_gram999_run24 := by decide +kernel

private def box17503_6_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram999_run24.bind (run row17503Orientation.signs 5 0xa941a9212130321021a9))).map Grid.toRows)
private def box17503_6_gram999_run32 : Option (Grid 11) := box17503_6_gram999_run32Rows.map Grid.ofRows
private theorem box17503_6_gram999_run32_eq : (box17503_6_gram999_run24.bind (run row17503Orientation.signs 5 0xa941a9212130321021a9)) = box17503_6_gram999_run32 := by decide +kernel

private theorem box17503_6_gram999_run : box17503_6_gram998_left.bind (run row17503Orientation.signs 37 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a08775a174a19781a25175a871a851a8a941) = box17503_6_gram999_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a08775a174a19781a25175a871a851a8a941 box17503_6_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a087 box17503_6_gram999_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a2857285 box17503_6_gram999_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a9212130321021a99276a285728597a4829491a2a98292a1 box17503_6_gram999_run24_eq (box17503_6_gram999_run32_eq))))

def box17503_6_gram999 : Tree 11 := .close 37 0xa941a9212130321021a99276a285728597a4829491a2a98292a142a1425182a021a042989276a285728592a182a021a0a28582a0a28582a0a08775a174a19781a25175a871a851a8a941
private theorem box17503_6_gram999_checked : box17503_6_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram998_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram999_run (by decide +kernel)

private def box17503_6_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram998_right.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251703171a851a84398a387918487a184a1))).map Grid.toRows)
private def box17503_6_gram1000_run0 : Option (Grid 11) := box17503_6_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1000_run0_eq : (box17503_6_gram998_right.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251703171a851a84398a387918487a184a1)) = box17503_6_gram1000_run0 := by decide +kernel

private def box17503_6_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1000_run0.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251))).map Grid.toRows)
private def box17503_6_gram1000_run8 : Option (Grid 11) := box17503_6_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1000_run8_eq : (box17503_6_gram1000_run0.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251)) = box17503_6_gram1000_run8 := by decide +kernel

private def box17503_6_gram1000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1000_run8.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a28592857285954382a097a893a853a843a7))).map Grid.toRows)
private def box17503_6_gram1000_run16 : Option (Grid 11) := box17503_6_gram1000_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1000_run16_eq : (box17503_6_gram1000_run8.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a28592857285954382a097a893a853a843a7)) = box17503_6_gram1000_run16 := by decide +kernel

private def box17503_6_gram1000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1000_run16.bind (run row17503Orientation.signs 6 0x312021a9a28772969276a285))).map Grid.toRows)
private def box17503_6_gram1000_run24 : Option (Grid 11) := box17503_6_gram1000_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1000_run24_eq : (box17503_6_gram1000_run16.bind (run row17503Orientation.signs 6 0x312021a9a28772969276a285)) = box17503_6_gram1000_run24 := by decide +kernel

private theorem box17503_6_gram1000_run : box17503_6_gram998_right.bind (run row17503Orientation.signs 30 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251703171a851a84398a387918487a184a1) = box17503_6_gram1000_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251703171a851a84398a387918487a184a1 box17503_6_gram1000_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251 box17503_6_gram1000_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a9a28772969276a28592857285954382a097a893a853a843a7 box17503_6_gram1000_run16_eq (box17503_6_gram1000_run24_eq)))

def box17503_6_gram1000 : Tree 11 := .close 30 0x312021a9a28772969276a28592857285954382a097a893a853a843a7a087a97475a174a154a19781a371a251703171a851a84398a387918487a184a1
private theorem box17503_6_gram1000_checked : box17503_6_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram998_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1000_run (by decide +kernel)

def box17503_6_gram998 : Tree 11 := .split 19 0x9183938191839381918393819183708387a19381745187a5918375a154a151a8918484a1a081 8 10 (-31870477412520) box17503_6_gram999 box17503_6_gram1000
private theorem box17503_6_gram998_checked : box17503_6_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram997_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram998_run box17503_6_gram998_left_eq box17503_6_gram998_right_eq box17503_6_gram999_checked box17503_6_gram1000_checked

private def box17503_6_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram997_right.bind (run row17503Orientation.signs 8 0x71a491839381745187a5918375a154a1938151a851a49184918384a1a371))).map Grid.toRows)
private def box17503_6_gram1001_run0 : Option (Grid 11) := box17503_6_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1001_run0_eq : (box17503_6_gram997_right.bind (run row17503Orientation.signs 8 0x71a491839381745187a5918375a154a1938151a851a49184918384a1a371)) = box17503_6_gram1001_run0 := by decide +kernel

private def box17503_6_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1001_run0.bind (run row17503Orientation.signs 7 0x71a491839381745187a5918375a1))).map Grid.toRows)
private def box17503_6_gram1001_run8 : Option (Grid 11) := box17503_6_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1001_run8_eq : (box17503_6_gram1001_run0.bind (run row17503Orientation.signs 7 0x71a491839381745187a5918375a1)) = box17503_6_gram1001_run8 := by decide +kernel

private theorem box17503_6_gram1001_run : box17503_6_gram997_right.bind (run row17503Orientation.signs 15 0x71a491839381745187a5918375a154a1938151a851a49184918384a1a371) = box17503_6_gram1001_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x71a491839381745187a5918375a154a1938151a851a49184918384a1a371 box17503_6_gram1001_run0_eq (box17503_6_gram1001_run8_eq)

private def box17503_6_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1001_run8 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1001_left : Option (Grid 11) := box17503_6_gram1001_leftRows.map Grid.ofRows
private theorem box17503_6_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1001_run8 0 0 8 10 (-31870477412520) false = box17503_6_gram1001_left := by decide +kernel

private def box17503_6_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1001_run8 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1001_right : Option (Grid 11) := box17503_6_gram1001_rightRows.map Grid.ofRows
private theorem box17503_6_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1001_run8 0 0 8 10 (-31870477412520) true = box17503_6_gram1001_right := by decide +kernel

private def box17503_6_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1001_left.bind (run row17503Orientation.signs 3 0xa251903151a8))).map Grid.toRows)
private def box17503_6_gram1002_run0 : Option (Grid 11) := box17503_6_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1002_run0_eq : (box17503_6_gram1001_left.bind (run row17503Orientation.signs 3 0xa251903151a8)) = box17503_6_gram1002_run0 := by decide +kernel

private theorem box17503_6_gram1002_run : box17503_6_gram1001_left.bind (run row17503Orientation.signs 3 0xa251903151a8) = box17503_6_gram1002_run0 :=
  box17503_6_gram1002_run0_eq

private def box17503_6_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1002_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1002_left : Option (Grid 11) := box17503_6_gram1002_leftRows.map Grid.ofRows
private theorem box17503_6_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1002_run0 0 0 1 8 (184904952186484) false = box17503_6_gram1002_left := by decide +kernel

private def box17503_6_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1002_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1002_right : Option (Grid 11) := box17503_6_gram1002_rightRows.map Grid.ofRows
private theorem box17503_6_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1002_run0 0 0 1 8 (184904952186484) true = box17503_6_gram1002_right := by decide +kernel

private def box17503_6_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1002_left.bind (run row17503Orientation.signs 8 0x8051512021a992769781a2517251a941215075a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_6_gram1003_run0 : Option (Grid 11) := box17503_6_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1003_run0_eq : (box17503_6_gram1002_left.bind (run row17503Orientation.signs 8 0x8051512021a992769781a2517251a941215075a851a850a8a0879184918387a184a19381a0818031)) = box17503_6_gram1003_run0 := by decide +kernel

private def box17503_6_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1003_run0.bind (run row17503Orientation.signs 8 0x8051512021a992769781a2517251a941215075a851a850a8))).map Grid.toRows)
private def box17503_6_gram1003_run8 : Option (Grid 11) := box17503_6_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1003_run8_eq : (box17503_6_gram1003_run0.bind (run row17503Orientation.signs 8 0x8051512021a992769781a2517251a941215075a851a850a8)) = box17503_6_gram1003_run8 := by decide +kernel

private def box17503_6_gram1003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1003_run8.bind (run row17503Orientation.signs 4 0x8051512021a99276))).map Grid.toRows)
private def box17503_6_gram1003_run16 : Option (Grid 11) := box17503_6_gram1003_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1003_run16_eq : (box17503_6_gram1003_run8.bind (run row17503Orientation.signs 4 0x8051512021a99276)) = box17503_6_gram1003_run16 := by decide +kernel

private theorem box17503_6_gram1003_run : box17503_6_gram1002_left.bind (run row17503Orientation.signs 20 0x8051512021a992769781a2517251a941215075a851a850a8a0879184918387a184a19381a0818031) = box17503_6_gram1003_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8051512021a992769781a2517251a941215075a851a850a8a0879184918387a184a19381a0818031 box17503_6_gram1003_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8051512021a992769781a2517251a941215075a851a850a8 box17503_6_gram1003_run8_eq (box17503_6_gram1003_run16_eq))

def box17503_6_gram1003 : Tree 11 := .close 20 0x8051512021a992769781a2517251a941215075a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_6_gram1003_checked : box17503_6_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1002_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1003_run (by decide +kernel)

private def box17503_6_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1002_right.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1004_run0 : Option (Grid 11) := box17503_6_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1004_run0_eq : (box17503_6_gram1002_right.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a850a89184918384a1a3819381a0818031)) = box17503_6_gram1004_run0 := by decide +kernel

private def box17503_6_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1004_run0.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a8))).map Grid.toRows)
private def box17503_6_gram1004_run8 : Option (Grid 11) := box17503_6_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1004_run8_eq : (box17503_6_gram1004_run0.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a8)) = box17503_6_gram1004_run8 := by decide +kernel

private def box17503_6_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1004_run8.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a1))).map Grid.toRows)
private def box17503_6_gram1004_run16 : Option (Grid 11) := box17503_6_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1004_run16_eq : (box17503_6_gram1004_run8.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a1)) = box17503_6_gram1004_run16 := by decide +kernel

private def box17503_6_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1004_run16.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a285928591839543))).map Grid.toRows)
private def box17503_6_gram1004_run24 : Option (Grid 11) := box17503_6_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1004_run24_eq : (box17503_6_gram1004_run16.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a285928591839543)) = box17503_6_gram1004_run24 := by decide +kernel

private def box17503_6_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1004_run24.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a9))).map Grid.toRows)
private def box17503_6_gram1004_run32 : Option (Grid 11) := box17503_6_gram1004_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1004_run32_eq : (box17503_6_gram1004_run24.bind (run row17503Orientation.signs 8 0x709370929762905292a1a2717251a9412130321021a9)) = box17503_6_gram1004_run32 := by decide +kernel

private def box17503_6_gram1004_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1004_run32.bind (run row17503Orientation.signs 3 0x709370929762))).map Grid.toRows)
private def box17503_6_gram1004_run40 : Option (Grid 11) := box17503_6_gram1004_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1004_run40_eq : (box17503_6_gram1004_run32.bind (run row17503Orientation.signs 3 0x709370929762)) = box17503_6_gram1004_run40 := by decide +kernel

private theorem box17503_6_gram1004_run : box17503_6_gram1002_right.bind (run row17503Orientation.signs 43 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a850a89184918384a1a3819381a0818031) = box17503_6_gram1004_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a850a89184918384a1a3819381a0818031 box17503_6_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a8 box17503_6_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a1 box17503_6_gram1004_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a285928591839543 box17503_6_gram1004_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x709370929762905292a1a2717251a9412130321021a9 box17503_6_gram1004_run32_eq (box17503_6_gram1004_run40_eq)))))

def box17503_6_gram1004 : Tree 11 := .close 43 0x709370929762905292a1a2717251a9412130321021a993a890a872969276a28592859183954397a17251a94182a093a8a285918375a154a193814381a94182a0215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_6_gram1004_checked : box17503_6_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1002_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1004_run (by decide +kernel)

def box17503_6_gram1002 : Tree 11 := .split 3 0xa251903151a8 1 8 (184904952186484) box17503_6_gram1003 box17503_6_gram1004
private theorem box17503_6_gram1002_checked : box17503_6_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1001_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1002_run box17503_6_gram1002_left_eq box17503_6_gram1002_right_eq box17503_6_gram1003_checked box17503_6_gram1004_checked

private def box17503_6_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1001_right.bind (run row17503Orientation.signs 8 0x97a8a9419783918393a893817251a941918375a1938151a8918487a184a19031))).map Grid.toRows)
private def box17503_6_gram1005_run0 : Option (Grid 11) := box17503_6_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1005_run0_eq : (box17503_6_gram1001_right.bind (run row17503Orientation.signs 8 0x97a8a9419783918393a893817251a941918375a1938151a8918487a184a19031)) = box17503_6_gram1005_run0 := by decide +kernel

private def box17503_6_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1005_run0.bind (run row17503Orientation.signs 8 0x97a8a9419783918393a893817251a941))).map Grid.toRows)
private def box17503_6_gram1005_run8 : Option (Grid 11) := box17503_6_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1005_run8_eq : (box17503_6_gram1005_run0.bind (run row17503Orientation.signs 8 0x97a8a9419783918393a893817251a941)) = box17503_6_gram1005_run8 := by decide +kernel

private theorem box17503_6_gram1005_run : box17503_6_gram1001_right.bind (run row17503Orientation.signs 16 0x97a8a9419783918393a893817251a941918375a1938151a8918487a184a19031) = box17503_6_gram1005_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x97a8a9419783918393a893817251a941918375a1938151a8918487a184a19031 box17503_6_gram1005_run0_eq (box17503_6_gram1005_run8_eq)

private def box17503_6_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1005_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1005_left : Option (Grid 11) := box17503_6_gram1005_leftRows.map Grid.ofRows
private theorem box17503_6_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1005_run8 0 0 1 8 (184904952186484) false = box17503_6_gram1005_left := by decide +kernel

private def box17503_6_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1005_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1005_right : Option (Grid 11) := box17503_6_gram1005_rightRows.map Grid.ofRows
private theorem box17503_6_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1005_run8 0 0 1 8 (184904952186484) true = box17503_6_gram1005_right := by decide +kernel

private def box17503_6_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1005_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251215051a890a850a8a0879276918487a184a1a0818031))).map Grid.toRows)
private def box17503_6_gram1006_run0 : Option (Grid 11) := box17503_6_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1006_run0_eq : (box17503_6_gram1005_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251215051a890a850a8a0879276918487a184a1a0818031)) = box17503_6_gram1006_run0 := by decide +kernel

private def box17503_6_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1006_run0.bind (run row17503Orientation.signs 7 0x905295a192a1a251215051a890a8))).map Grid.toRows)
private def box17503_6_gram1006_run8 : Option (Grid 11) := box17503_6_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1006_run8_eq : (box17503_6_gram1006_run0.bind (run row17503Orientation.signs 7 0x905295a192a1a251215051a890a8)) = box17503_6_gram1006_run8 := by decide +kernel

private theorem box17503_6_gram1006_run : box17503_6_gram1005_left.bind (run row17503Orientation.signs 15 0x905295a192a1a251215051a890a850a8a0879276918487a184a1a0818031) = box17503_6_gram1006_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905295a192a1a251215051a890a850a8a0879276918487a184a1a0818031 box17503_6_gram1006_run0_eq (box17503_6_gram1006_run8_eq)

def box17503_6_gram1006 : Tree 11 := .close 15 0x905295a192a1a251215051a890a850a8a0879276918487a184a1a0818031
private theorem box17503_6_gram1006_checked : box17503_6_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1005_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1006_run (by decide +kernel)

private def box17503_6_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1005_right.bind (run row17503Orientation.signs 8 0x8094905295a192a1a251a941403151a850a8439892769184918384a14381a0818031))).map Grid.toRows)
private def box17503_6_gram1007_run0 : Option (Grid 11) := box17503_6_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1007_run0_eq : (box17503_6_gram1005_right.bind (run row17503Orientation.signs 8 0x8094905295a192a1a251a941403151a850a8439892769184918384a14381a0818031)) = box17503_6_gram1007_run0 := by decide +kernel

private def box17503_6_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1007_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a1a251a941403151a850a8))).map Grid.toRows)
private def box17503_6_gram1007_run8 : Option (Grid 11) := box17503_6_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1007_run8_eq : (box17503_6_gram1007_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a1a251a941403151a850a8)) = box17503_6_gram1007_run8 := by decide +kernel

private def box17503_6_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1007_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1007_run16 : Option (Grid 11) := box17503_6_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1007_run16_eq : (box17503_6_gram1007_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1007_run16 := by decide +kernel

private theorem box17503_6_gram1007_run : box17503_6_gram1005_right.bind (run row17503Orientation.signs 17 0x8094905295a192a1a251a941403151a850a8439892769184918384a14381a0818031) = box17503_6_gram1007_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905295a192a1a251a941403151a850a8439892769184918384a14381a0818031 box17503_6_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905295a192a1a251a941403151a850a8 box17503_6_gram1007_run8_eq (box17503_6_gram1007_run16_eq))

def box17503_6_gram1007 : Tree 11 := .close 17 0x8094905295a192a1a251a941403151a850a8439892769184918384a14381a0818031
private theorem box17503_6_gram1007_checked : box17503_6_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1005_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1007_run (by decide +kernel)

def box17503_6_gram1005 : Tree 11 := .split 16 0x97a8a9419783918393a893817251a941918375a1938151a8918487a184a19031 1 8 (184904952186484) box17503_6_gram1006 box17503_6_gram1007
private theorem box17503_6_gram1005_checked : box17503_6_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1001_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1005_run box17503_6_gram1005_left_eq box17503_6_gram1005_right_eq box17503_6_gram1006_checked box17503_6_gram1007_checked

def box17503_6_gram1001 : Tree 11 := .split 15 0x71a491839381745187a5918375a154a1938151a851a49184918384a1a371 8 10 (-31870477412520) box17503_6_gram1002 box17503_6_gram1005
private theorem box17503_6_gram1001_checked : box17503_6_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram997_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1001_run box17503_6_gram1001_left_eq box17503_6_gram1001_right_eq box17503_6_gram1002_checked box17503_6_gram1005_checked

def box17503_6_gram997 : Tree 11 := .split 4 0xa083a38184318031 1 10 (108188775249349) box17503_6_gram998 box17503_6_gram1001
private theorem box17503_6_gram997_checked : box17503_6_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram993_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram997_run box17503_6_gram997_left_eq box17503_6_gram997_right_eq box17503_6_gram998_checked box17503_6_gram1001_checked

def box17503_6_gram993 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram994 box17503_6_gram997
private theorem box17503_6_gram993_checked : box17503_6_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram992_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram993_run box17503_6_gram993_left_eq box17503_6_gram993_right_eq box17503_6_gram994_checked box17503_6_gram997_checked

private def box17503_6_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram992_right.bind (run row17503Orientation.signs 3 0x84a554a151a8))).map Grid.toRows)
private def box17503_6_gram1008_run0 : Option (Grid 11) := box17503_6_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1008_run0_eq : (box17503_6_gram992_right.bind (run row17503Orientation.signs 3 0x84a554a151a8)) = box17503_6_gram1008_run0 := by decide +kernel

private theorem box17503_6_gram1008_run : box17503_6_gram992_right.bind (run row17503Orientation.signs 3 0x84a554a151a8) = box17503_6_gram1008_run0 :=
  box17503_6_gram1008_run0_eq

private def box17503_6_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1008_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1008_left : Option (Grid 11) := box17503_6_gram1008_leftRows.map Grid.ofRows
private theorem box17503_6_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1008_run0 0 0 1 8 (172583114980650) false = box17503_6_gram1008_left := by decide +kernel

private def box17503_6_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1008_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1008_right : Option (Grid 11) := box17503_6_gram1008_rightRows.map Grid.ofRows
private theorem box17503_6_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1008_run0 0 0 1 8 (172583114980650) true = box17503_6_gram1008_right := by decide +kernel

private def box17503_6_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1008_left.bind (run row17503Orientation.signs 8 0x87a391839381a387918487a3918384a1a3818031))).map Grid.toRows)
private def box17503_6_gram1009_run0 : Option (Grid 11) := box17503_6_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1009_run0_eq : (box17503_6_gram1008_left.bind (run row17503Orientation.signs 8 0x87a391839381a387918487a3918384a1a3818031)) = box17503_6_gram1009_run0 := by decide +kernel

private def box17503_6_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1009_run0.bind (run row17503Orientation.signs 2 0x87a39183))).map Grid.toRows)
private def box17503_6_gram1009_run8 : Option (Grid 11) := box17503_6_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1009_run8_eq : (box17503_6_gram1009_run0.bind (run row17503Orientation.signs 2 0x87a39183)) = box17503_6_gram1009_run8 := by decide +kernel

private theorem box17503_6_gram1009_run : box17503_6_gram1008_left.bind (run row17503Orientation.signs 10 0x87a391839381a387918487a3918384a1a3818031) = box17503_6_gram1009_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a391839381a387918487a3918384a1a3818031 box17503_6_gram1009_run0_eq (box17503_6_gram1009_run8_eq)

private def box17503_6_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1009_run8 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram1009_left : Option (Grid 11) := box17503_6_gram1009_leftRows.map Grid.ofRows
private theorem box17503_6_gram1009_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1009_run8 0 0 1 10 (108188775249349) false = box17503_6_gram1009_left := by decide +kernel

private def box17503_6_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1009_run8 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram1009_right : Option (Grid 11) := box17503_6_gram1009_rightRows.map Grid.ofRows
private theorem box17503_6_gram1009_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1009_run8 0 0 1 10 (108188775249349) true = box17503_6_gram1009_right := by decide +kernel

private def box17503_6_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1009_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_6_gram1010_run0 : Option (Grid 11) := box17503_6_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1010_run0_eq : (box17503_6_gram1009_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_6_gram1010_run0 := by decide +kernel

private theorem box17503_6_gram1010_run : box17503_6_gram1009_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_6_gram1010_run0 :=
  box17503_6_gram1010_run0_eq

def box17503_6_gram1010 : Tree 11 := .close 1 0x87a1
private theorem box17503_6_gram1010_checked : box17503_6_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1009_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1010_run (by decide +kernel)

private def box17503_6_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1009_right.bind (run row17503Orientation.signs 8 0x92769781923132702170723093a871a8a387918491837083817387a184a1a941))).map Grid.toRows)
private def box17503_6_gram1011_run0 : Option (Grid 11) := box17503_6_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1011_run0_eq : (box17503_6_gram1009_right.bind (run row17503Orientation.signs 8 0x92769781923132702170723093a871a8a387918491837083817387a184a1a941)) = box17503_6_gram1011_run0 := by decide +kernel

private def box17503_6_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1011_run0.bind (run row17503Orientation.signs 8 0x92769781923132702170723093a871a8))).map Grid.toRows)
private def box17503_6_gram1011_run8 : Option (Grid 11) := box17503_6_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1011_run8_eq : (box17503_6_gram1011_run0.bind (run row17503Orientation.signs 8 0x92769781923132702170723093a871a8)) = box17503_6_gram1011_run8 := by decide +kernel

private theorem box17503_6_gram1011_run : box17503_6_gram1009_right.bind (run row17503Orientation.signs 16 0x92769781923132702170723093a871a8a387918491837083817387a184a1a941) = box17503_6_gram1011_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x92769781923132702170723093a871a8a387918491837083817387a184a1a941 box17503_6_gram1011_run0_eq (box17503_6_gram1011_run8_eq)

def box17503_6_gram1011 : Tree 11 := .close 16 0x92769781923132702170723093a871a8a387918491837083817387a184a1a941
private theorem box17503_6_gram1011_checked : box17503_6_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1009_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1011_run (by decide +kernel)

def box17503_6_gram1009 : Tree 11 := .split 10 0x87a391839381a387918487a3918384a1a3818031 1 10 (108188775249349) box17503_6_gram1010 box17503_6_gram1011
private theorem box17503_6_gram1009_checked : box17503_6_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1008_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1009_run box17503_6_gram1009_left_eq box17503_6_gram1009_right_eq box17503_6_gram1010_checked box17503_6_gram1011_checked

private def box17503_6_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1008_right.bind (run row17503Orientation.signs 8 0x9183938191839381904151a89184918384a184318031))).map Grid.toRows)
private def box17503_6_gram1012_run0 : Option (Grid 11) := box17503_6_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1012_run0_eq : (box17503_6_gram1008_right.bind (run row17503Orientation.signs 8 0x9183938191839381904151a89184918384a184318031)) = box17503_6_gram1012_run0 := by decide +kernel

private def box17503_6_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1012_run0.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_6_gram1012_run8 : Option (Grid 11) := box17503_6_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1012_run8_eq : (box17503_6_gram1012_run0.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_6_gram1012_run8 := by decide +kernel

private theorem box17503_6_gram1012_run : box17503_6_gram1008_right.bind (run row17503Orientation.signs 11 0x9183938191839381904151a89184918384a184318031) = box17503_6_gram1012_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9183938191839381904151a89184918384a184318031 box17503_6_gram1012_run0_eq (box17503_6_gram1012_run8_eq)

private def box17503_6_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1012_run8 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram1012_left : Option (Grid 11) := box17503_6_gram1012_leftRows.map Grid.ofRows
private theorem box17503_6_gram1012_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1012_run8 0 0 1 10 (108188775249349) false = box17503_6_gram1012_left := by decide +kernel

private def box17503_6_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1012_run8 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram1012_right : Option (Grid 11) := box17503_6_gram1012_rightRows.map Grid.ofRows
private theorem box17503_6_gram1012_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1012_run8 0 0 1 10 (108188775249349) true = box17503_6_gram1012_right := by decide +kernel

private def box17503_6_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1012_left.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a8717451a941873171a887a5918475a184a1))).map Grid.toRows)
private def box17503_6_gram1013_run0 : Option (Grid 11) := box17503_6_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1013_run0_eq : (box17503_6_gram1012_left.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a8717451a941873171a887a5918475a184a1)) = box17503_6_gram1013_run0 := by decide +kernel

private def box17503_6_gram1013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1013_run0.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a871))).map Grid.toRows)
private def box17503_6_gram1013_run8 : Option (Grid 11) := box17503_6_gram1013_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1013_run8_eq : (box17503_6_gram1013_run0.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a871)) = box17503_6_gram1013_run8 := by decide +kernel

private def box17503_6_gram1013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1013_run8.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a387))).map Grid.toRows)
private def box17503_6_gram1013_run16 : Option (Grid 11) := box17503_6_gram1013_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1013_run16_eq : (box17503_6_gram1013_run8.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a387)) = box17503_6_gram1013_run16 := by decide +kernel

private def box17503_6_gram1013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1013_run16.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a371))).map Grid.toRows)
private def box17503_6_gram1013_run24 : Option (Grid 11) := box17503_6_gram1013_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1013_run24_eq : (box17503_6_gram1013_run16.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a371)) = box17503_6_gram1013_run24 := by decide +kernel

private def box17503_6_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1013_run24.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4))).map Grid.toRows)
private def box17503_6_gram1013_run32 : Option (Grid 11) := box17503_6_gram1013_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1013_run32_eq : (box17503_6_gram1013_run24.bind (run row17503Orientation.signs 8 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4)) = box17503_6_gram1013_run32 := by decide +kernel

private def box17503_6_gram1013_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1013_run32.bind (run row17503Orientation.signs 7 0x905295a1a9419231324095a890a8))).map Grid.toRows)
private def box17503_6_gram1013_run40 : Option (Grid 11) := box17503_6_gram1013_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1013_run40_eq : (box17503_6_gram1013_run32.bind (run row17503Orientation.signs 7 0x905295a1a9419231324095a890a8)) = box17503_6_gram1013_run40 := by decide +kernel

private theorem box17503_6_gram1013_run : box17503_6_gram1012_left.bind (run row17503Orientation.signs 47 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a8717451a941873171a887a5918475a184a1) = box17503_6_gram1013_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a8717451a941873171a887a5918475a184a1 box17503_6_gram1013_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a871 box17503_6_gram1013_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a387 box17503_6_gram1013_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a371 box17503_6_gram1013_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4 box17503_6_gram1013_run32_eq (box17503_6_gram1013_run40_eq)))))

def box17503_6_gram1013 : Tree 11 := .close 47 0x905295a1a9419231324095a890a850a843a751a751874296927697a491a4a9839183a08375a174a140a1a871a3714251a941723075a893a871a881a7a3875187a0879183708387a154a19381a8717451a941873171a887a5918475a184a1
private theorem box17503_6_gram1013_checked : box17503_6_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1012_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1013_run (by decide +kernel)

private def box17503_6_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1012_right.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1a941439851a49184918384a1a3819381))).map Grid.toRows)
private def box17503_6_gram1014_run0 : Option (Grid 11) := box17503_6_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1014_run0_eq : (box17503_6_gram1012_right.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1a941439851a49184918384a1a3819381)) = box17503_6_gram1014_run0 := by decide +kernel

private def box17503_6_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1014_run0.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1))).map Grid.toRows)
private def box17503_6_gram1014_run8 : Option (Grid 11) := box17503_6_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1014_run8_eq : (box17503_6_gram1014_run0.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1)) = box17503_6_gram1014_run8 := by decide +kernel

private def box17503_6_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1014_run8.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8))).map Grid.toRows)
private def box17503_6_gram1014_run16 : Option (Grid 11) := box17503_6_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1014_run16_eq : (box17503_6_gram1014_run8.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8)) = box17503_6_gram1014_run16 := by decide +kernel

private def box17503_6_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1014_run16.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183))).map Grid.toRows)
private def box17503_6_gram1014_run24 : Option (Grid 11) := box17503_6_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1014_run24_eq : (box17503_6_gram1014_run16.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183)) = box17503_6_gram1014_run24 := by decide +kernel

private def box17503_6_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1014_run24.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a8))).map Grid.toRows)
private def box17503_6_gram1014_run32 : Option (Grid 11) := box17503_6_gram1014_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1014_run32_eq : (box17503_6_gram1014_run24.bind (run row17503Orientation.signs 8 0x30414098907660727296927191a87296a941923197a8)) = box17503_6_gram1014_run32 := by decide +kernel

private def box17503_6_gram1014_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1014_run32.bind (run row17503Orientation.signs 3 0x304140989076))).map Grid.toRows)
private def box17503_6_gram1014_run40 : Option (Grid 11) := box17503_6_gram1014_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1014_run40_eq : (box17503_6_gram1014_run32.bind (run row17503Orientation.signs 3 0x304140989076)) = box17503_6_gram1014_run40 := by decide +kernel

private theorem box17503_6_gram1014_run : box17503_6_gram1012_right.bind (run row17503Orientation.signs 43 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1a941439851a49184918384a1a3819381) = box17503_6_gram1014_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1a941439851a49184918384a1a3819381 box17503_6_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1 box17503_6_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8 box17503_6_gram1014_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183 box17503_6_gram1014_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x30414098907660727296927191a87296a941923197a8 box17503_6_gram1014_run32_eq (box17503_6_gram1014_run40_eq)))))

def box17503_6_gram1014 : Tree 11 := .close 43 0x30414098907660727296927191a87296a941923197a891a8a94191a89183a94193a891a89183a94193a891a89183a941703193a871a8a3879183708387a193a8a38787a575a1a941439851a49184918384a1a3819381
private theorem box17503_6_gram1014_checked : box17503_6_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1012_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1014_run (by decide +kernel)

def box17503_6_gram1012 : Tree 11 := .split 11 0x9183938191839381904151a89184918384a184318031 1 10 (108188775249349) box17503_6_gram1013 box17503_6_gram1014
private theorem box17503_6_gram1012_checked : box17503_6_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1008_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1012_run box17503_6_gram1012_left_eq box17503_6_gram1012_right_eq box17503_6_gram1013_checked box17503_6_gram1014_checked

def box17503_6_gram1008 : Tree 11 := .split 3 0x84a554a151a8 1 8 (172583114980650) box17503_6_gram1009 box17503_6_gram1012
private theorem box17503_6_gram1008_checked : box17503_6_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1008_run box17503_6_gram1008_left_eq box17503_6_gram1008_right_eq box17503_6_gram1009_checked box17503_6_gram1012_checked

def box17503_6_gram992 : Tree 11 := .split 0 0x0 8 10 (-19150761106381) box17503_6_gram993 box17503_6_gram1008
theorem box17503_6_gram992_checked : box17503_6_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram991_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram992_run box17503_6_gram992_left_eq box17503_6_gram992_right_eq box17503_6_gram993_checked box17503_6_gram1008_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
