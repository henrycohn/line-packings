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
private theorem box17503_10_gram1439_run : box17503_10_gram1438_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1438_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1438_left

private def box17503_10_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1438_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1439_left : Option (Grid 11) := box17503_10_gram1439_leftRows.map Grid.ofRows
private theorem box17503_10_gram1439_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1438_left 0 0 1 8 (174642295447019) false = box17503_10_gram1439_left := by decide +kernel

private def box17503_10_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1438_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1439_right : Option (Grid 11) := box17503_10_gram1439_rightRows.map Grid.ofRows
private theorem box17503_10_gram1439_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1438_left 0 0 1 8 (174642295447019) true = box17503_10_gram1439_right := by decide +kernel

private def box17503_10_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1439_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_10_gram1440_run0 : Option (Grid 11) := box17503_10_gram1440_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1440_run0_eq : (box17503_10_gram1439_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_10_gram1440_run0 := by decide +kernel

private theorem box17503_10_gram1440_run : box17503_10_gram1439_left.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_10_gram1440_run0 :=
  box17503_10_gram1440_run0_eq

private def box17503_10_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1440_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1440_left : Option (Grid 11) := box17503_10_gram1440_leftRows.map Grid.ofRows
private theorem box17503_10_gram1440_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1440_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1440_left := by decide +kernel

private def box17503_10_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1440_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1440_right : Option (Grid 11) := box17503_10_gram1440_rightRows.map Grid.ofRows
private theorem box17503_10_gram1440_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1440_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1440_right := by decide +kernel

private def box17503_10_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1440_left.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a871a870a887a187a384a1a381a081a371))).map Grid.toRows)
private def box17503_10_gram1441_run0 : Option (Grid 11) := box17503_10_gram1441_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1441_run0_eq : (box17503_10_gram1440_left.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a871a870a887a187a384a1a381a081a371)) = box17503_10_gram1441_run0 := by decide +kernel

private def box17503_10_gram1441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1441_run0.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a8))).map Grid.toRows)
private def box17503_10_gram1441_run8 : Option (Grid 11) := box17503_10_gram1441_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1441_run8_eq : (box17503_10_gram1441_run0.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a8)) = box17503_10_gram1441_run8 := by decide +kernel

private def box17503_10_gram1441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1441_run8.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a251))).map Grid.toRows)
private def box17503_10_gram1441_run16 : Option (Grid 11) := box17503_10_gram1441_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1441_run16_eq : (box17503_10_gram1441_run8.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a251)) = box17503_10_gram1441_run16 := by decide +kernel

private def box17503_10_gram1441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1441_run16.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1))).map Grid.toRows)
private def box17503_10_gram1441_run24 : Option (Grid 11) := box17503_10_gram1441_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1441_run24_eq : (box17503_10_gram1441_run16.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1)) = box17503_10_gram1441_run24 := by decide +kernel

private def box17503_10_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1441_run24.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1))).map Grid.toRows)
private def box17503_10_gram1441_run32 : Option (Grid 11) := box17503_10_gram1441_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1441_run32_eq : (box17503_10_gram1441_run24.bind (run row17503Orientation.signs 8 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1)) = box17503_10_gram1441_run32 := by decide +kernel

private def box17503_10_gram1441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1441_run32.bind (run row17503Orientation.signs 6 0xa192913292a1a2919381a251))).map Grid.toRows)
private def box17503_10_gram1441_run40 : Option (Grid 11) := box17503_10_gram1441_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1441_run40_eq : (box17503_10_gram1441_run32.bind (run row17503Orientation.signs 6 0xa192913292a1a2919381a251)) = box17503_10_gram1441_run40 := by decide +kernel

private theorem box17503_10_gram1441_run : box17503_10_gram1440_left.bind (run row17503Orientation.signs 46 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a871a870a887a187a384a1a381a081a371) = box17503_10_gram1441_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a871a870a887a187a384a1a381a081a371 box17503_10_gram1441_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a8 box17503_10_gram1441_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a251 box17503_10_gram1441_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1 box17503_10_gram1441_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1 box17503_10_gram1441_run32_eq (box17503_10_gram1441_run40_eq)))))

def box17503_10_gram1441 : Tree 11 := .close 46 0xa192913292a1a2919381a251a9212130321021a99276a285728575a1978182a021a05187a2859184918375a1938184a082a05187918475a140a1a25151a85187a087a97474a19781748175a871a870a887a187a384a1a381a081a371
private theorem box17503_10_gram1441_checked : box17503_10_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1440_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1441_run (by decide +kernel)

private def box17503_10_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1440_right.bind (run row17503Orientation.signs 8 0x91839381918354a1904151a851a4918484a140a1a371))).map Grid.toRows)
private def box17503_10_gram1442_run0 : Option (Grid 11) := box17503_10_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1442_run0_eq : (box17503_10_gram1440_right.bind (run row17503Orientation.signs 8 0x91839381918354a1904151a851a4918484a140a1a371)) = box17503_10_gram1442_run0 := by decide +kernel

private def box17503_10_gram1442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1442_run0.bind (run row17503Orientation.signs 3 0x918393819183))).map Grid.toRows)
private def box17503_10_gram1442_run8 : Option (Grid 11) := box17503_10_gram1442_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1442_run8_eq : (box17503_10_gram1442_run0.bind (run row17503Orientation.signs 3 0x918393819183)) = box17503_10_gram1442_run8 := by decide +kernel

private theorem box17503_10_gram1442_run : box17503_10_gram1440_right.bind (run row17503Orientation.signs 11 0x91839381918354a1904151a851a4918484a140a1a371) = box17503_10_gram1442_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91839381918354a1904151a851a4918484a140a1a371 box17503_10_gram1442_run0_eq (box17503_10_gram1442_run8_eq)

private def box17503_10_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1442_run8 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1442_left : Option (Grid 11) := box17503_10_gram1442_leftRows.map Grid.ofRows
private theorem box17503_10_gram1442_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1442_run8 0 0 8 10 (-36117040247765) false = box17503_10_gram1442_left := by decide +kernel

private def box17503_10_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1442_run8 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1442_right : Option (Grid 11) := box17503_10_gram1442_rightRows.map Grid.ofRows
private theorem box17503_10_gram1442_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1442_run8 0 0 8 10 (-36117040247765) true = box17503_10_gram1442_right := by decide +kernel

private def box17503_10_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1442_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8a08787a187a575a154a1a25153a851a8))).map Grid.toRows)
private def box17503_10_gram1443_run0 : Option (Grid 11) := box17503_10_gram1443_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1443_run0_eq : (box17503_10_gram1442_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8a08787a187a575a154a1a25153a851a8)) = box17503_10_gram1443_run0 := by decide +kernel

private def box17503_10_gram1443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1443_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8))).map Grid.toRows)
private def box17503_10_gram1443_run8 : Option (Grid 11) := box17503_10_gram1443_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1443_run8_eq : (box17503_10_gram1443_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8)) = box17503_10_gram1443_run8 := by decide +kernel

private def box17503_10_gram1443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1443_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a0))).map Grid.toRows)
private def box17503_10_gram1443_run16 : Option (Grid 11) := box17503_10_gram1443_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1443_run16_eq : (box17503_10_gram1443_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a0)) = box17503_10_gram1443_run16 := by decide +kernel

private def box17503_10_gram1443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1443_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram1443_run24 : Option (Grid 11) := box17503_10_gram1443_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1443_run24_eq : (box17503_10_gram1443_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_10_gram1443_run24 := by decide +kernel

private theorem box17503_10_gram1443_run : box17503_10_gram1442_left.bind (run row17503Orientation.signs 29 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8a08787a187a575a154a1a25153a851a8) = box17503_10_gram1443_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8a08787a187a575a154a1a25153a851a8 box17503_10_gram1443_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8 box17503_10_gram1443_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a0 box17503_10_gram1443_run16_eq (box17503_10_gram1443_run24_eq)))

private def box17503_10_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1443_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1443_left : Option (Grid 11) := box17503_10_gram1443_leftRows.map Grid.ofRows
private theorem box17503_10_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1443_run24 0 0 1 8 (162490318342379) false = box17503_10_gram1443_left := by decide +kernel

private def box17503_10_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1443_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1443_right : Option (Grid 11) := box17503_10_gram1443_rightRows.map Grid.ofRows
private theorem box17503_10_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1443_run24 0 0 1 8 (162490318342379) true = box17503_10_gram1443_right := by decide +kernel

private def box17503_10_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1443_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a08792767285918487a184a1a98197819381a0818031))).map Grid.toRows)
private def box17503_10_gram1444_run0 : Option (Grid 11) := box17503_10_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1444_run0_eq : (box17503_10_gram1443_left.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a08792767285918487a184a1a98197819381a0818031)) = box17503_10_gram1444_run0 := by decide +kernel

private def box17503_10_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1444_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a08792767285))).map Grid.toRows)
private def box17503_10_gram1444_run8 : Option (Grid 11) := box17503_10_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1444_run8_eq : (box17503_10_gram1444_run0.bind (run row17503Orientation.signs 8 0x9231932121a0321021a9a08792767285)) = box17503_10_gram1444_run8 := by decide +kernel

private theorem box17503_10_gram1444_run : box17503_10_gram1443_left.bind (run row17503Orientation.signs 16 0x9231932121a0321021a9a08792767285918487a184a1a98197819381a0818031) = box17503_10_gram1444_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9231932121a0321021a9a08792767285918487a184a1a98197819381a0818031 box17503_10_gram1444_run0_eq (box17503_10_gram1444_run8_eq)

def box17503_10_gram1444 : Tree 11 := .close 16 0x9231932121a0321021a9a08792767285918487a184a1a98197819381a0818031
private theorem box17503_10_gram1444_checked : box17503_10_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1443_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1444_run (by decide +kernel)

private def box17503_10_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1443_right.bind (run row17503Orientation.signs 8 0x9183934292a142a14381a94184a021a032404298a0879276928591849183954384a140a1978193814381a081803182a0))).map Grid.toRows)
private def box17503_10_gram1445_run0 : Option (Grid 11) := box17503_10_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1445_run0_eq : (box17503_10_gram1443_right.bind (run row17503Orientation.signs 8 0x9183934292a142a14381a94184a021a032404298a0879276928591849183954384a140a1978193814381a081803182a0)) = box17503_10_gram1445_run0 := by decide +kernel

private def box17503_10_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1445_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a14381a94184a021a032404298a08792769285918491839543))).map Grid.toRows)
private def box17503_10_gram1445_run8 : Option (Grid 11) := box17503_10_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1445_run8_eq : (box17503_10_gram1445_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a14381a94184a021a032404298a08792769285918491839543)) = box17503_10_gram1445_run8 := by decide +kernel

private def box17503_10_gram1445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1445_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a14381a94184a021a0))).map Grid.toRows)
private def box17503_10_gram1445_run16 : Option (Grid 11) := box17503_10_gram1445_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1445_run16_eq : (box17503_10_gram1445_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a14381a94184a021a0)) = box17503_10_gram1445_run16 := by decide +kernel

private theorem box17503_10_gram1445_run : box17503_10_gram1443_right.bind (run row17503Orientation.signs 24 0x9183934292a142a14381a94184a021a032404298a0879276928591849183954384a140a1978193814381a081803182a0) = box17503_10_gram1445_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9183934292a142a14381a94184a021a032404298a0879276928591849183954384a140a1978193814381a081803182a0 box17503_10_gram1445_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9183934292a142a14381a94184a021a032404298a08792769285918491839543 box17503_10_gram1445_run8_eq (box17503_10_gram1445_run16_eq))

def box17503_10_gram1445 : Tree 11 := .close 24 0x9183934292a142a14381a94184a021a032404298a0879276928591849183954384a140a1978193814381a081803182a0
private theorem box17503_10_gram1445_checked : box17503_10_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1443_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1445_run (by decide +kernel)

def box17503_10_gram1443 : Tree 11 := .split 29 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285728582a042a0a28582a0a087a28582a075a870a8a08787a187a575a154a1a25153a851a8 1 8 (162490318342379) box17503_10_gram1444 box17503_10_gram1445
private theorem box17503_10_gram1443_checked : box17503_10_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1442_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1443_run box17503_10_gram1443_left_eq box17503_10_gram1443_right_eq box17503_10_gram1444_checked box17503_10_gram1445_checked

private def box17503_10_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1442_right.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1446_run0 : Option (Grid 11) := box17503_10_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1446_run0_eq : (box17503_10_gram1442_right.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451a25175a851a8918487a384a1a381a081)) = box17503_10_gram1446_run0 := by decide +kernel

private def box17503_10_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1446_run0.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451))).map Grid.toRows)
private def box17503_10_gram1446_run8 : Option (Grid 11) := box17503_10_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1446_run8_eq : (box17503_10_gram1446_run0.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451)) = box17503_10_gram1446_run8 := by decide +kernel

private def box17503_10_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1446_run8.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a0))).map Grid.toRows)
private def box17503_10_gram1446_run16 : Option (Grid 11) := box17503_10_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1446_run16_eq : (box17503_10_gram1446_run8.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a0)) = box17503_10_gram1446_run16 := by decide +kernel

private def box17503_10_gram1446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1446_run16.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a285))).map Grid.toRows)
private def box17503_10_gram1446_run24 : Option (Grid 11) := box17503_10_gram1446_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1446_run24_eq : (box17503_10_gram1446_run16.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a285)) = box17503_10_gram1446_run24 := by decide +kernel

private def box17503_10_gram1446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1446_run24.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a49052))).map Grid.toRows)
private def box17503_10_gram1446_run32 : Option (Grid 11) := box17503_10_gram1446_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1446_run32_eq : (box17503_10_gram1446_run24.bind (run row17503Orientation.signs 8 0x4210409821977296927697a491a49052)) = box17503_10_gram1446_run32 := by decide +kernel

private theorem box17503_10_gram1446_run : box17503_10_gram1442_right.bind (run row17503Orientation.signs 40 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451a25175a851a8918487a384a1a381a081) = box17503_10_gram1446_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451a25175a851a8918487a384a1a381a081 box17503_10_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451 box17503_10_gram1446_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a0 box17503_10_gram1446_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a285 box17503_10_gram1446_run24_eq (box17503_10_gram1446_run32_eq))))

def box17503_10_gram1446 : Tree 11 := .close 40 0x4210409821977296927697a491a4905292a1a92184a042a021a095809276a2857285908440a1978182a0a285a94182a071a850a8a087708387a175a174a17451a25175a851a8918487a384a1a381a081
private theorem box17503_10_gram1446_checked : box17503_10_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1442_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1446_run (by decide +kernel)

def box17503_10_gram1442 : Tree 11 := .split 11 0x91839381918354a1904151a851a4918484a140a1a371 8 10 (-36117040247765) box17503_10_gram1443 box17503_10_gram1446
private theorem box17503_10_gram1442_checked : box17503_10_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1440_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1442_run box17503_10_gram1442_left_eq box17503_10_gram1442_right_eq box17503_10_gram1443_checked box17503_10_gram1446_checked

def box17503_10_gram1440 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (111268983051703) box17503_10_gram1441 box17503_10_gram1442
private theorem box17503_10_gram1440_checked : box17503_10_gram1440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1439_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1440_run box17503_10_gram1440_left_eq box17503_10_gram1440_right_eq box17503_10_gram1441_checked box17503_10_gram1442_checked

private def box17503_10_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1439_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram1447_run0 : Option (Grid 11) := box17503_10_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1447_run0_eq : (box17503_10_gram1439_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram1447_run0 := by decide +kernel

private theorem box17503_10_gram1447_run : box17503_10_gram1439_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram1447_run0 :=
  box17503_10_gram1447_run0_eq

private def box17503_10_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1447_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1447_left : Option (Grid 11) := box17503_10_gram1447_leftRows.map Grid.ofRows
private theorem box17503_10_gram1447_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1447_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1447_left := by decide +kernel

private def box17503_10_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1447_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1447_right : Option (Grid 11) := box17503_10_gram1447_rightRows.map Grid.ofRows
private theorem box17503_10_gram1447_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1447_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1447_right := by decide +kernel

private def box17503_10_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1447_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a5918375a154a151a8918484a1))).map Grid.toRows)
private def box17503_10_gram1448_run0 : Option (Grid 11) := box17503_10_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1448_run0_eq : (box17503_10_gram1447_left.bind (run row17503Orientation.signs 8 0x87a174a1745187a5918375a154a151a8918484a1)) = box17503_10_gram1448_run0 := by decide +kernel

private def box17503_10_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1448_run0.bind (run row17503Orientation.signs 2 0x87a174a1))).map Grid.toRows)
private def box17503_10_gram1448_run8 : Option (Grid 11) := box17503_10_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1448_run8_eq : (box17503_10_gram1448_run0.bind (run row17503Orientation.signs 2 0x87a174a1)) = box17503_10_gram1448_run8 := by decide +kernel

private theorem box17503_10_gram1448_run : box17503_10_gram1447_left.bind (run row17503Orientation.signs 10 0x87a174a1745187a5918375a154a151a8918484a1) = box17503_10_gram1448_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a174a1745187a5918375a154a151a8918484a1 box17503_10_gram1448_run0_eq (box17503_10_gram1448_run8_eq)

private def box17503_10_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1448_run8 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1448_left : Option (Grid 11) := box17503_10_gram1448_leftRows.map Grid.ofRows
private theorem box17503_10_gram1448_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1448_run8 0 0 8 10 (-36117040247765) false = box17503_10_gram1448_left := by decide +kernel

private def box17503_10_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1448_run8 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1448_right : Option (Grid 11) := box17503_10_gram1448_rightRows.map Grid.ofRows
private theorem box17503_10_gram1448_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1448_run8 0 0 8 10 (-36117040247765) true = box17503_10_gram1448_right := by decide +kernel

private def box17503_10_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1448_left.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_10_gram1449_run0 : Option (Grid 11) := box17503_10_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1449_run0_eq : (box17503_10_gram1448_left.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_10_gram1449_run0 := by decide +kernel

private theorem box17503_10_gram1449_run : box17503_10_gram1448_left.bind (run row17503Orientation.signs 2 0x91839381) = box17503_10_gram1449_run0 :=
  box17503_10_gram1449_run0_eq

private def box17503_10_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1449_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1449_left : Option (Grid 11) := box17503_10_gram1449_leftRows.map Grid.ofRows
private theorem box17503_10_gram1449_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1449_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1449_left := by decide +kernel

private def box17503_10_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1449_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1449_right : Option (Grid 11) := box17503_10_gram1449_rightRows.map Grid.ofRows
private theorem box17503_10_gram1449_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1449_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1449_right := by decide +kernel

private def box17503_10_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1449_left.bind (run row17503Orientation.signs 8 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1450_run0 : Option (Grid 11) := box17503_10_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1450_run0_eq : (box17503_10_gram1449_left.bind (run row17503Orientation.signs 8 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_10_gram1450_run0 := by decide +kernel

private def box17503_10_gram1450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1450_run0.bind (run row17503Orientation.signs 8 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a087))).map Grid.toRows)
private def box17503_10_gram1450_run8 : Option (Grid 11) := box17503_10_gram1450_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1450_run8_eq : (box17503_10_gram1450_run0.bind (run row17503Orientation.signs 8 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a087)) = box17503_10_gram1450_run8 := by decide +kernel

private def box17503_10_gram1450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1450_run8.bind (run row17503Orientation.signs 8 0x809490529276954354a192a140a1978193814381a2517251a941))).map Grid.toRows)
private def box17503_10_gram1450_run16 : Option (Grid 11) := box17503_10_gram1450_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1450_run16_eq : (box17503_10_gram1450_run8.bind (run row17503Orientation.signs 8 0x809490529276954354a192a140a1978193814381a2517251a941)) = box17503_10_gram1450_run16 := by decide +kernel

private def box17503_10_gram1450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1450_run16.bind (run row17503Orientation.signs 5 0x809490529276954354a1))).map Grid.toRows)
private def box17503_10_gram1450_run24 : Option (Grid 11) := box17503_10_gram1450_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1450_run24_eq : (box17503_10_gram1450_run16.bind (run row17503Orientation.signs 5 0x809490529276954354a1)) = box17503_10_gram1450_run24 := by decide +kernel

private theorem box17503_10_gram1450_run : box17503_10_gram1449_left.bind (run row17503Orientation.signs 29 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_10_gram1450_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031 box17503_10_gram1450_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a087 box17503_10_gram1450_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490529276954354a192a140a1978193814381a2517251a941 box17503_10_gram1450_run16_eq (box17503_10_gram1450_run24_eq)))

def box17503_10_gram1450 : Tree 11 := .close 29 0x809490529276954354a192a140a1978193814381a2517251a9419031215075a853a871a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_10_gram1450_checked : box17503_10_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1449_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1450_run (by decide +kernel)

private def box17503_10_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1449_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1451_run0 : Option (Grid 11) := box17503_10_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run0_eq : (box17503_10_gram1449_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1451_run0 := by decide +kernel

private def box17503_10_gram1451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1451_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a8))).map Grid.toRows)
private def box17503_10_gram1451_run8 : Option (Grid 11) := box17503_10_gram1451_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run8_eq : (box17503_10_gram1451_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a8)) = box17503_10_gram1451_run8 := by decide +kernel

private def box17503_10_gram1451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1451_run8.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a1))).map Grid.toRows)
private def box17503_10_gram1451_run16 : Option (Grid 11) := box17503_10_gram1451_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run16_eq : (box17503_10_gram1451_run8.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a1)) = box17503_10_gram1451_run16 := by decide +kernel

private def box17503_10_gram1451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1451_run16.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1))).map Grid.toRows)
private def box17503_10_gram1451_run24 : Option (Grid 11) := box17503_10_gram1451_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run24_eq : (box17503_10_gram1451_run16.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1)) = box17503_10_gram1451_run24 := by decide +kernel

private def box17503_10_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1451_run24.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543))).map Grid.toRows)
private def box17503_10_gram1451_run32 : Option (Grid 11) := box17503_10_gram1451_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run32_eq : (box17503_10_gram1451_run24.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543)) = box17503_10_gram1451_run32 := by decide +kernel

private def box17503_10_gram1451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1451_run32.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a9804098))).map Grid.toRows)
private def box17503_10_gram1451_run40 : Option (Grid 11) := box17503_10_gram1451_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run40_eq : (box17503_10_gram1451_run32.bind (run row17503Orientation.signs 8 0x512021a950a8927697a491a4a941a041a9804098)) = box17503_10_gram1451_run40 := by decide +kernel

private def box17503_10_gram1451_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1451_run40.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_10_gram1451_run48 : Option (Grid 11) := box17503_10_gram1451_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1451_run48_eq : (box17503_10_gram1451_run40.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_10_gram1451_run48 := by decide +kernel

private theorem box17503_10_gram1451_run : box17503_10_gram1449_right.bind (run row17503Orientation.signs 50 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1451_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1451_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a8 box17503_10_gram1451_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a1 box17503_10_gram1451_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1 box17503_10_gram1451_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543 box17503_10_gram1451_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a950a8927697a491a4a941a041a9804098 box17503_10_gram1451_run40_eq (box17503_10_gram1451_run48_eq))))))

def box17503_10_gram1451 : Tree 11 := .close 50 0x512021a950a8927697a491a4a941a041a98040989183905292a1a94193a8927691839543a94197a893a89183a94193a8918397a1a94193a8918393817251a941918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1451_checked : box17503_10_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1449_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1451_run (by decide +kernel)

def box17503_10_gram1449 : Tree 11 := .split 2 0x91839381 1 8 (186794272551659) box17503_10_gram1450 box17503_10_gram1451
private theorem box17503_10_gram1449_checked : box17503_10_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1448_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1449_run box17503_10_gram1449_left_eq box17503_10_gram1449_right_eq box17503_10_gram1450_checked box17503_10_gram1451_checked

private def box17503_10_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1448_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819041a0879184708387a184a1))).map Grid.toRows)
private def box17503_10_gram1452_run0 : Option (Grid 11) := box17503_10_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1452_run0_eq : (box17503_10_gram1448_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819041a0879184708387a184a1)) = box17503_10_gram1452_run0 := by decide +kernel

private def box17503_10_gram1452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1452_run0.bind (run row17503Orientation.signs 4 0x9183938191839381))).map Grid.toRows)
private def box17503_10_gram1452_run8 : Option (Grid 11) := box17503_10_gram1452_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1452_run8_eq : (box17503_10_gram1452_run0.bind (run row17503Orientation.signs 4 0x9183938191839381)) = box17503_10_gram1452_run8 := by decide +kernel

private theorem box17503_10_gram1452_run : box17503_10_gram1448_right.bind (run row17503Orientation.signs 12 0x9183938191839381918393819041a0879184708387a184a1) = box17503_10_gram1452_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9183938191839381918393819041a0879184708387a184a1 box17503_10_gram1452_run0_eq (box17503_10_gram1452_run8_eq)

private def box17503_10_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1452_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1452_left : Option (Grid 11) := box17503_10_gram1452_leftRows.map Grid.ofRows
private theorem box17503_10_gram1452_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1452_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1452_left := by decide +kernel

private def box17503_10_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1452_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1452_right : Option (Grid 11) := box17503_10_gram1452_rightRows.map Grid.ofRows
private theorem box17503_10_gram1452_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1452_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1452_right := by decide +kernel

private def box17503_10_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1452_left.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_10_gram1453_run0 : Option (Grid 11) := box17503_10_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1453_run0_eq : (box17503_10_gram1452_left.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_10_gram1453_run0 := by decide +kernel

private def box17503_10_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1453_run0.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8))).map Grid.toRows)
private def box17503_10_gram1453_run8 : Option (Grid 11) := box17503_10_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1453_run8_eq : (box17503_10_gram1453_run0.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8)) = box17503_10_gram1453_run8 := by decide +kernel

private def box17503_10_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1453_run8.bind (run row17503Orientation.signs 7 0x512021a9a2877296927692a19781))).map Grid.toRows)
private def box17503_10_gram1453_run16 : Option (Grid 11) := box17503_10_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1453_run16_eq : (box17503_10_gram1453_run8.bind (run row17503Orientation.signs 7 0x512021a9a2877296927692a19781)) = box17503_10_gram1453_run16 := by decide +kernel

private theorem box17503_10_gram1453_run : box17503_10_gram1452_left.bind (run row17503Orientation.signs 23 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_10_gram1453_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_10_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8 box17503_10_gram1453_run8_eq (box17503_10_gram1453_run16_eq))

def box17503_10_gram1453 : Tree 11 := .close 23 0x512021a9a2877296927692a19781a2517251a941215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_10_gram1453_checked : box17503_10_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1452_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1453_run (by decide +kernel)

private def box17503_10_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1452_right.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1454_run0 : Option (Grid 11) := box17503_10_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run0_eq : (box17503_10_gram1452_right.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a870a89184918384a1a3819381a0818031)) = box17503_10_gram1454_run0 := by decide +kernel

private def box17503_10_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run0.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a8))).map Grid.toRows)
private def box17503_10_gram1454_run8 : Option (Grid 11) := box17503_10_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run8_eq : (box17503_10_gram1454_run0.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a8)) = box17503_10_gram1454_run8 := by decide +kernel

private def box17503_10_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run8.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087))).map Grid.toRows)
private def box17503_10_gram1454_run16 : Option (Grid 11) := box17503_10_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run16_eq : (box17503_10_gram1454_run8.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087)) = box17503_10_gram1454_run16 := by decide +kernel

private def box17503_10_gram1454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run16.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1454_run24 : Option (Grid 11) := box17503_10_gram1454_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run24_eq : (box17503_10_gram1454_run16.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_10_gram1454_run24 := by decide +kernel

private def box17503_10_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run24.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1454_run32 : Option (Grid 11) := box17503_10_gram1454_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run32_eq : (box17503_10_gram1454_run24.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a941)) = box17503_10_gram1454_run32 := by decide +kernel

private def box17503_10_gram1454_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run32.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276))).map Grid.toRows)
private def box17503_10_gram1454_run40 : Option (Grid 11) := box17503_10_gram1454_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run40_eq : (box17503_10_gram1454_run32.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276)) = box17503_10_gram1454_run40 := by decide +kernel

private def box17503_10_gram1454_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run40.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a1))).map Grid.toRows)
private def box17503_10_gram1454_run48 : Option (Grid 11) := box17503_10_gram1454_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run48_eq : (box17503_10_gram1454_run40.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a1)) = box17503_10_gram1454_run48 := by decide +kernel

private def box17503_10_gram1454_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run48.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a9803270))).map Grid.toRows)
private def box17503_10_gram1454_run56 : Option (Grid 11) := box17503_10_gram1454_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run56_eq : (box17503_10_gram1454_run48.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a9803270)) = box17503_10_gram1454_run56 := by decide +kernel

private def box17503_10_gram1454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run56.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a872969276))).map Grid.toRows)
private def box17503_10_gram1454_run64 : Option (Grid 11) := box17503_10_gram1454_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run64_eq : (box17503_10_gram1454_run56.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a872969276)) = box17503_10_gram1454_run64 := by decide +kernel

private def box17503_10_gram1454_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run64.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941))).map Grid.toRows)
private def box17503_10_gram1454_run72 : Option (Grid 11) := box17503_10_gram1454_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run72_eq : (box17503_10_gram1454_run64.bind (run row17503Orientation.signs 8 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941)) = box17503_10_gram1454_run72 := by decide +kernel

private def box17503_10_gram1454_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1454_run72.bind (run row17503Orientation.signs 7 0x906292a1a941a29060a990a8a697))).map Grid.toRows)
private def box17503_10_gram1454_run80 : Option (Grid 11) := box17503_10_gram1454_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1454_run80_eq : (box17503_10_gram1454_run72.bind (run row17503Orientation.signs 7 0x906292a1a941a29060a990a8a697)) = box17503_10_gram1454_run80 := by decide +kernel

private theorem box17503_10_gram1454_run : box17503_10_gram1452_right.bind (run row17503Orientation.signs 87 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a870a89184918384a1a3819381a0818031) = box17503_10_gram1454_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a870a89184918384a1a3819381a0818031 box17503_10_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 71 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a8 box17503_10_gram1454_run8_eq (run_from_eq row17503Orientation.signs 8 63 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087 box17503_10_gram1454_run16_eq (run_from_eq row17503Orientation.signs 8 55 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a941 box17503_10_gram1454_run24_eq (run_from_eq row17503Orientation.signs 8 47 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a941 box17503_10_gram1454_run32_eq (run_from_eq row17503Orientation.signs 8 39 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276 box17503_10_gram1454_run40_eq (run_from_eq row17503Orientation.signs 8 31 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a1 box17503_10_gram1454_run48_eq (run_from_eq row17503Orientation.signs 8 23 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a9803270 box17503_10_gram1454_run56_eq (run_from_eq row17503Orientation.signs 8 15 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a872969276 box17503_10_gram1454_run64_eq (run_from_eq row17503Orientation.signs 8 7 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941 box17503_10_gram1454_run72_eq (box17503_10_gram1454_run80_eq))))))))))

def box17503_10_gram1454 : Tree 11 := .close 87 0x906292a1a941a29060a990a8a697927691a46072906292a1a2517251a941a290a980213097a891a890a8729692766072905295a192a1a941a290a980327097a891a890a8729692769183905295a192a1a271a94197a893a891a872969276918392a1a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a891837251a941a38093a850a8a087918375a19381a251a941a38071a851a870a89184918384a1a3819381a0818031
private theorem box17503_10_gram1454_checked : box17503_10_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1452_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1454_run (by decide +kernel)

def box17503_10_gram1452 : Tree 11 := .split 12 0x9183938191839381918393819041a0879184708387a184a1 1 8 (186794272551659) box17503_10_gram1453 box17503_10_gram1454
private theorem box17503_10_gram1452_checked : box17503_10_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1448_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1452_run box17503_10_gram1452_left_eq box17503_10_gram1452_right_eq box17503_10_gram1453_checked box17503_10_gram1454_checked

def box17503_10_gram1448 : Tree 11 := .split 10 0x87a174a1745187a5918375a154a151a8918484a1 8 10 (-36117040247765) box17503_10_gram1449 box17503_10_gram1452
private theorem box17503_10_gram1448_checked : box17503_10_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1447_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1448_run box17503_10_gram1448_left_eq box17503_10_gram1448_right_eq box17503_10_gram1449_checked box17503_10_gram1452_checked

private def box17503_10_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1447_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_10_gram1455_run0 : Option (Grid 11) := box17503_10_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1455_run0_eq : (box17503_10_gram1447_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram1455_run0 := by decide +kernel

private theorem box17503_10_gram1455_run : box17503_10_gram1447_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_10_gram1455_run0 :=
  box17503_10_gram1455_run0_eq

private def box17503_10_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1455_run0 0 0 8 10 (-36117040247765) false).map Grid.toRows)
private def box17503_10_gram1455_left : Option (Grid 11) := box17503_10_gram1455_leftRows.map Grid.ofRows
private theorem box17503_10_gram1455_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1455_run0 0 0 8 10 (-36117040247765) false = box17503_10_gram1455_left := by decide +kernel

private def box17503_10_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1455_run0 0 0 8 10 (-36117040247765) true).map Grid.toRows)
private def box17503_10_gram1455_right : Option (Grid 11) := box17503_10_gram1455_rightRows.map Grid.ofRows
private theorem box17503_10_gram1455_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1455_run0 0 0 8 10 (-36117040247765) true = box17503_10_gram1455_right := by decide +kernel

private def box17503_10_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1455_left.bind (run row17503Orientation.signs 5 0x87a187a575a151a89183))).map Grid.toRows)
private def box17503_10_gram1456_run0 : Option (Grid 11) := box17503_10_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1456_run0_eq : (box17503_10_gram1455_left.bind (run row17503Orientation.signs 5 0x87a187a575a151a89183)) = box17503_10_gram1456_run0 := by decide +kernel

private theorem box17503_10_gram1456_run : box17503_10_gram1455_left.bind (run row17503Orientation.signs 5 0x87a187a575a151a89183) = box17503_10_gram1456_run0 :=
  box17503_10_gram1456_run0_eq

private def box17503_10_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1456_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1456_left : Option (Grid 11) := box17503_10_gram1456_leftRows.map Grid.ofRows
private theorem box17503_10_gram1456_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1456_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1456_left := by decide +kernel

private def box17503_10_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1456_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1456_right : Option (Grid 11) := box17503_10_gram1456_rightRows.map Grid.ofRows
private theorem box17503_10_gram1456_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1456_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1456_right := by decide +kernel

private def box17503_10_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1456_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1457_run0 : Option (Grid 11) := box17503_10_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run0_eq : (box17503_10_gram1456_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_10_gram1457_run0 := by decide +kernel

private def box17503_10_gram1457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1457_run8 : Option (Grid 11) := box17503_10_gram1457_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run8_eq : (box17503_10_gram1457_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a8)) = box17503_10_gram1457_run8 := by decide +kernel

private def box17503_10_gram1457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a1))).map Grid.toRows)
private def box17503_10_gram1457_run16 : Option (Grid 11) := box17503_10_gram1457_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run16_eq : (box17503_10_gram1457_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a1)) = box17503_10_gram1457_run16 := by decide +kernel

private def box17503_10_gram1457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a28591839781))).map Grid.toRows)
private def box17503_10_gram1457_run24 : Option (Grid 11) := box17503_10_gram1457_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run24_eq : (box17503_10_gram1457_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a28591839781)) = box17503_10_gram1457_run24 := by decide +kernel

private def box17503_10_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a2859285))).map Grid.toRows)
private def box17503_10_gram1457_run32 : Option (Grid 11) := box17503_10_gram1457_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run32_eq : (box17503_10_gram1457_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a2859285)) = box17503_10_gram1457_run32 := by decide +kernel

private def box17503_10_gram1457_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a28592859183))).map Grid.toRows)
private def box17503_10_gram1457_run40 : Option (Grid 11) := box17503_10_gram1457_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run40_eq : (box17503_10_gram1457_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a28592859183)) = box17503_10_gram1457_run40 := by decide +kernel

private def box17503_10_gram1457_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a941))).map Grid.toRows)
private def box17503_10_gram1457_run48 : Option (Grid 11) := box17503_10_gram1457_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run48_eq : (box17503_10_gram1457_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a28591a4976297a17251a941)) = box17503_10_gram1457_run48 := by decide +kernel

private def box17503_10_gram1457_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1457_run48.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_10_gram1457_run56 : Option (Grid 11) := box17503_10_gram1457_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1457_run56_eq : (box17503_10_gram1457_run48.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_10_gram1457_run56 := by decide +kernel

private theorem box17503_10_gram1457_run : box17503_10_gram1456_left.bind (run row17503Orientation.signs 58 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a89184918387a184a1a3819381a0818031) = box17503_10_gram1457_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a89184918387a184a1a3819381a0818031 box17503_10_gram1457_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a8 box17503_10_gram1457_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a1 box17503_10_gram1457_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a28591839781 box17503_10_gram1457_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a2859285 box17503_10_gram1457_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a28592859183 box17503_10_gram1457_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7219772969276a28591a4976297a17251a941 box17503_10_gram1457_run48_eq (box17503_10_gram1457_run56_eq)))))))

def box17503_10_gram1457 : Tree 11 := .close 58 0x21a7219772969276a28591a4976297a17251a94182a021a0a98092a87296a285928591839543905282a093a892a89276a28592857285954397a1a94182a0a2859183978182a093a8a285a94182a0918375a154a193814381a251903175a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_10_gram1457_checked : box17503_10_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1456_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1457_run (by decide +kernel)

private def box17503_10_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1456_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938190a49184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1458_run0 : Option (Grid 11) := box17503_10_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1458_run0_eq : (box17503_10_gram1456_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938190a49184918384a140a1a3819381a0818031)) = box17503_10_gram1458_run0 := by decide +kernel

private def box17503_10_gram1458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1458_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938190a4))).map Grid.toRows)
private def box17503_10_gram1458_run8 : Option (Grid 11) := box17503_10_gram1458_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1458_run8_eq : (box17503_10_gram1458_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183938190a4)) = box17503_10_gram1458_run8 := by decide +kernel

private def box17503_10_gram1458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1458_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_10_gram1458_run16 : Option (Grid 11) := box17503_10_gram1458_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1458_run16_eq : (box17503_10_gram1458_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_10_gram1458_run16 := by decide +kernel

private theorem box17503_10_gram1458_run : box17503_10_gram1456_right.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a9419183938190a49184918384a140a1a3819381a0818031) = box17503_10_gram1458_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a9419183938190a49184918384a140a1a3819381a0818031 box17503_10_gram1458_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a9419183938190a4 box17503_10_gram1458_run8_eq (box17503_10_gram1458_run16_eq))

private def box17503_10_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1458_run16 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1458_left : Option (Grid 11) := box17503_10_gram1458_leftRows.map Grid.ofRows
private theorem box17503_10_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1458_run16 0 0 1 10 (117531644952031) false = box17503_10_gram1458_left := by decide +kernel

private def box17503_10_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1458_run16 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1458_right : Option (Grid 11) := box17503_10_gram1458_rightRows.map Grid.ofRows
private theorem box17503_10_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1458_run16 0 0 1 10 (117531644952031) true = box17503_10_gram1458_right := by decide +kernel

private def box17503_10_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1458_left.bind (run row17503Orientation.signs 8 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a890a850a8918487a175a184a1a081a941))).map Grid.toRows)
private def box17503_10_gram1459_run0 : Option (Grid 11) := box17503_10_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1459_run0_eq : (box17503_10_gram1458_left.bind (run row17503Orientation.signs 8 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a890a850a8918487a175a184a1a081a941)) = box17503_10_gram1459_run0 := by decide +kernel

private def box17503_10_gram1459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1459_run0.bind (run row17503Orientation.signs 8 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a8))).map Grid.toRows)
private def box17503_10_gram1459_run8 : Option (Grid 11) := box17503_10_gram1459_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1459_run8_eq : (box17503_10_gram1459_run0.bind (run row17503Orientation.signs 8 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a8)) = box17503_10_gram1459_run8 := by decide +kernel

private def box17503_10_gram1459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1459_run8.bind (run row17503Orientation.signs 8 0x905292a12130321021a995a89276954354a1))).map Grid.toRows)
private def box17503_10_gram1459_run16 : Option (Grid 11) := box17503_10_gram1459_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1459_run16_eq : (box17503_10_gram1459_run8.bind (run row17503Orientation.signs 8 0x905292a12130321021a995a89276954354a1)) = box17503_10_gram1459_run16 := by decide +kernel

private def box17503_10_gram1459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1459_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_10_gram1459_run24 : Option (Grid 11) := box17503_10_gram1459_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1459_run24_eq : (box17503_10_gram1459_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_10_gram1459_run24 := by decide +kernel

private theorem box17503_10_gram1459_run : box17503_10_gram1458_left.bind (run row17503Orientation.signs 25 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a890a850a8918487a175a184a1a081a941) = box17503_10_gram1459_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a890a850a8918487a175a184a1a081a941 box17503_10_gram1459_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a8 box17503_10_gram1459_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a12130321021a995a89276954354a1 box17503_10_gram1459_run16_eq (box17503_10_gram1459_run24_eq)))

def box17503_10_gram1459 : Tree 11 := .close 25 0x905292a12130321021a995a89276954354a14381a2517251a941215097a853a851a890a850a8918487a175a184a1a081a941
private theorem box17503_10_gram1459_checked : box17503_10_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1458_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1459_run (by decide +kernel)

private def box17503_10_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1458_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a941215053a851a890a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1460_run0 : Option (Grid 11) := box17503_10_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1460_run0_eq : (box17503_10_gram1458_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a941215053a851a890a850a8918484a140a1a081)) = box17503_10_gram1460_run0 := by decide +kernel

private def box17503_10_gram1460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1460_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a9412150))).map Grid.toRows)
private def box17503_10_gram1460_run8 : Option (Grid 11) := box17503_10_gram1460_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1460_run8_eq : (box17503_10_gram1460_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a9412150)) = box17503_10_gram1460_run8 := by decide +kernel

private def box17503_10_gram1460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1460_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769052725121a097a895a8))).map Grid.toRows)
private def box17503_10_gram1460_run16 : Option (Grid 11) := box17503_10_gram1460_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1460_run16_eq : (box17503_10_gram1460_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769052725121a097a895a8)) = box17503_10_gram1460_run16 := by decide +kernel

private def box17503_10_gram1460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1460_run16.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041))).map Grid.toRows)
private def box17503_10_gram1460_run24 : Option (Grid 11) := box17503_10_gram1460_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1460_run24_eq : (box17503_10_gram1460_run16.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041)) = box17503_10_gram1460_run24 := by decide +kernel

private theorem box17503_10_gram1460_run : box17503_10_gram1458_right.bind (run row17503Orientation.signs 29 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a941215053a851a890a850a8918484a140a1a081) = box17503_10_gram1460_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a941215053a851a890a850a8918484a140a1a081 box17503_10_gram1460_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a9412150 box17503_10_gram1460_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9084905250a140a1a0418490409892769052725121a097a895a8 box17503_10_gram1460_run16_eq (box17503_10_gram1460_run24_eq)))

def box17503_10_gram1460 : Tree 11 := .close 29 0x9084905250a140a1a0418490409892769052725121a097a895a8954375a154a192a14381a251a941215053a851a890a850a8918484a140a1a081
private theorem box17503_10_gram1460_checked : box17503_10_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1458_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1460_run (by decide +kernel)

def box17503_10_gram1458 : Tree 11 := .split 17 0x918393a8a941918393a8a9419183938190a49184918384a140a1a3819381a0818031 1 10 (117531644952031) box17503_10_gram1459 box17503_10_gram1460
private theorem box17503_10_gram1458_checked : box17503_10_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1456_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1458_run box17503_10_gram1458_left_eq box17503_10_gram1458_right_eq box17503_10_gram1459_checked box17503_10_gram1460_checked

def box17503_10_gram1456 : Tree 11 := .split 5 0x87a187a575a151a89183 1 8 (186794272551659) box17503_10_gram1457 box17503_10_gram1458
private theorem box17503_10_gram1456_checked : box17503_10_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1455_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1456_run box17503_10_gram1456_left_eq box17503_10_gram1456_right_eq box17503_10_gram1457_checked box17503_10_gram1458_checked

private def box17503_10_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1455_right.bind (run row17503Orientation.signs 8 0x87a187a5918375a19381904151a89184918384a1))).map Grid.toRows)
private def box17503_10_gram1461_run0 : Option (Grid 11) := box17503_10_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1461_run0_eq : (box17503_10_gram1455_right.bind (run row17503Orientation.signs 8 0x87a187a5918375a19381904151a89184918384a1)) = box17503_10_gram1461_run0 := by decide +kernel

private def box17503_10_gram1461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1461_run0.bind (run row17503Orientation.signs 2 0x87a187a5))).map Grid.toRows)
private def box17503_10_gram1461_run8 : Option (Grid 11) := box17503_10_gram1461_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1461_run8_eq : (box17503_10_gram1461_run0.bind (run row17503Orientation.signs 2 0x87a187a5)) = box17503_10_gram1461_run8 := by decide +kernel

private theorem box17503_10_gram1461_run : box17503_10_gram1455_right.bind (run row17503Orientation.signs 10 0x87a187a5918375a19381904151a89184918384a1) = box17503_10_gram1461_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a187a5918375a19381904151a89184918384a1 box17503_10_gram1461_run0_eq (box17503_10_gram1461_run8_eq)

private def box17503_10_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1461_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1461_left : Option (Grid 11) := box17503_10_gram1461_leftRows.map Grid.ofRows
private theorem box17503_10_gram1461_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1461_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1461_left := by decide +kernel

private def box17503_10_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1461_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1461_right : Option (Grid 11) := box17503_10_gram1461_rightRows.map Grid.ofRows
private theorem box17503_10_gram1461_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1461_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1461_right := by decide +kernel

private def box17503_10_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1461_left.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a851a870a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1462_run0 : Option (Grid 11) := box17503_10_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1462_run0_eq : (box17503_10_gram1461_left.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a851a870a8918487a184a1a381a0818031)) = box17503_10_gram1462_run0 := by decide +kernel

private def box17503_10_gram1462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1462_run0.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a8))).map Grid.toRows)
private def box17503_10_gram1462_run8 : Option (Grid 11) := box17503_10_gram1462_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1462_run8_eq : (box17503_10_gram1462_run0.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a8)) = box17503_10_gram1462_run8 := by decide +kernel

private def box17503_10_gram1462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1462_run8.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_10_gram1462_run16 : Option (Grid 11) := box17503_10_gram1462_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1462_run16_eq : (box17503_10_gram1462_run8.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0)) = box17503_10_gram1462_run16 := by decide +kernel

private def box17503_10_gram1462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1462_run16.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a941))).map Grid.toRows)
private def box17503_10_gram1462_run24 : Option (Grid 11) := box17503_10_gram1462_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1462_run24_eq : (box17503_10_gram1462_run16.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a941)) = box17503_10_gram1462_run24 := by decide +kernel

private def box17503_10_gram1462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1462_run24.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276))).map Grid.toRows)
private def box17503_10_gram1462_run32 : Option (Grid 11) := box17503_10_gram1462_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1462_run32_eq : (box17503_10_gram1462_run24.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276)) = box17503_10_gram1462_run32 := by decide +kernel

private def box17503_10_gram1462_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1462_run32.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251))).map Grid.toRows)
private def box17503_10_gram1462_run40 : Option (Grid 11) := box17503_10_gram1462_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1462_run40_eq : (box17503_10_gram1462_run32.bind (run row17503Orientation.signs 8 0x21a7a2877296a28521a4429392437251)) = box17503_10_gram1462_run40 := by decide +kernel

private theorem box17503_10_gram1462_run : box17503_10_gram1461_left.bind (run row17503Orientation.signs 48 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a851a870a8918487a184a1a381a0818031) = box17503_10_gram1462_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a851a870a8918487a184a1a381a0818031 box17503_10_gram1462_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a8 box17503_10_gram1462_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0 box17503_10_gram1462_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a941 box17503_10_gram1462_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276 box17503_10_gram1462_run32_eq (box17503_10_gram1462_run40_eq)))))

def box17503_10_gram1462 : Tree 11 := .close 48 0x21a7a2877296a28521a4429392437251425182a02130321021a993a842989276a2859285728582a097a8a2859543a94182a0a285918382a093a8a285a94182a0a087918375a154a193814381a25153a851a870a8918487a184a1a381a0818031
private theorem box17503_10_gram1462_checked : box17503_10_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1461_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1462_run (by decide +kernel)

private def box17503_10_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1461_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1463_run0 : Option (Grid 11) := box17503_10_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run0_eq : (box17503_10_gram1461_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a89184918384a1a3819381a0818031)) = box17503_10_gram1463_run0 := by decide +kernel

private def box17503_10_gram1463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a8))).map Grid.toRows)
private def box17503_10_gram1463_run8 : Option (Grid 11) := box17503_10_gram1463_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run8_eq : (box17503_10_gram1463_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a8)) = box17503_10_gram1463_run8 := by decide +kernel

private def box17503_10_gram1463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1463_run16 : Option (Grid 11) := box17503_10_gram1463_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run16_eq : (box17503_10_gram1463_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_10_gram1463_run16 := by decide +kernel

private def box17503_10_gram1463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1463_run24 : Option (Grid 11) := box17503_10_gram1463_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run24_eq : (box17503_10_gram1463_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_10_gram1463_run24 := by decide +kernel

private def box17503_10_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1463_run32 : Option (Grid 11) := box17503_10_gram1463_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run32_eq : (box17503_10_gram1463_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_10_gram1463_run32 := by decide +kernel

private def box17503_10_gram1463_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1463_run40 : Option (Grid 11) := box17503_10_gram1463_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run40_eq : (box17503_10_gram1463_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_10_gram1463_run40 := by decide +kernel

private def box17503_10_gram1463_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_run40.bind (run row17503Orientation.signs 4 0x93a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1463_run48 : Option (Grid 11) := box17503_10_gram1463_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1463_run48_eq : (box17503_10_gram1463_run40.bind (run row17503Orientation.signs 4 0x93a891a89183a941)) = box17503_10_gram1463_run48 := by decide +kernel

private theorem box17503_10_gram1463_run : box17503_10_gram1461_right.bind (run row17503Orientation.signs 52 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a89184918384a1a3819381a0818031) = box17503_10_gram1463_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a89184918384a1a3819381a0818031 box17503_10_gram1463_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a8 box17503_10_gram1463_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_10_gram1463_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_10_gram1463_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_10_gram1463_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a89183a94193a891a89183a94193a891a89183a941 box17503_10_gram1463_run40_eq (box17503_10_gram1463_run48_eq))))))

private def box17503_10_gram1463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1463_run48 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram1463_left : Option (Grid 11) := box17503_10_gram1463_leftRows.map Grid.ofRows
private theorem box17503_10_gram1463_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1463_run48 0 0 1 10 (117531644952031) false = box17503_10_gram1463_left := by decide +kernel

private def box17503_10_gram1463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1463_run48 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram1463_right : Option (Grid 11) := box17503_10_gram1463_rightRows.map Grid.ofRows
private theorem box17503_10_gram1463_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1463_run48 0 0 1 10 (117531644952031) true = box17503_10_gram1463_right := by decide +kernel

private def box17503_10_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_left.bind (run row17503Orientation.signs 8 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a887a175a184a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1464_run0 : Option (Grid 11) := box17503_10_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1464_run0_eq : (box17503_10_gram1463_left.bind (run row17503Orientation.signs 8 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a887a175a184a140a1a381a081a251a941)) = box17503_10_gram1464_run0 := by decide +kernel

private def box17503_10_gram1464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1464_run0.bind (run row17503Orientation.signs 8 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a8))).map Grid.toRows)
private def box17503_10_gram1464_run8 : Option (Grid 11) := box17503_10_gram1464_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1464_run8_eq : (box17503_10_gram1464_run0.bind (run row17503Orientation.signs 8 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a8)) = box17503_10_gram1464_run8 := by decide +kernel

private def box17503_10_gram1464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1464_run8.bind (run row17503Orientation.signs 8 0x84104098905295a192a1a94191a892769183))).map Grid.toRows)
private def box17503_10_gram1464_run16 : Option (Grid 11) := box17503_10_gram1464_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1464_run16_eq : (box17503_10_gram1464_run8.bind (run row17503Orientation.signs 8 0x84104098905295a192a1a94191a892769183)) = box17503_10_gram1464_run16 := by decide +kernel

private def box17503_10_gram1464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1464_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_10_gram1464_run24 : Option (Grid 11) := box17503_10_gram1464_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1464_run24_eq : (box17503_10_gram1464_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_10_gram1464_run24 := by decide +kernel

private theorem box17503_10_gram1464_run : box17503_10_gram1463_left.bind (run row17503Orientation.signs 25 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a887a175a184a140a1a381a081a251a941) = box17503_10_gram1464_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a887a175a184a140a1a381a081a251a941 box17503_10_gram1464_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a8 box17503_10_gram1464_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098905295a192a1a94191a892769183 box17503_10_gram1464_run16_eq (box17503_10_gram1464_run24_eq)))

def box17503_10_gram1464 : Tree 11 := .close 25 0x84104098905295a192a1a94191a8927691837251a941215097a893a891a851a850a887a175a184a140a1a381a081a251a941
private theorem box17503_10_gram1464_checked : box17503_10_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1463_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1464_run (by decide +kernel)

private def box17503_10_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1463_right.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a891a851a850a8918384a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1465_run0 : Option (Grid 11) := box17503_10_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run0_eq : (box17503_10_gram1463_right.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a891a851a850a8918384a1a381a081a941)) = box17503_10_gram1465_run0 := by decide +kernel

private def box17503_10_gram1465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1465_run0.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a8))).map Grid.toRows)
private def box17503_10_gram1465_run8 : Option (Grid 11) := box17503_10_gram1465_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run8_eq : (box17503_10_gram1465_run0.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a8)) = box17503_10_gram1465_run8 := by decide +kernel

private def box17503_10_gram1465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1465_run8.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a8))).map Grid.toRows)
private def box17503_10_gram1465_run16 : Option (Grid 11) := box17503_10_gram1465_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run16_eq : (box17503_10_gram1465_run8.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a8)) = box17503_10_gram1465_run16 := by decide +kernel

private def box17503_10_gram1465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1465_run16.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a8))).map Grid.toRows)
private def box17503_10_gram1465_run24 : Option (Grid 11) := box17503_10_gram1465_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run24_eq : (box17503_10_gram1465_run16.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a8)) = box17503_10_gram1465_run24 := by decide +kernel

private def box17503_10_gram1465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1465_run24.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a87296))).map Grid.toRows)
private def box17503_10_gram1465_run32 : Option (Grid 11) := box17503_10_gram1465_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run32_eq : (box17503_10_gram1465_run24.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a87296)) = box17503_10_gram1465_run32 := by decide +kernel

private def box17503_10_gram1465_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1465_run32.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a098))).map Grid.toRows)
private def box17503_10_gram1465_run40 : Option (Grid 11) := box17503_10_gram1465_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run40_eq : (box17503_10_gram1465_run32.bind (run row17503Orientation.signs 8 0x8490906292a140a1a271a251a9419180215091a890a850a8a098)) = box17503_10_gram1465_run40 := by decide +kernel

private def box17503_10_gram1465_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1465_run40.bind (run row17503Orientation.signs 5 0x8490906292a140a1a271))).map Grid.toRows)
private def box17503_10_gram1465_run48 : Option (Grid 11) := box17503_10_gram1465_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1465_run48_eq : (box17503_10_gram1465_run40.bind (run row17503Orientation.signs 5 0x8490906292a140a1a271)) = box17503_10_gram1465_run48 := by decide +kernel

private theorem box17503_10_gram1465_run : box17503_10_gram1463_right.bind (run row17503Orientation.signs 53 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a891a851a850a8918384a1a381a081a941) = box17503_10_gram1465_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a891a851a850a8918384a1a381a081a941 box17503_10_gram1465_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a8 box17503_10_gram1465_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a8 box17503_10_gram1465_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a8 box17503_10_gram1465_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a87296 box17503_10_gram1465_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8490906292a140a1a271a251a9419180215091a890a850a8a098 box17503_10_gram1465_run40_eq (box17503_10_gram1465_run48_eq))))))

def box17503_10_gram1465 : Tree 11 := .close 53 0x8490906292a140a1a271a251a9419180215091a890a850a8a09872966072906292a1a271a94191a872969183607292a1a271a94197a893a891a87296918392a1a271a94197a893a891a87296918392a1a251a941215097a893a891a851a850a8918384a1a381a081a941
private theorem box17503_10_gram1465_checked : box17503_10_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1463_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1465_run (by decide +kernel)

def box17503_10_gram1463 : Tree 11 := .split 52 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a870a89184918384a1a3819381a0818031 1 10 (117531644952031) box17503_10_gram1464 box17503_10_gram1465
private theorem box17503_10_gram1463_checked : box17503_10_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1461_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1463_run box17503_10_gram1463_left_eq box17503_10_gram1463_right_eq box17503_10_gram1464_checked box17503_10_gram1465_checked

def box17503_10_gram1461 : Tree 11 := .split 10 0x87a187a5918375a19381904151a89184918384a1 1 8 (186794272551659) box17503_10_gram1462 box17503_10_gram1463
private theorem box17503_10_gram1461_checked : box17503_10_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1455_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1461_run box17503_10_gram1461_left_eq box17503_10_gram1461_right_eq box17503_10_gram1462_checked box17503_10_gram1463_checked

def box17503_10_gram1455 : Tree 11 := .split 1 0x51a4 8 10 (-36117040247765) box17503_10_gram1456 box17503_10_gram1461
private theorem box17503_10_gram1455_checked : box17503_10_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1447_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1455_run box17503_10_gram1455_left_eq box17503_10_gram1455_right_eq box17503_10_gram1456_checked box17503_10_gram1461_checked

def box17503_10_gram1447 : Tree 11 := .split 1 0x8431 1 10 (111268983051703) box17503_10_gram1448 box17503_10_gram1455
private theorem box17503_10_gram1447_checked : box17503_10_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1439_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1447_run box17503_10_gram1447_left_eq box17503_10_gram1447_right_eq box17503_10_gram1448_checked box17503_10_gram1455_checked

def box17503_10_gram1439 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram1440 box17503_10_gram1447
theorem box17503_10_gram1439_checked : box17503_10_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1438_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1439_run box17503_10_gram1439_left_eq box17503_10_gram1439_right_eq box17503_10_gram1440_checked box17503_10_gram1447_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
