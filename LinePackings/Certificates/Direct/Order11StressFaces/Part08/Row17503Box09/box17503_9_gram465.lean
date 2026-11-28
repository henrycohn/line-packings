module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram465_run : box17503_9_gram383_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram383_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram383_right

private def box17503_9_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram383_right 0 0 1 10 (47626367285479) false).map Grid.toRows)
private def box17503_9_gram465_left : Option (Grid 11) := box17503_9_gram465_leftRows.map Grid.ofRows
private theorem box17503_9_gram465_left_eq : splitChild? row17503Orientation.signs box17503_9_gram383_right 0 0 1 10 (47626367285479) false = box17503_9_gram465_left := by decide +kernel

private def box17503_9_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram383_right 0 0 1 10 (47626367285479) true).map Grid.toRows)
private def box17503_9_gram465_right : Option (Grid 11) := box17503_9_gram465_rightRows.map Grid.ofRows
private theorem box17503_9_gram465_right_eq : splitChild? row17503Orientation.signs box17503_9_gram383_right 0 0 1 10 (47626367285479) true = box17503_9_gram465_right := by decide +kernel

private def box17503_9_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram465_left.bind (run row17503Orientation.signs 8 0xa87387a1a831a387a87387a1a381a371))).map Grid.toRows)
private def box17503_9_gram466_run0 : Option (Grid 11) := box17503_9_gram466_run0Rows.map Grid.ofRows
private theorem box17503_9_gram466_run0_eq : (box17503_9_gram465_left.bind (run row17503Orientation.signs 8 0xa87387a1a831a387a87387a1a381a371)) = box17503_9_gram466_run0 := by decide +kernel

private theorem box17503_9_gram466_run : box17503_9_gram465_left.bind (run row17503Orientation.signs 8 0xa87387a1a831a387a87387a1a381a371) = box17503_9_gram466_run0 :=
  box17503_9_gram466_run0_eq

def box17503_9_gram466 : Tree 11 := .close 8 0xa87387a1a831a387a87387a1a381a371
private theorem box17503_9_gram466_checked : box17503_9_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram465_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram466_run (by decide +kernel)

private theorem box17503_9_gram467_run : box17503_9_gram465_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram465_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram465_right

private def box17503_9_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram465_right 0 0 1 8 (149737229246834) false).map Grid.toRows)
private def box17503_9_gram467_left : Option (Grid 11) := box17503_9_gram467_leftRows.map Grid.ofRows
private theorem box17503_9_gram467_left_eq : splitChild? row17503Orientation.signs box17503_9_gram465_right 0 0 1 8 (149737229246834) false = box17503_9_gram467_left := by decide +kernel

private def box17503_9_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram465_right 0 0 1 8 (149737229246834) true).map Grid.toRows)
private def box17503_9_gram467_right : Option (Grid 11) := box17503_9_gram467_rightRows.map Grid.ofRows
private theorem box17503_9_gram467_right_eq : splitChild? row17503Orientation.signs box17503_9_gram465_right 0 0 1 8 (149737229246834) true = box17503_9_gram467_right := by decide +kernel

private def box17503_9_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram467_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram468_run0 : Option (Grid 11) := box17503_9_gram468_run0Rows.map Grid.ofRows
private theorem box17503_9_gram468_run0_eq : (box17503_9_gram467_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram468_run0 := by decide +kernel

private theorem box17503_9_gram468_run : box17503_9_gram467_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram468_run0 :=
  box17503_9_gram468_run0_eq

def box17503_9_gram468 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram468_checked : box17503_9_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram467_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram468_run (by decide +kernel)

private theorem box17503_9_gram469_run : box17503_9_gram467_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram467_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram467_right

private def box17503_9_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram467_right 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram469_left : Option (Grid 11) := box17503_9_gram469_leftRows.map Grid.ofRows
private theorem box17503_9_gram469_left_eq : splitChild? row17503Orientation.signs box17503_9_gram467_right 0 0 1 10 (72774703502950) false = box17503_9_gram469_left := by decide +kernel

private def box17503_9_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram467_right 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram469_right : Option (Grid 11) := box17503_9_gram469_rightRows.map Grid.ofRows
private theorem box17503_9_gram469_right_eq : splitChild? row17503Orientation.signs box17503_9_gram467_right 0 0 1 10 (72774703502950) true = box17503_9_gram469_right := by decide +kernel

private def box17503_9_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram469_left.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a154a151a7518375a853a851a887a3a381))).map Grid.toRows)
private def box17503_9_gram470_run0 : Option (Grid 11) := box17503_9_gram470_run0Rows.map Grid.ofRows
private theorem box17503_9_gram470_run0_eq : (box17503_9_gram469_left.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a154a151a7518375a853a851a887a3a381)) = box17503_9_gram470_run0 := by decide +kernel

private def box17503_9_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram470_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a1))).map Grid.toRows)
private def box17503_9_gram470_run8 : Option (Grid 11) := box17503_9_gram470_run8Rows.map Grid.ofRows
private theorem box17503_9_gram470_run8_eq : (box17503_9_gram470_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a1)) = box17503_9_gram470_run8 := by decide +kernel

private def box17503_9_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram470_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978174518270723081a7a1875187))).map Grid.toRows)
private def box17503_9_gram470_run16 : Option (Grid 11) := box17503_9_gram470_run16Rows.map Grid.ofRows
private theorem box17503_9_gram470_run16_eq : (box17503_9_gram470_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978174518270723081a7a1875187)) = box17503_9_gram470_run16 := by decide +kernel

private def box17503_9_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram470_run16.bind (run row17503Orientation.signs 6 0x927692857285957475a174a1))).map Grid.toRows)
private def box17503_9_gram470_run24 : Option (Grid 11) := box17503_9_gram470_run24Rows.map Grid.ofRows
private theorem box17503_9_gram470_run24_eq : (box17503_9_gram470_run16.bind (run row17503Orientation.signs 6 0x927692857285957475a174a1)) = box17503_9_gram470_run24 := by decide +kernel

private theorem box17503_9_gram470_run : box17503_9_gram469_left.bind (run row17503Orientation.signs 30 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a154a151a7518375a853a851a887a3a381) = box17503_9_gram470_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a154a151a7518375a853a851a887a3a381 box17503_9_gram470_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a1 box17503_9_gram470_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x927692857285957475a174a154a1978174518270723081a7a1875187 box17503_9_gram470_run16_eq (box17503_9_gram470_run24_eq)))

def box17503_9_gram470 : Tree 11 := .close 30 0x927692857285957475a174a154a1978174518270723081a7a1875187918371837083817387a1a87187a575a154a151a7518375a853a851a887a3a381
private theorem box17503_9_gram470_checked : box17503_9_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram469_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram470_run (by decide +kernel)

private theorem box17503_9_gram471_run : box17503_9_gram469_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram469_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram469_right

private def box17503_9_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram469_right 0 0 8 10 (-22478031068009) false).map Grid.toRows)
private def box17503_9_gram471_left : Option (Grid 11) := box17503_9_gram471_leftRows.map Grid.ofRows
private theorem box17503_9_gram471_left_eq : splitChild? row17503Orientation.signs box17503_9_gram469_right 0 0 8 10 (-22478031068009) false = box17503_9_gram471_left := by decide +kernel

private def box17503_9_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram469_right 0 0 8 10 (-22478031068009) true).map Grid.toRows)
private def box17503_9_gram471_right : Option (Grid 11) := box17503_9_gram471_rightRows.map Grid.ofRows
private theorem box17503_9_gram471_right_eq : splitChild? row17503Orientation.signs box17503_9_gram469_right 0 0 8 10 (-22478031068009) true = box17503_9_gram471_right := by decide +kernel

private theorem box17503_9_gram472_run : box17503_9_gram471_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram471_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram471_left

private def box17503_9_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram471_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram472_left : Option (Grid 11) := box17503_9_gram472_leftRows.map Grid.ofRows
private theorem box17503_9_gram472_left_eq : splitChild? row17503Orientation.signs box17503_9_gram471_left 0 0 1 8 (174126806918569) false = box17503_9_gram472_left := by decide +kernel

private def box17503_9_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram471_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram472_right : Option (Grid 11) := box17503_9_gram472_rightRows.map Grid.ofRows
private theorem box17503_9_gram472_right_eq : splitChild? row17503Orientation.signs box17503_9_gram471_left 0 0 1 8 (174126806918569) true = box17503_9_gram472_right := by decide +kernel

private def box17503_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram472_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a18791837083817387a187a3a38193818031))).map Grid.toRows)
private def box17503_9_gram473_run0 : Option (Grid 11) := box17503_9_gram473_run0Rows.map Grid.ofRows
private theorem box17503_9_gram473_run0_eq : (box17503_9_gram472_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a18791837083817387a187a3a38193818031)) = box17503_9_gram473_run0 := by decide +kernel

private def box17503_9_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram473_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a187))).map Grid.toRows)
private def box17503_9_gram473_run8 : Option (Grid 11) := box17503_9_gram473_run8Rows.map Grid.ofRows
private theorem box17503_9_gram473_run8_eq : (box17503_9_gram473_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a187)) = box17503_9_gram473_run8 := by decide +kernel

private def box17503_9_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram473_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a1))).map Grid.toRows)
private def box17503_9_gram473_run16 : Option (Grid 11) := box17503_9_gram473_run16Rows.map Grid.ofRows
private theorem box17503_9_gram473_run16_eq : (box17503_9_gram473_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97484a174a1)) = box17503_9_gram473_run16 := by decide +kernel

private theorem box17503_9_gram473_run : box17503_9_gram472_left.bind (run row17503Orientation.signs 24 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a18791837083817387a187a3a38193818031) = box17503_9_gram473_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a18791837083817387a187a3a38193818031 box17503_9_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a187 box17503_9_gram473_run8_eq (box17503_9_gram473_run16_eq))

def box17503_9_gram473 : Tree 11 := .close 24 0x21a99276a28572859184a97484a174a197817481a8718270723075a871a8a18791837083817387a187a3a38193818031
private theorem box17503_9_gram473_checked : box17503_9_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram472_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram473_run (by decide +kernel)

private def box17503_9_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram472_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_9_gram474_run0 : Option (Grid 11) := box17503_9_gram474_run0Rows.map Grid.ofRows
private theorem box17503_9_gram474_run0_eq : (box17503_9_gram472_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_9_gram474_run0 := by decide +kernel

private theorem box17503_9_gram474_run : box17503_9_gram472_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_9_gram474_run0 :=
  box17503_9_gram474_run0_eq

private def box17503_9_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram474_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram474_left : Option (Grid 11) := box17503_9_gram474_leftRows.map Grid.ofRows
private theorem box17503_9_gram474_left_eq : splitChild? row17503Orientation.signs box17503_9_gram474_run0 0 0 1 10 (85348871611685) false = box17503_9_gram474_left := by decide +kernel

private def box17503_9_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram474_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram474_right : Option (Grid 11) := box17503_9_gram474_rightRows.map Grid.ofRows
private theorem box17503_9_gram474_right_eq : splitChild? row17503Orientation.signs box17503_9_gram474_run0 0 0 1 10 (85348871611685) true = box17503_9_gram474_right := by decide +kernel

private def box17503_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram474_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a1938175a853a871a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_9_gram475_run0 : Option (Grid 11) := box17503_9_gram475_run0Rows.map Grid.ofRows
private theorem box17503_9_gram475_run0_eq : (box17503_9_gram474_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a1938175a853a871a8918487a3918384a1a381)) = box17503_9_gram475_run0 := by decide +kernel

private def box17503_9_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram475_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a19381))).map Grid.toRows)
private def box17503_9_gram475_run8 : Option (Grid 11) := box17503_9_gram475_run8Rows.map Grid.ofRows
private theorem box17503_9_gram475_run8_eq : (box17503_9_gram475_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a19381)) = box17503_9_gram475_run8 := by decide +kernel

private def box17503_9_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram475_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a251))).map Grid.toRows)
private def box17503_9_gram475_run16 : Option (Grid 11) := box17503_9_gram475_run16Rows.map Grid.ofRows
private theorem box17503_9_gram475_run16_eq : (box17503_9_gram475_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a251)) = box17503_9_gram475_run16 := by decide +kernel

private def box17503_9_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram475_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a083))).map Grid.toRows)
private def box17503_9_gram475_run24 : Option (Grid 11) := box17503_9_gram475_run24Rows.map Grid.ofRows
private theorem box17503_9_gram475_run24_eq : (box17503_9_gram475_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a083)) = box17503_9_gram475_run24 := by decide +kernel

private def box17503_9_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram475_run24.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a8))).map Grid.toRows)
private def box17503_9_gram475_run32 : Option (Grid 11) := box17503_9_gram475_run32Rows.map Grid.ofRows
private theorem box17503_9_gram475_run32_eq : (box17503_9_gram475_run24.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a8)) = box17503_9_gram475_run32 := by decide +kernel

private def box17503_9_gram475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram475_run32.bind (run row17503Orientation.signs 7 0xa52121305120a210321021a95087))).map Grid.toRows)
private def box17503_9_gram475_run40 : Option (Grid 11) := box17503_9_gram475_run40Rows.map Grid.ofRows
private theorem box17503_9_gram475_run40_eq : (box17503_9_gram475_run32.bind (run row17503Orientation.signs 7 0xa52121305120a210321021a95087)) = box17503_9_gram475_run40 := by decide +kernel

private theorem box17503_9_gram475_run : box17503_9_gram474_left.bind (run row17503Orientation.signs 47 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a1938175a853a871a8918487a3918384a1a381) = box17503_9_gram475_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a1938175a853a871a8918487a3918384a1a381 box17503_9_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a19381 box17503_9_gram475_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a251 box17503_9_gram475_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a083 box17503_9_gram475_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a8 box17503_9_gram475_run32_eq (box17503_9_gram475_run40_eq)))))

def box17503_9_gram475 : Tree 11 := .close 47 0xa52121305120a210321021a9508792767285918475a1a25182a0215097a851a850a884a781a75187a087a974a08375a184a174a197817481a871a371a25171a851a881a791835183708387a1938175a853a871a8918487a3918384a1a381
private theorem box17503_9_gram475_checked : box17503_9_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram474_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram475_run (by decide +kernel)

private def box17503_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram474_right.bind (run row17503Orientation.signs 8 0x918354a1938151a851a4918487a3918384a1a381))).map Grid.toRows)
private def box17503_9_gram476_run0 : Option (Grid 11) := box17503_9_gram476_run0Rows.map Grid.ofRows
private theorem box17503_9_gram476_run0_eq : (box17503_9_gram474_right.bind (run row17503Orientation.signs 8 0x918354a1938151a851a4918487a3918384a1a381)) = box17503_9_gram476_run0 := by decide +kernel

private def box17503_9_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram476_run0.bind (run row17503Orientation.signs 2 0x918354a1))).map Grid.toRows)
private def box17503_9_gram476_run8 : Option (Grid 11) := box17503_9_gram476_run8Rows.map Grid.ofRows
private theorem box17503_9_gram476_run8_eq : (box17503_9_gram476_run0.bind (run row17503Orientation.signs 2 0x918354a1)) = box17503_9_gram476_run8 := by decide +kernel

private theorem box17503_9_gram476_run : box17503_9_gram474_right.bind (run row17503Orientation.signs 10 0x918354a1938151a851a4918487a3918384a1a381) = box17503_9_gram476_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918354a1938151a851a4918487a3918384a1a381 box17503_9_gram476_run0_eq (box17503_9_gram476_run8_eq)

private def box17503_9_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram476_run8 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram476_left : Option (Grid 11) := box17503_9_gram476_leftRows.map Grid.ofRows
private theorem box17503_9_gram476_left_eq : splitChild? row17503Orientation.signs box17503_9_gram476_run8 0 0 8 10 (-35052199176745) false = box17503_9_gram476_left := by decide +kernel

private def box17503_9_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram476_run8 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram476_right : Option (Grid 11) := box17503_9_gram476_rightRows.map Grid.ofRows
private theorem box17503_9_gram476_right_eq : splitChild? row17503Orientation.signs box17503_9_gram476_run8 0 0 8 10 (-35052199176745) true = box17503_9_gram476_right := by decide +kernel

private def box17503_9_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram476_left.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a251703175a871a851a89183708387a19381a081))).map Grid.toRows)
private def box17503_9_gram477_run0 : Option (Grid 11) := box17503_9_gram477_run0Rows.map Grid.ofRows
private theorem box17503_9_gram477_run0_eq : (box17503_9_gram476_left.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a251703175a871a851a89183708387a19381a081)) = box17503_9_gram477_run0 := by decide +kernel

private def box17503_9_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram477_run0.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a2517031))).map Grid.toRows)
private def box17503_9_gram477_run8 : Option (Grid 11) := box17503_9_gram477_run8Rows.map Grid.ofRows
private theorem box17503_9_gram477_run8_eq : (box17503_9_gram477_run0.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a2517031)) = box17503_9_gram477_run8 := by decide +kernel

private def box17503_9_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram477_run8.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a2859184))).map Grid.toRows)
private def box17503_9_gram477_run16 : Option (Grid 11) := box17503_9_gram477_run16Rows.map Grid.ofRows
private theorem box17503_9_gram477_run16_eq : (box17503_9_gram477_run8.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a2859184)) = box17503_9_gram477_run16 := by decide +kernel

private def box17503_9_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram477_run16.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183))).map Grid.toRows)
private def box17503_9_gram477_run24 : Option (Grid 11) := box17503_9_gram477_run24Rows.map Grid.ofRows
private theorem box17503_9_gram477_run24_eq : (box17503_9_gram477_run16.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183)) = box17503_9_gram477_run24 := by decide +kernel

private def box17503_9_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram477_run24.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a0))).map Grid.toRows)
private def box17503_9_gram477_run32 : Option (Grid 11) := box17503_9_gram477_run32Rows.map Grid.ofRows
private theorem box17503_9_gram477_run32_eq : (box17503_9_gram477_run24.bind (run row17503Orientation.signs 8 0x7296728597a4976292a17251a92182a021a0)) = box17503_9_gram477_run32 := by decide +kernel

private def box17503_9_gram477_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram477_run32.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_9_gram477_run40 : Option (Grid 11) := box17503_9_gram477_run40Rows.map Grid.ofRows
private theorem box17503_9_gram477_run40_eq : (box17503_9_gram477_run32.bind (run row17503Orientation.signs 1 0x7296)) = box17503_9_gram477_run40 := by decide +kernel

private theorem box17503_9_gram477_run : box17503_9_gram476_left.bind (run row17503Orientation.signs 41 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a251703175a871a851a89183708387a19381a081) = box17503_9_gram477_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a251703175a871a851a89183708387a19381a081 box17503_9_gram477_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a2517031 box17503_9_gram477_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a2859184 box17503_9_gram477_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183 box17503_9_gram477_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x7296728597a4976292a17251a92182a021a0 box17503_9_gram477_run32_eq (box17503_9_gram477_run40_eq)))))

def box17503_9_gram477 : Tree 11 := .close 41 0x7296728597a4976292a17251a92182a021a09276a2857285a974978182a0a2859183938182a0a2859183938182a0a285918482a084a7a08775a174a17451a251703175a871a851a89183708387a19381a081
private theorem box17503_9_gram477_checked : box17503_9_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram476_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram477_run (by decide +kernel)

private def box17503_9_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram476_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a25151a8918487a3918384a19381a0819031))).map Grid.toRows)
private def box17503_9_gram478_run0 : Option (Grid 11) := box17503_9_gram478_run0Rows.map Grid.ofRows
private theorem box17503_9_gram478_run0_eq : (box17503_9_gram476_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a25151a8918487a3918384a19381a0819031)) = box17503_9_gram478_run0 := by decide +kernel

private def box17503_9_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram478_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a251))).map Grid.toRows)
private def box17503_9_gram478_run8 : Option (Grid 11) := box17503_9_gram478_run8Rows.map Grid.ofRows
private theorem box17503_9_gram478_run8_eq : (box17503_9_gram478_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a251)) = box17503_9_gram478_run8 := by decide +kernel

private def box17503_9_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram478_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a087))).map Grid.toRows)
private def box17503_9_gram478_run16 : Option (Grid 11) := box17503_9_gram478_run16Rows.map Grid.ofRows
private theorem box17503_9_gram478_run16_eq : (box17503_9_gram478_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a087)) = box17503_9_gram478_run16 := by decide +kernel

private def box17503_9_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram478_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a285))).map Grid.toRows)
private def box17503_9_gram478_run24 : Option (Grid 11) := box17503_9_gram478_run24Rows.map Grid.ofRows
private theorem box17503_9_gram478_run24_eq : (box17503_9_gram478_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a285)) = box17503_9_gram478_run24 := by decide +kernel

private def box17503_9_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram478_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a0))).map Grid.toRows)
private def box17503_9_gram478_run32 : Option (Grid 11) := box17503_9_gram478_run32Rows.map Grid.ofRows
private theorem box17503_9_gram478_run32_eq : (box17503_9_gram478_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a2857285905292a140a1a251425182a0)) = box17503_9_gram478_run32 := by decide +kernel

private def box17503_9_gram478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram478_run32.bind (run row17503Orientation.signs 5 0x5420421021a940989276))).map Grid.toRows)
private def box17503_9_gram478_run40 : Option (Grid 11) := box17503_9_gram478_run40Rows.map Grid.ofRows
private theorem box17503_9_gram478_run40_eq : (box17503_9_gram478_run32.bind (run row17503Orientation.signs 5 0x5420421021a940989276)) = box17503_9_gram478_run40 := by decide +kernel

private theorem box17503_9_gram478_run : box17503_9_gram476_right.bind (run row17503Orientation.signs 45 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a25151a8918487a3918384a19381a0819031) = box17503_9_gram478_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a25151a8918487a3918384a19381a0819031 box17503_9_gram478_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a251 box17503_9_gram478_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a087 box17503_9_gram478_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a285 box17503_9_gram478_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x5420421021a940989276a2857285905292a140a1a251425182a0 box17503_9_gram478_run32_eq (box17503_9_gram478_run40_eq)))))

def box17503_9_gram478 : Tree 11 := .close 45 0x5420421021a940989276a2857285905292a140a1a251425182a09580215097a890a850a8a0879276a2857285a97474a19781703182a071a8a0879183708387a175a154a193817451a25151a8918487a3918384a19381a0819031
private theorem box17503_9_gram478_checked : box17503_9_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram476_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram478_run (by decide +kernel)

def box17503_9_gram476 : Tree 11 := .split 10 0x918354a1938151a851a4918487a3918384a1a381 8 10 (-35052199176745) box17503_9_gram477 box17503_9_gram478
private theorem box17503_9_gram476_checked : box17503_9_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram474_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram476_run box17503_9_gram476_left_eq box17503_9_gram476_right_eq box17503_9_gram477_checked box17503_9_gram478_checked

def box17503_9_gram474 : Tree 11 := .split 4 0xa083a38184318031 1 10 (85348871611685) box17503_9_gram475 box17503_9_gram476
private theorem box17503_9_gram474_checked : box17503_9_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram472_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram474_run box17503_9_gram474_left_eq box17503_9_gram474_right_eq box17503_9_gram475_checked box17503_9_gram476_checked

def box17503_9_gram472 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram473 box17503_9_gram474
private theorem box17503_9_gram472_checked : box17503_9_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram471_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram472_run box17503_9_gram472_left_eq box17503_9_gram472_right_eq box17503_9_gram473_checked box17503_9_gram474_checked

private def box17503_9_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram471_right.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a1745187a575a154a151a7518375a853a8a381))).map Grid.toRows)
private def box17503_9_gram479_run0 : Option (Grid 11) := box17503_9_gram479_run0Rows.map Grid.ofRows
private theorem box17503_9_gram479_run0_eq : (box17503_9_gram471_right.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a1745187a575a154a151a7518375a853a8a381)) = box17503_9_gram479_run0 := by decide +kernel

private def box17503_9_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram479_run0.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a17451))).map Grid.toRows)
private def box17503_9_gram479_run8 : Option (Grid 11) := box17503_9_gram479_run8Rows.map Grid.ofRows
private theorem box17503_9_gram479_run8_eq : (box17503_9_gram479_run0.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a17451)) = box17503_9_gram479_run8 := by decide +kernel

private def box17503_9_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram479_run8.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a7))).map Grid.toRows)
private def box17503_9_gram479_run16 : Option (Grid 11) := box17503_9_gram479_run16Rows.map Grid.ofRows
private theorem box17503_9_gram479_run16_eq : (box17503_9_gram479_run8.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a7)) = box17503_9_gram479_run16 := by decide +kernel

private def box17503_9_gram479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram479_run16.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a871))).map Grid.toRows)
private def box17503_9_gram479_run24 : Option (Grid 11) := box17503_9_gram479_run24Rows.map Grid.ofRows
private theorem box17503_9_gram479_run24_eq : (box17503_9_gram479_run16.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a871)) = box17503_9_gram479_run24 := by decide +kernel

private def box17503_9_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram479_run24.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184))).map Grid.toRows)
private def box17503_9_gram479_run32 : Option (Grid 11) := box17503_9_gram479_run32Rows.map Grid.ofRows
private theorem box17503_9_gram479_run32_eq : (box17503_9_gram479_run24.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184)) = box17503_9_gram479_run32 := by decide +kernel

private def box17503_9_gram479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram479_run32.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270))).map Grid.toRows)
private def box17503_9_gram479_run40 : Option (Grid 11) := box17503_9_gram479_run40Rows.map Grid.ofRows
private theorem box17503_9_gram479_run40_eq : (box17503_9_gram479_run32.bind (run row17503Orientation.signs 8 0x9062603232919231932132a021a0a290928082703270)) = box17503_9_gram479_run40 := by decide +kernel

private def box17503_9_gram479_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram479_run40.bind (run row17503Orientation.signs 3 0x906260323291))).map Grid.toRows)
private def box17503_9_gram479_run48 : Option (Grid 11) := box17503_9_gram479_run48Rows.map Grid.ofRows
private theorem box17503_9_gram479_run48_eq : (box17503_9_gram479_run40.bind (run row17503Orientation.signs 3 0x906260323291)) = box17503_9_gram479_run48 := by decide +kernel

private theorem box17503_9_gram479_run : box17503_9_gram471_right.bind (run row17503Orientation.signs 51 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a1745187a575a154a151a7518375a853a8a381) = box17503_9_gram479_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a1745187a575a154a151a7518375a853a8a381 box17503_9_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a17451 box17503_9_gram479_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a7 box17503_9_gram479_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a871 box17503_9_gram479_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184 box17503_9_gram479_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x9062603232919231932132a021a0a290928082703270 box17503_9_gram479_run40_eq (box17503_9_gram479_run48_eq))))))

def box17503_9_gram479 : Tree 11 := .close 51 0x9062603232919231932132a021a0a290928082703270a25093a890a850a8a087927693849184a974918384a174a1978193814381a8719041803170314031723071a884a743a781a7a387a18791837083817387a1745187a575a154a151a7518375a853a8a381
private theorem box17503_9_gram479_checked : box17503_9_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram471_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram479_run (by decide +kernel)

def box17503_9_gram471 : Tree 11 := .split 0 0x0 8 10 (-22478031068009) box17503_9_gram472 box17503_9_gram479
private theorem box17503_9_gram471_checked : box17503_9_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram469_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram471_run box17503_9_gram471_left_eq box17503_9_gram471_right_eq box17503_9_gram472_checked box17503_9_gram479_checked

def box17503_9_gram469 : Tree 11 := .split 0 0x0 1 10 (72774703502950) box17503_9_gram470 box17503_9_gram471
private theorem box17503_9_gram469_checked : box17503_9_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram467_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram469_run box17503_9_gram469_left_eq box17503_9_gram469_right_eq box17503_9_gram470_checked box17503_9_gram471_checked

def box17503_9_gram467 : Tree 11 := .split 0 0x0 1 8 (149737229246834) box17503_9_gram468 box17503_9_gram469
private theorem box17503_9_gram467_checked : box17503_9_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram465_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram467_run box17503_9_gram467_left_eq box17503_9_gram467_right_eq box17503_9_gram468_checked box17503_9_gram469_checked

def box17503_9_gram465 : Tree 11 := .split 0 0x0 1 10 (47626367285479) box17503_9_gram466 box17503_9_gram467
theorem box17503_9_gram465_checked : box17503_9_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram383_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram465_run box17503_9_gram465_left_eq box17503_9_gram465_right_eq box17503_9_gram466_checked box17503_9_gram467_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
