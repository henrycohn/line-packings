module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram117_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_15_gram118_run0 : Option (Grid 11) := box17503_15_gram118_run0Rows.map Grid.ofRows
private theorem box17503_15_gram118_run0_eq : (box17503_15_gram117_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_15_gram118_run0 := by decide +kernel

private theorem box17503_15_gram118_run : box17503_15_gram117_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_15_gram118_run0 :=
  box17503_15_gram118_run0_eq

private def box17503_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram118_run0 0 0 1 10 (29194608781758) false).map Grid.toRows)
private def box17503_15_gram118_left : Option (Grid 11) := box17503_15_gram118_leftRows.map Grid.ofRows
private theorem box17503_15_gram118_left_eq : splitChild? row17503Orientation.signs box17503_15_gram118_run0 0 0 1 10 (29194608781758) false = box17503_15_gram118_left := by decide +kernel

private def box17503_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram118_run0 0 0 1 10 (29194608781758) true).map Grid.toRows)
private def box17503_15_gram118_right : Option (Grid 11) := box17503_15_gram118_rightRows.map Grid.ofRows
private theorem box17503_15_gram118_right_eq : splitChild? row17503Orientation.signs box17503_15_gram118_run0 0 0 1 10 (29194608781758) true = box17503_15_gram118_right := by decide +kernel

private def box17503_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram118_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_15_gram119_run0 : Option (Grid 11) := box17503_15_gram119_run0Rows.map Grid.ofRows
private theorem box17503_15_gram119_run0_eq : (box17503_15_gram118_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram119_run0 := by decide +kernel

private theorem box17503_15_gram119_run : box17503_15_gram118_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_15_gram119_run0 :=
  box17503_15_gram119_run0_eq

private def box17503_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram119_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram119_left : Option (Grid 11) := box17503_15_gram119_leftRows.map Grid.ofRows
private theorem box17503_15_gram119_left_eq : splitChild? row17503Orientation.signs box17503_15_gram119_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram119_left := by decide +kernel

private def box17503_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram119_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram119_right : Option (Grid 11) := box17503_15_gram119_rightRows.map Grid.ofRows
private theorem box17503_15_gram119_right_eq : splitChild? row17503Orientation.signs box17503_15_gram119_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram119_right := by decide +kernel

private def box17503_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram119_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a2859184718351837083817387a182a175a8a28587a3a07384a1a381))).map Grid.toRows)
private def box17503_15_gram120_run0 : Option (Grid 11) := box17503_15_gram120_run0Rows.map Grid.ofRows
private theorem box17503_15_gram120_run0_eq : (box17503_15_gram119_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a2859184718351837083817387a182a175a8a28587a3a07384a1a381)) = box17503_15_gram120_run0 := by decide +kernel

private def box17503_15_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram120_run0.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a28591847183518370838173))).map Grid.toRows)
private def box17503_15_gram120_run8 : Option (Grid 11) := box17503_15_gram120_run8Rows.map Grid.ofRows
private theorem box17503_15_gram120_run8_eq : (box17503_15_gram120_run0.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a28591847183518370838173)) = box17503_15_gram120_run8 := by decide +kernel

private def box17503_15_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram120_run8.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a0))).map Grid.toRows)
private def box17503_15_gram120_run16 : Option (Grid 11) := box17503_15_gram120_run16Rows.map Grid.ofRows
private theorem box17503_15_gram120_run16_eq : (box17503_15_gram120_run8.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a0)) = box17503_15_gram120_run16 := by decide +kernel

private def box17503_15_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram120_run16.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a1))).map Grid.toRows)
private def box17503_15_gram120_run24 : Option (Grid 11) := box17503_15_gram120_run24Rows.map Grid.ofRows
private theorem box17503_15_gram120_run24_eq : (box17503_15_gram120_run16.bind (run row17503Orientation.signs 8 0xa92121a0a980a0879276a2857285904375a1)) = box17503_15_gram120_run24 := by decide +kernel

private def box17503_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram120_run24.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_15_gram120_run32 : Option (Grid 11) := box17503_15_gram120_run32Rows.map Grid.ofRows
private theorem box17503_15_gram120_run32_eq : (box17503_15_gram120_run24.bind (run row17503Orientation.signs 1 0xa921)) = box17503_15_gram120_run32 := by decide +kernel

private theorem box17503_15_gram120_run : box17503_15_gram119_left.bind (run row17503Orientation.signs 33 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a2859184718351837083817387a182a175a8a28587a3a07384a1a381) = box17503_15_gram120_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a2859184718351837083817387a182a175a8a28587a3a07384a1a381 box17503_15_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a28591847183518370838173 box17503_15_gram120_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a0 box17503_15_gram120_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa92121a0a980a0879276a2857285904375a1 box17503_15_gram120_run24_eq (box17503_15_gram120_run32_eq))))

def box17503_15_gram120 : Tree 11 := .close 33 0xa92121a0a980a0879276a2857285904375a182a140a19781438187318031703121a05187a087a2859184718351837083817387a182a175a8a28587a3a07384a1a381
private theorem box17503_15_gram120_checked : box17503_15_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram120_run (by decide +kernel)

private def box17503_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram119_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381))).map Grid.toRows)
private def box17503_15_gram121_run0 : Option (Grid 11) := box17503_15_gram121_run0Rows.map Grid.ofRows
private theorem box17503_15_gram121_run0_eq : (box17503_15_gram119_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381)) = box17503_15_gram121_run0 := by decide +kernel

private theorem box17503_15_gram121_run : box17503_15_gram119_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381) = box17503_15_gram121_run0 :=
  box17503_15_gram121_run0_eq

def box17503_15_gram121 : Tree 11 := .close 6 0xa871873171a881a787a3a381
private theorem box17503_15_gram121_checked : box17503_15_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram121_run (by decide +kernel)

def box17503_15_gram119 : Tree 11 := .split 1 0xa371 8 10 (-127423732327198) box17503_15_gram120 box17503_15_gram121
private theorem box17503_15_gram119_checked : box17503_15_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram119_run box17503_15_gram119_left_eq box17503_15_gram119_right_eq box17503_15_gram120_checked box17503_15_gram121_checked

private def box17503_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram118_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram122_run0 : Option (Grid 11) := box17503_15_gram122_run0Rows.map Grid.ofRows
private theorem box17503_15_gram122_run0_eq : (box17503_15_gram118_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram122_run0 := by decide +kernel

private theorem box17503_15_gram122_run : box17503_15_gram118_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram122_run0 :=
  box17503_15_gram122_run0_eq

private def box17503_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram122_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram122_left : Option (Grid 11) := box17503_15_gram122_leftRows.map Grid.ofRows
private theorem box17503_15_gram122_left_eq : splitChild? row17503Orientation.signs box17503_15_gram122_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram122_left := by decide +kernel

private def box17503_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram122_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram122_right : Option (Grid 11) := box17503_15_gram122_rightRows.map Grid.ofRows
private theorem box17503_15_gram122_right_eq : splitChild? row17503Orientation.signs box17503_15_gram122_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram122_right := by decide +kernel

private def box17503_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram122_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_15_gram123_run0 : Option (Grid 11) := box17503_15_gram123_run0Rows.map Grid.ofRows
private theorem box17503_15_gram123_run0_eq : (box17503_15_gram122_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_15_gram123_run0 := by decide +kernel

private theorem box17503_15_gram123_run : box17503_15_gram122_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_15_gram123_run0 :=
  box17503_15_gram123_run0_eq

private def box17503_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram123_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram123_left : Option (Grid 11) := box17503_15_gram123_leftRows.map Grid.ofRows
private theorem box17503_15_gram123_left_eq : splitChild? row17503Orientation.signs box17503_15_gram123_run0 0 0 1 8 (129488755795221) false = box17503_15_gram123_left := by decide +kernel

private def box17503_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram123_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram123_right : Option (Grid 11) := box17503_15_gram123_rightRows.map Grid.ofRows
private theorem box17503_15_gram123_right_eq : splitChild? row17503Orientation.signs box17503_15_gram123_run0 0 0 1 8 (129488755795221) true = box17503_15_gram123_right := by decide +kernel

private def box17503_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram123_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083817387a184a182a1a081408187318031))).map Grid.toRows)
private def box17503_15_gram124_run0 : Option (Grid 11) := box17503_15_gram124_run0Rows.map Grid.ofRows
private theorem box17503_15_gram124_run0_eq : (box17503_15_gram123_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083817387a184a182a1a081408187318031)) = box17503_15_gram124_run0 := by decide +kernel

private def box17503_15_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram124_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083))).map Grid.toRows)
private def box17503_15_gram124_run8 : Option (Grid 11) := box17503_15_gram124_run8Rows.map Grid.ofRows
private theorem box17503_15_gram124_run8_eq : (box17503_15_gram124_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083)) = box17503_15_gram124_run8 := by decide +kernel

private def box17503_15_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram124_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a98051a821a85187))).map Grid.toRows)
private def box17503_15_gram124_run16 : Option (Grid 11) := box17503_15_gram124_run16Rows.map Grid.ofRows
private theorem box17503_15_gram124_run16_eq : (box17503_15_gram124_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a98051a821a85187)) = box17503_15_gram124_run16 := by decide +kernel

private def box17503_15_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram124_run16.bind (run row17503Orientation.signs 4 0x7296728575a192a1))).map Grid.toRows)
private def box17503_15_gram124_run24 : Option (Grid 11) := box17503_15_gram124_run24Rows.map Grid.ofRows
private theorem box17503_15_gram124_run24_eq : (box17503_15_gram124_run16.bind (run row17503Orientation.signs 4 0x7296728575a192a1)) = box17503_15_gram124_run24 := by decide +kernel

private theorem box17503_15_gram124_run : box17503_15_gram123_left.bind (run row17503Orientation.signs 28 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083817387a184a182a1a081408187318031) = box17503_15_gram124_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083817387a184a182a1a081408187318031 box17503_15_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083 box17503_15_gram124_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x7296728575a192a19781a25182a021a0a98051a821a85187 box17503_15_gram124_run16_eq (box17503_15_gram124_run24_eq)))

def box17503_15_gram124 : Tree 11 := .close 28 0x7296728575a192a19781a25182a021a0a98051a821a85187a087a285918490847583718351837083817387a184a182a1a081408187318031
private theorem box17503_15_gram124_checked : box17503_15_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram124_run (by decide +kernel)

private def box17503_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram123_right.bind (run row17503Orientation.signs 8 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8918487a3518384a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram125_run0 : Option (Grid 11) := box17503_15_gram125_run0Rows.map Grid.ofRows
private theorem box17503_15_gram125_run0_eq : (box17503_15_gram123_right.bind (run row17503Orientation.signs 8 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8918487a3518384a1a981a381a0818031)) = box17503_15_gram125_run0 := by decide +kernel

private def box17503_15_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram125_run0.bind (run row17503Orientation.signs 8 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8))).map Grid.toRows)
private def box17503_15_gram125_run8 : Option (Grid 11) := box17503_15_gram125_run8Rows.map Grid.ofRows
private theorem box17503_15_gram125_run8_eq : (box17503_15_gram125_run0.bind (run row17503Orientation.signs 8 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8)) = box17503_15_gram125_run8 := by decide +kernel

private def box17503_15_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram125_run8.bind (run row17503Orientation.signs 8 0x91a491a2a92121a09276a285728582a0a28575a182a0a2515187))).map Grid.toRows)
private def box17503_15_gram125_run16 : Option (Grid 11) := box17503_15_gram125_run16Rows.map Grid.ofRows
private theorem box17503_15_gram125_run16_eq : (box17503_15_gram125_run8.bind (run row17503Orientation.signs 8 0x91a491a2a92121a09276a285728582a0a28575a182a0a2515187)) = box17503_15_gram125_run16 := by decide +kernel

private def box17503_15_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram125_run16.bind (run row17503Orientation.signs 5 0x91a491a2a92121a09276))).map Grid.toRows)
private def box17503_15_gram125_run24 : Option (Grid 11) := box17503_15_gram125_run24Rows.map Grid.ofRows
private theorem box17503_15_gram125_run24_eq : (box17503_15_gram125_run16.bind (run row17503Orientation.signs 5 0x91a491a2a92121a09276)) = box17503_15_gram125_run24 := by decide +kernel

private theorem box17503_15_gram125_run : box17503_15_gram123_right.bind (run row17503Orientation.signs 29 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8918487a3518384a1a981a381a0818031) = box17503_15_gram125_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8918487a3518384a1a981a381a0818031 box17503_15_gram125_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8 box17503_15_gram125_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x91a491a2a92121a09276a285728582a0a28575a182a0a2515187 box17503_15_gram125_run16_eq (box17503_15_gram125_run24_eq)))

def box17503_15_gram125 : Tree 11 := .close 29 0x91a491a2a92121a09276a285728582a0a28575a182a0a251518775a1978151a85187a087708387a175a8918487a3518384a1a981a381a0818031
private theorem box17503_15_gram125_checked : box17503_15_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram125_run (by decide +kernel)

def box17503_15_gram123 : Tree 11 := .split 3 0x53a882a5a285 1 8 (129488755795221) box17503_15_gram124 box17503_15_gram125
private theorem box17503_15_gram123_checked : box17503_15_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram123_run box17503_15_gram123_left_eq box17503_15_gram123_right_eq box17503_15_gram124_checked box17503_15_gram125_checked

private def box17503_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram122_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram126_run0 : Option (Grid 11) := box17503_15_gram126_run0Rows.map Grid.ofRows
private theorem box17503_15_gram126_run0_eq : (box17503_15_gram122_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a28582a1a25151a8518353a8a381)) = box17503_15_gram126_run0 := by decide +kernel

private def box17503_15_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram126_run0.bind (run row17503Orientation.signs 3 0xa28582a1a285))).map Grid.toRows)
private def box17503_15_gram126_run8 : Option (Grid 11) := box17503_15_gram126_run8Rows.map Grid.ofRows
private theorem box17503_15_gram126_run8_eq : (box17503_15_gram126_run0.bind (run row17503Orientation.signs 3 0xa28582a1a285)) = box17503_15_gram126_run8 := by decide +kernel

private theorem box17503_15_gram126_run : box17503_15_gram122_right.bind (run row17503Orientation.signs 11 0xa28582a1a28582a1a28582a1a25151a8518353a8a381) = box17503_15_gram126_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a1a28582a1a28582a1a25151a8518353a8a381 box17503_15_gram126_run0_eq (box17503_15_gram126_run8_eq)

private def box17503_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram126_run8 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram126_left : Option (Grid 11) := box17503_15_gram126_leftRows.map Grid.ofRows
private theorem box17503_15_gram126_left_eq : splitChild? row17503Orientation.signs box17503_15_gram126_run8 0 0 1 8 (129488755795221) false = box17503_15_gram126_left := by decide +kernel

private def box17503_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram126_run8 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram126_right : Option (Grid 11) := box17503_15_gram126_rightRows.map Grid.ofRows
private theorem box17503_15_gram126_right_eq : splitChild? row17503Orientation.signs box17503_15_gram126_run8 0 0 1 8 (129488755795221) true = box17503_15_gram126_right := by decide +kernel

private def box17503_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram126_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_15_gram127_run0 : Option (Grid 11) := box17503_15_gram127_run0Rows.map Grid.ofRows
private theorem box17503_15_gram127_run0_eq : (box17503_15_gram126_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_15_gram127_run0 := by decide +kernel

private theorem box17503_15_gram127_run : box17503_15_gram126_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_15_gram127_run0 :=
  box17503_15_gram127_run0_eq

def box17503_15_gram127 : Tree 11 := .close 2 0x87a18731
private theorem box17503_15_gram127_checked : box17503_15_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram126_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram127_run (by decide +kernel)

private def box17503_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram126_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a14381904151a8a28587a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram128_run0 : Option (Grid 11) := box17503_15_gram128_run0Rows.map Grid.ofRows
private theorem box17503_15_gram128_run0_eq : (box17503_15_gram126_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a14381904151a8a28587a384a182a1a381a0818031)) = box17503_15_gram128_run0 := by decide +kernel

private def box17503_15_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram128_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a143819041))).map Grid.toRows)
private def box17503_15_gram128_run8 : Option (Grid 11) := box17503_15_gram128_run8Rows.map Grid.ofRows
private theorem box17503_15_gram128_run8_eq : (box17503_15_gram128_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a143819041)) = box17503_15_gram128_run8 := by decide +kernel

private def box17503_15_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram128_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a28591847183))).map Grid.toRows)
private def box17503_15_gram128_run16 : Option (Grid 11) := box17503_15_gram128_run16Rows.map Grid.ofRows
private theorem box17503_15_gram128_run16_eq : (box17503_15_gram128_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0a9805187a087a28591847183)) = box17503_15_gram128_run16 := by decide +kernel

private def box17503_15_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram128_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a19781a251))).map Grid.toRows)
private def box17503_15_gram128_run24 : Option (Grid 11) := box17503_15_gram128_run24Rows.map Grid.ofRows
private theorem box17503_15_gram128_run24_eq : (box17503_15_gram128_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a19781a251)) = box17503_15_gram128_run24 := by decide +kernel

private theorem box17503_15_gram128_run : box17503_15_gram126_right.bind (run row17503Orientation.signs 30 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a14381904151a8a28587a384a182a1a381a0818031) = box17503_15_gram128_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a14381904151a8a28587a384a182a1a381a0818031 box17503_15_gram128_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a143819041 box17503_15_gram128_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a19781a25182a021a0a9805187a087a28591847183 box17503_15_gram128_run16_eq (box17503_15_gram128_run24_eq)))

def box17503_15_gram128 : Tree 11 := .close 30 0x21a77296a28592a19781a25182a021a0a9805187a087a2859184718370838173904387a175a182a14381904151a8a28587a384a182a1a381a0818031
private theorem box17503_15_gram128_checked : box17503_15_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram128_run (by decide +kernel)

def box17503_15_gram126 : Tree 11 := .split 11 0xa28582a1a28582a1a28582a1a25151a8518353a8a381 1 8 (129488755795221) box17503_15_gram127 box17503_15_gram128
private theorem box17503_15_gram126_checked : box17503_15_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram126_run box17503_15_gram126_left_eq box17503_15_gram126_right_eq box17503_15_gram127_checked box17503_15_gram128_checked

def box17503_15_gram122 : Tree 11 := .split 1 0xa041 8 10 (-127423732327198) box17503_15_gram123 box17503_15_gram126
private theorem box17503_15_gram122_checked : box17503_15_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram122_run box17503_15_gram122_left_eq box17503_15_gram122_right_eq box17503_15_gram123_checked box17503_15_gram126_checked

def box17503_15_gram118 : Tree 11 := .split 3 0x408184a18031 1 10 (29194608781758) box17503_15_gram119 box17503_15_gram122
theorem box17503_15_gram118_checked : box17503_15_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram118_run box17503_15_gram118_left_eq box17503_15_gram118_right_eq box17503_15_gram119_checked box17503_15_gram122_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
