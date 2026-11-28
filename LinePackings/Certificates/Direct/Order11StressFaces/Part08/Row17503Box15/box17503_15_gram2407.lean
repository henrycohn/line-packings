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
private theorem box17503_15_gram2407_run : box17503_15_gram2369_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2369_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2369_right

private def box17503_15_gram2407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2369_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2407_left : Option (Grid 11) := box17503_15_gram2407_leftRows.map Grid.ofRows
private theorem box17503_15_gram2407_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2369_right 0 0 1 8 (129488755795221) false = box17503_15_gram2407_left := by decide +kernel

private def box17503_15_gram2407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2369_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2407_right : Option (Grid 11) := box17503_15_gram2407_rightRows.map Grid.ofRows
private theorem box17503_15_gram2407_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2369_right 0 0 1 8 (129488755795221) true = box17503_15_gram2407_right := by decide +kernel

private def box17503_15_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2407_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_15_gram2408_run0 : Option (Grid 11) := box17503_15_gram2408_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2408_run0_eq : (box17503_15_gram2407_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_15_gram2408_run0 := by decide +kernel

private theorem box17503_15_gram2408_run : box17503_15_gram2407_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_15_gram2408_run0 :=
  box17503_15_gram2408_run0_eq

private def box17503_15_gram2408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2408_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2408_left : Option (Grid 11) := box17503_15_gram2408_leftRows.map Grid.ofRows
private theorem box17503_15_gram2408_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2408_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2408_left := by decide +kernel

private def box17503_15_gram2408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2408_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2408_right : Option (Grid 11) := box17503_15_gram2408_rightRows.map Grid.ofRows
private theorem box17503_15_gram2408_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2408_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2408_right := by decide +kernel

private def box17503_15_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2408_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081))).map Grid.toRows)
private def box17503_15_gram2409_run0 : Option (Grid 11) := box17503_15_gram2409_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2409_run0_eq : (box17503_15_gram2408_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081)) = box17503_15_gram2409_run0 := by decide +kernel

private theorem box17503_15_gram2409_run : box17503_15_gram2408_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081) = box17503_15_gram2409_run0 :=
  box17503_15_gram2409_run0_eq

private def box17503_15_gram2409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2409_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2409_left : Option (Grid 11) := box17503_15_gram2409_leftRows.map Grid.ofRows
private theorem box17503_15_gram2409_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2409_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2409_left := by decide +kernel

private def box17503_15_gram2409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2409_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2409_right : Option (Grid 11) := box17503_15_gram2409_rightRows.map Grid.ofRows
private theorem box17503_15_gram2409_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2409_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2409_right := by decide +kernel

private def box17503_15_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2409_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a28582a0a28582a054a1a25153a851a8a381))).map Grid.toRows)
private def box17503_15_gram2410_run0 : Option (Grid 11) := box17503_15_gram2410_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2410_run0_eq : (box17503_15_gram2409_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a28582a0a28582a054a1a25153a851a8a381)) = box17503_15_gram2410_run0 := by decide +kernel

private def box17503_15_gram2410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2410_run0.bind (run row17503Orientation.signs 4 0xa28584a082a0a285))).map Grid.toRows)
private def box17503_15_gram2410_run8 : Option (Grid 11) := box17503_15_gram2410_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2410_run8_eq : (box17503_15_gram2410_run0.bind (run row17503Orientation.signs 4 0xa28584a082a0a285)) = box17503_15_gram2410_run8 := by decide +kernel

private theorem box17503_15_gram2410_run : box17503_15_gram2409_left.bind (run row17503Orientation.signs 12 0xa28584a082a0a28582a0a28582a054a1a25153a851a8a381) = box17503_15_gram2410_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28584a082a0a28582a0a28582a054a1a25153a851a8a381 box17503_15_gram2410_run0_eq (box17503_15_gram2410_run8_eq)

private def box17503_15_gram2410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2410_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2410_left : Option (Grid 11) := box17503_15_gram2410_leftRows.map Grid.ofRows
private theorem box17503_15_gram2410_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2410_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2410_left := by decide +kernel

private def box17503_15_gram2410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2410_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2410_right : Option (Grid 11) := box17503_15_gram2410_rightRows.map Grid.ofRows
private theorem box17503_15_gram2410_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2410_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2410_right := by decide +kernel

private def box17503_15_gram2411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2410_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_15_gram2411_run0 : Option (Grid 11) := box17503_15_gram2411_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2411_run0_eq : (box17503_15_gram2410_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a050a89184954384a193814381a08140818031)) = box17503_15_gram2411_run0 := by decide +kernel

private def box17503_15_gram2411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2411_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a98121a050a8))).map Grid.toRows)
private def box17503_15_gram2411_run8 : Option (Grid 11) := box17503_15_gram2411_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2411_run8_eq : (box17503_15_gram2411_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a98121a050a8)) = box17503_15_gram2411_run8 := by decide +kernel

private theorem box17503_15_gram2411_run : box17503_15_gram2410_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1a98121a050a89184954384a193814381a08140818031) = box17503_15_gram2411_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a98121a050a89184954384a193814381a08140818031 box17503_15_gram2411_run0_eq (box17503_15_gram2411_run8_eq)

def box17503_15_gram2411 : Tree 11 := .close 15 0x809490a2905292a1a98121a050a89184954384a193814381a08140818031
private theorem box17503_15_gram2411_checked : box17503_15_gram2411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2410_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2411_run (by decide +kernel)

private def box17503_15_gram2412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2410_right.bind (run row17503Orientation.signs 8 0x809490a2905240819285a943954354a1a9819381438153a851a850a8918484a1a381))).map Grid.toRows)
private def box17503_15_gram2412_run0 : Option (Grid 11) := box17503_15_gram2412_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2412_run0_eq : (box17503_15_gram2410_right.bind (run row17503Orientation.signs 8 0x809490a2905240819285a943954354a1a9819381438153a851a850a8918484a1a381)) = box17503_15_gram2412_run0 := by decide +kernel

private def box17503_15_gram2412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2412_run0.bind (run row17503Orientation.signs 8 0x809490a2905240819285a943954354a1a981))).map Grid.toRows)
private def box17503_15_gram2412_run8 : Option (Grid 11) := box17503_15_gram2412_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2412_run8_eq : (box17503_15_gram2412_run0.bind (run row17503Orientation.signs 8 0x809490a2905240819285a943954354a1a981)) = box17503_15_gram2412_run8 := by decide +kernel

private def box17503_15_gram2412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2412_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram2412_run16 : Option (Grid 11) := box17503_15_gram2412_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2412_run16_eq : (box17503_15_gram2412_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram2412_run16 := by decide +kernel

private theorem box17503_15_gram2412_run : box17503_15_gram2410_right.bind (run row17503Orientation.signs 17 0x809490a2905240819285a943954354a1a9819381438153a851a850a8918484a1a381) = box17503_15_gram2412_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905240819285a943954354a1a9819381438153a851a850a8918484a1a381 box17503_15_gram2412_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905240819285a943954354a1a981 box17503_15_gram2412_run8_eq (box17503_15_gram2412_run16_eq))

def box17503_15_gram2412 : Tree 11 := .close 17 0x809490a2905240819285a943954354a1a9819381438153a851a850a8918484a1a381
private theorem box17503_15_gram2412_checked : box17503_15_gram2412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2410_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2412_run (by decide +kernel)

def box17503_15_gram2410 : Tree 11 := .split 12 0xa28584a082a0a28582a0a28582a054a1a25153a851a8a381 1 8 (117554285930045) box17503_15_gram2411 box17503_15_gram2412
private theorem box17503_15_gram2410_checked : box17503_15_gram2410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2409_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2410_run box17503_15_gram2410_left_eq box17503_15_gram2410_right_eq box17503_15_gram2411_checked box17503_15_gram2412_checked

private def box17503_15_gram2413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2409_right.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a2859184908484a082a0a25050a840a1a081))).map Grid.toRows)
private def box17503_15_gram2413_run0 : Option (Grid 11) := box17503_15_gram2413_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2413_run0_eq : (box17503_15_gram2409_right.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a2859184908484a082a0a25050a840a1a081)) = box17503_15_gram2413_run0 := by decide +kernel

private def box17503_15_gram2413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2413_run0.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a285))).map Grid.toRows)
private def box17503_15_gram2413_run8 : Option (Grid 11) := box17503_15_gram2413_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2413_run8_eq : (box17503_15_gram2413_run0.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a285)) = box17503_15_gram2413_run8 := by decide +kernel

private def box17503_15_gram2413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2413_run8.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a98190814081))).map Grid.toRows)
private def box17503_15_gram2413_run16 : Option (Grid 11) := box17503_15_gram2413_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2413_run16_eq : (box17503_15_gram2413_run8.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a98190814081)) = box17503_15_gram2413_run16 := by decide +kernel

private def box17503_15_gram2413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2413_run16.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298))).map Grid.toRows)
private def box17503_15_gram2413_run24 : Option (Grid 11) := box17503_15_gram2413_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2413_run24_eq : (box17503_15_gram2413_run16.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298)) = box17503_15_gram2413_run24 := by decide +kernel

private def box17503_15_gram2413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2413_run24.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a49052))).map Grid.toRows)
private def box17503_15_gram2413_run32 : Option (Grid 11) := box17503_15_gram2413_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2413_run32_eq : (box17503_15_gram2413_run24.bind (run row17503Orientation.signs 8 0xa92121a09180a9404098a28591a421a490a49052)) = box17503_15_gram2413_run32 := by decide +kernel

private def box17503_15_gram2413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2413_run32.bind (run row17503Orientation.signs 2 0xa92121a0))).map Grid.toRows)
private def box17503_15_gram2413_run40 : Option (Grid 11) := box17503_15_gram2413_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2413_run40_eq : (box17503_15_gram2413_run32.bind (run row17503Orientation.signs 2 0xa92121a0)) = box17503_15_gram2413_run40 := by decide +kernel

private theorem box17503_15_gram2413_run : box17503_15_gram2409_right.bind (run row17503Orientation.signs 42 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a2859184908484a082a0a25050a840a1a081) = box17503_15_gram2413_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a2859184908484a082a0a25050a840a1a081 box17503_15_gram2413_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a285 box17503_15_gram2413_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a98190814081 box17503_15_gram2413_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298 box17503_15_gram2413_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa92121a09180a9404098a28591a421a490a49052 box17503_15_gram2413_run32_eq (box17503_15_gram2413_run40_eq)))))

def box17503_15_gram2413 : Tree 11 := .close 42 0xa92121a09180a9404098a28591a421a490a4905292a1a98182a042a021a09580a9204298a28592859184905292a1a9819081408184a082a021a09580a285408182a0a2859184908484a082a0a25050a840a1a081
private theorem box17503_15_gram2413_checked : box17503_15_gram2413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2409_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2413_run (by decide +kernel)

def box17503_15_gram2409 : Tree 11 := .split 5 0x904191a451a440a1a081 8 10 (-66030530111298) box17503_15_gram2410 box17503_15_gram2413
private theorem box17503_15_gram2409_checked : box17503_15_gram2409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2408_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2409_run box17503_15_gram2409_left_eq box17503_15_gram2409_right_eq box17503_15_gram2410_checked box17503_15_gram2413_checked

private def box17503_15_gram2414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2408_right.bind (run row17503Orientation.signs 3 0x51a440a1a041))).map Grid.toRows)
private def box17503_15_gram2414_run0 : Option (Grid 11) := box17503_15_gram2414_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2414_run0_eq : (box17503_15_gram2408_right.bind (run row17503Orientation.signs 3 0x51a440a1a041)) = box17503_15_gram2414_run0 := by decide +kernel

private theorem box17503_15_gram2414_run : box17503_15_gram2408_right.bind (run row17503Orientation.signs 3 0x51a440a1a041) = box17503_15_gram2414_run0 :=
  box17503_15_gram2414_run0_eq

private def box17503_15_gram2414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2414_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2414_left : Option (Grid 11) := box17503_15_gram2414_leftRows.map Grid.ofRows
private theorem box17503_15_gram2414_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2414_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2414_left := by decide +kernel

private def box17503_15_gram2414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2414_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2414_right : Option (Grid 11) := box17503_15_gram2414_rightRows.map Grid.ofRows
private theorem box17503_15_gram2414_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2414_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2414_right := by decide +kernel

private def box17503_15_gram2415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2414_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a25151a891a484a1))).map Grid.toRows)
private def box17503_15_gram2415_run0 : Option (Grid 11) := box17503_15_gram2415_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2415_run0_eq : (box17503_15_gram2414_left.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a0a25151a891a484a1)) = box17503_15_gram2415_run0 := by decide +kernel

private def box17503_15_gram2415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2415_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2415_run8 : Option (Grid 11) := box17503_15_gram2415_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2415_run8_eq : (box17503_15_gram2415_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2415_run8 := by decide +kernel

private theorem box17503_15_gram2415_run : box17503_15_gram2414_left.bind (run row17503Orientation.signs 9 0xa28582a0a285904182a0a25151a891a484a1) = box17503_15_gram2415_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a0a285904182a0a25151a891a484a1 box17503_15_gram2415_run0_eq (box17503_15_gram2415_run8_eq)

private def box17503_15_gram2415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2415_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2415_left : Option (Grid 11) := box17503_15_gram2415_leftRows.map Grid.ofRows
private theorem box17503_15_gram2415_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2415_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2415_left := by decide +kernel

private def box17503_15_gram2415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2415_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2415_right : Option (Grid 11) := box17503_15_gram2415_rightRows.map Grid.ofRows
private theorem box17503_15_gram2415_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2415_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2415_right := by decide +kernel

private def box17503_15_gram2416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2415_left.bind (run row17503Orientation.signs 8 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram2416_run0 : Option (Grid 11) := box17503_15_gram2416_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2416_run0_eq : (box17503_15_gram2415_left.bind (run row17503Orientation.signs 8 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a850a89184908484a1a381a08140818031)) = box17503_15_gram2416_run0 := by decide +kernel

private def box17503_15_gram2416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2416_run0.bind (run row17503Orientation.signs 8 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a8))).map Grid.toRows)
private def box17503_15_gram2416_run8 : Option (Grid 11) := box17503_15_gram2416_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2416_run8_eq : (box17503_15_gram2416_run0.bind (run row17503Orientation.signs 8 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a8)) = box17503_15_gram2416_run8 := by decide +kernel

private def box17503_15_gram2416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2416_run8.bind (run row17503Orientation.signs 8 0x90a2a09290529081a920a28592859184a94395439062605254a1))).map Grid.toRows)
private def box17503_15_gram2416_run16 : Option (Grid 11) := box17503_15_gram2416_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2416_run16_eq : (box17503_15_gram2416_run8.bind (run row17503Orientation.signs 8 0x90a2a09290529081a920a28592859184a94395439062605254a1)) = box17503_15_gram2416_run16 := by decide +kernel

private def box17503_15_gram2416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2416_run16.bind (run row17503Orientation.signs 5 0x90a2a09290529081a920))).map Grid.toRows)
private def box17503_15_gram2416_run24 : Option (Grid 11) := box17503_15_gram2416_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2416_run24_eq : (box17503_15_gram2416_run16.bind (run row17503Orientation.signs 5 0x90a2a09290529081a920)) = box17503_15_gram2416_run24 := by decide +kernel

private theorem box17503_15_gram2416_run : box17503_15_gram2415_left.bind (run row17503Orientation.signs 29 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a850a89184908484a1a381a08140818031) = box17503_15_gram2416_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a850a89184908484a1a381a08140818031 box17503_15_gram2416_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a8 box17503_15_gram2416_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2a09290529081a920a28592859184a94395439062605254a1 box17503_15_gram2416_run16_eq (box17503_15_gram2416_run24_eq)))

def box17503_15_gram2416 : Tree 11 := .close 29 0x90a2a09290529081a920a28592859184a94395439062605254a1a98193814381908184a082a053a851a850a89184908484a1a381a08140818031
private theorem box17503_15_gram2416_checked : box17503_15_gram2416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2415_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2416_run (by decide +kernel)

private def box17503_15_gram2417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2415_right.bind (run row17503Orientation.signs 8 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a850a89184908484a1a381a08140818031))).map Grid.toRows)
private def box17503_15_gram2417_run0 : Option (Grid 11) := box17503_15_gram2417_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2417_run0_eq : (box17503_15_gram2415_right.bind (run row17503Orientation.signs 8 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a850a89184908484a1a381a08140818031)) = box17503_15_gram2417_run0 := by decide +kernel

private def box17503_15_gram2417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2417_run0.bind (run row17503Orientation.signs 8 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram2417_run8 : Option (Grid 11) := box17503_15_gram2417_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2417_run8_eq : (box17503_15_gram2417_run0.bind (run row17503Orientation.signs 8 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a8)) = box17503_15_gram2417_run8 := by decide +kernel

private def box17503_15_gram2417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2417_run8.bind (run row17503Orientation.signs 8 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1))).map Grid.toRows)
private def box17503_15_gram2417_run16 : Option (Grid 11) := box17503_15_gram2417_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2417_run16_eq : (box17503_15_gram2417_run8.bind (run row17503Orientation.signs 8 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1)) = box17503_15_gram2417_run16 := by decide +kernel

private def box17503_15_gram2417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2417_run16.bind (run row17503Orientation.signs 6 0x908490a2a0924081a9418490))).map Grid.toRows)
private def box17503_15_gram2417_run24 : Option (Grid 11) := box17503_15_gram2417_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2417_run24_eq : (box17503_15_gram2417_run16.bind (run row17503Orientation.signs 6 0x908490a2a0924081a9418490)) = box17503_15_gram2417_run24 := by decide +kernel

private theorem box17503_15_gram2417_run : box17503_15_gram2415_right.bind (run row17503Orientation.signs 30 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a850a89184908484a1a381a08140818031) = box17503_15_gram2417_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a850a89184908484a1a381a08140818031 box17503_15_gram2417_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a8 box17503_15_gram2417_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1 box17503_15_gram2417_run16_eq (box17503_15_gram2417_run24_eq)))

def box17503_15_gram2417 : Tree 11 := .close 30 0x908490a2a0924081a94184909180905292a8a2859285a943954354a1a98193814381908182a053a891a851a850a89184908484a1a381a08140818031
private theorem box17503_15_gram2417_checked : box17503_15_gram2417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2415_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2417_run (by decide +kernel)

def box17503_15_gram2415 : Tree 11 := .split 9 0xa28582a0a285904182a0a25151a891a484a1 1 8 (117554285930045) box17503_15_gram2416 box17503_15_gram2417
private theorem box17503_15_gram2415_checked : box17503_15_gram2415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2414_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2415_run box17503_15_gram2415_left_eq box17503_15_gram2415_right_eq box17503_15_gram2416_checked box17503_15_gram2417_checked

private def box17503_15_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2414_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram2418_run0 : Option (Grid 11) := box17503_15_gram2418_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2418_run0_eq : (box17503_15_gram2414_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8918484a1a081)) = box17503_15_gram2418_run0 := by decide +kernel

private def box17503_15_gram2418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2418_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_15_gram2418_run8 : Option (Grid 11) := box17503_15_gram2418_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2418_run8_eq : (box17503_15_gram2418_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_15_gram2418_run8 := by decide +kernel

private theorem box17503_15_gram2418_run : box17503_15_gram2414_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a251904151a8918484a1a081) = box17503_15_gram2418_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a251904151a8918484a1a081 box17503_15_gram2418_run0_eq (box17503_15_gram2418_run8_eq)

private def box17503_15_gram2418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2418_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2418_left : Option (Grid 11) := box17503_15_gram2418_leftRows.map Grid.ofRows
private theorem box17503_15_gram2418_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2418_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2418_left := by decide +kernel

private def box17503_15_gram2418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2418_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2418_right : Option (Grid 11) := box17503_15_gram2418_rightRows.map Grid.ofRows
private theorem box17503_15_gram2418_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2418_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2418_right := by decide +kernel

private def box17503_15_gram2419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2418_left.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a050a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2419_run0 : Option (Grid 11) := box17503_15_gram2419_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2419_run0_eq : (box17503_15_gram2418_left.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a050a8918484a140a1a3819381a0818031)) = box17503_15_gram2419_run0 := by decide +kernel

private def box17503_15_gram2419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2419_run0.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a0))).map Grid.toRows)
private def box17503_15_gram2419_run8 : Option (Grid 11) := box17503_15_gram2419_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2419_run8_eq : (box17503_15_gram2419_run0.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a0)) = box17503_15_gram2419_run8 := by decide +kernel

private def box17503_15_gram2419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2419_run8.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28591849084906260526032))).map Grid.toRows)
private def box17503_15_gram2419_run16 : Option (Grid 11) := box17503_15_gram2419_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2419_run16_eq : (box17503_15_gram2419_run8.bind (run row17503Orientation.signs 8 0x9342938142a0918032404298a28591849084906260526032)) = box17503_15_gram2419_run16 := by decide +kernel

private def box17503_15_gram2419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2419_run16.bind (run row17503Orientation.signs 4 0x9342938142a09180))).map Grid.toRows)
private def box17503_15_gram2419_run24 : Option (Grid 11) := box17503_15_gram2419_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2419_run24_eq : (box17503_15_gram2419_run16.bind (run row17503Orientation.signs 4 0x9342938142a09180)) = box17503_15_gram2419_run24 := by decide +kernel

private theorem box17503_15_gram2419_run : box17503_15_gram2418_left.bind (run row17503Orientation.signs 28 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a050a8918484a140a1a3819381a0818031) = box17503_15_gram2419_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a050a8918484a140a1a3819381a0818031 box17503_15_gram2419_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a0 box17503_15_gram2419_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9342938142a0918032404298a28591849084906260526032 box17503_15_gram2419_run16_eq (box17503_15_gram2419_run24_eq)))

def box17503_15_gram2419 : Tree 11 := .close 28 0x9342938142a0918032404298a2859184908490626052603243814081923184a082a042a032a021a050a8918484a140a1a3819381a0818031
private theorem box17503_15_gram2419_checked : box17503_15_gram2419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2418_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2419_run (by decide +kernel)

private def box17503_15_gram2420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2418_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a193814381408182a053a850a8918484a1a981a3818031))).map Grid.toRows)
private def box17503_15_gram2420_run0 : Option (Grid 11) := box17503_15_gram2420_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2420_run0_eq : (box17503_15_gram2418_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a193814381408182a053a850a8918484a1a981a3818031)) = box17503_15_gram2420_run0 := by decide +kernel

private def box17503_15_gram2420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2420_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1938143814081))).map Grid.toRows)
private def box17503_15_gram2420_run8 : Option (Grid 11) := box17503_15_gram2420_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2420_run8_eq : (box17503_15_gram2420_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1938143814081)) = box17503_15_gram2420_run8 := by decide +kernel

private def box17503_15_gram2420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2420_run8.bind (run row17503Orientation.signs 3 0x8094905292a8))).map Grid.toRows)
private def box17503_15_gram2420_run16 : Option (Grid 11) := box17503_15_gram2420_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2420_run16_eq : (box17503_15_gram2420_run8.bind (run row17503Orientation.signs 3 0x8094905292a8)) = box17503_15_gram2420_run16 := by decide +kernel

private theorem box17503_15_gram2420_run : box17503_15_gram2418_right.bind (run row17503Orientation.signs 19 0x8094905292a8a2859285a943954354a193814381408182a053a850a8918484a1a981a3818031) = box17503_15_gram2420_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a8a2859285a943954354a193814381408182a053a850a8918484a1a981a3818031 box17503_15_gram2420_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a8a2859285a943954354a1938143814081 box17503_15_gram2420_run8_eq (box17503_15_gram2420_run16_eq))

def box17503_15_gram2420 : Tree 11 := .close 19 0x8094905292a8a2859285a943954354a193814381408182a053a850a8918484a1a981a3818031
private theorem box17503_15_gram2420_checked : box17503_15_gram2420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2418_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2420_run (by decide +kernel)

def box17503_15_gram2418 : Tree 11 := .split 10 0xa28582a0a28582a0a251904151a8918484a1a081 1 8 (117554285930045) box17503_15_gram2419 box17503_15_gram2420
private theorem box17503_15_gram2418_checked : box17503_15_gram2418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2414_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2418_run box17503_15_gram2418_left_eq box17503_15_gram2418_right_eq box17503_15_gram2419_checked box17503_15_gram2420_checked

def box17503_15_gram2414 : Tree 11 := .split 3 0x51a440a1a041 8 10 (-66030530111298) box17503_15_gram2415 box17503_15_gram2418
private theorem box17503_15_gram2414_checked : box17503_15_gram2414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2408_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2414_run box17503_15_gram2414_left_eq box17503_15_gram2414_right_eq box17503_15_gram2415_checked box17503_15_gram2418_checked

def box17503_15_gram2408 : Tree 11 := .split 2 0xa0818031 1 10 (164259653656738) box17503_15_gram2409 box17503_15_gram2414
private theorem box17503_15_gram2408_checked : box17503_15_gram2408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2407_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2408_run box17503_15_gram2408_left_eq box17503_15_gram2408_right_eq box17503_15_gram2409_checked box17503_15_gram2414_checked

private theorem box17503_15_gram2421_run : box17503_15_gram2407_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2407_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2407_right

private def box17503_15_gram2421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2407_right 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2421_left : Option (Grid 11) := box17503_15_gram2421_leftRows.map Grid.ofRows
private theorem box17503_15_gram2421_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2407_right 0 0 1 10 (164259653656738) false = box17503_15_gram2421_left := by decide +kernel

private def box17503_15_gram2421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2407_right 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2421_right : Option (Grid 11) := box17503_15_gram2421_rightRows.map Grid.ofRows
private theorem box17503_15_gram2421_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2407_right 0 0 1 10 (164259653656738) true = box17503_15_gram2421_right := by decide +kernel

private def box17503_15_gram2422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2421_left.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_15_gram2422_run0 : Option (Grid 11) := box17503_15_gram2422_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2422_run0_eq : (box17503_15_gram2421_left.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram2422_run0 := by decide +kernel

private theorem box17503_15_gram2422_run : box17503_15_gram2421_left.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram2422_run0 :=
  box17503_15_gram2422_run0_eq

private def box17503_15_gram2422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2422_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2422_left : Option (Grid 11) := box17503_15_gram2422_leftRows.map Grid.ofRows
private theorem box17503_15_gram2422_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2422_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2422_left := by decide +kernel

private def box17503_15_gram2422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2422_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2422_right : Option (Grid 11) := box17503_15_gram2422_rightRows.map Grid.ofRows
private theorem box17503_15_gram2422_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2422_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2422_right := by decide +kernel

private def box17503_15_gram2423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2422_left.bind (run row17503Orientation.signs 4 0x9031938191a4a981))).map Grid.toRows)
private def box17503_15_gram2423_run0 : Option (Grid 11) := box17503_15_gram2423_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2423_run0_eq : (box17503_15_gram2422_left.bind (run row17503Orientation.signs 4 0x9031938191a4a981)) = box17503_15_gram2423_run0 := by decide +kernel

private theorem box17503_15_gram2423_run : box17503_15_gram2422_left.bind (run row17503Orientation.signs 4 0x9031938191a4a981) = box17503_15_gram2423_run0 :=
  box17503_15_gram2423_run0_eq

private def box17503_15_gram2423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2423_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2423_left : Option (Grid 11) := box17503_15_gram2423_leftRows.map Grid.ofRows
private theorem box17503_15_gram2423_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2423_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2423_left := by decide +kernel

private def box17503_15_gram2423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2423_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2423_right : Option (Grid 11) := box17503_15_gram2423_rightRows.map Grid.ofRows
private theorem box17503_15_gram2423_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2423_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2423_right := by decide +kernel

private def box17503_15_gram2424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2423_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a89184908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram2424_run0 : Option (Grid 11) := box17503_15_gram2424_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2424_run0_eq : (box17503_15_gram2423_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a89184908484a140a1a981a381a0818031)) = box17503_15_gram2424_run0 := by decide +kernel

private def box17503_15_gram2424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2424_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a8))).map Grid.toRows)
private def box17503_15_gram2424_run8 : Option (Grid 11) := box17503_15_gram2424_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2424_run8_eq : (box17503_15_gram2424_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a8)) = box17503_15_gram2424_run8 := by decide +kernel

private def box17503_15_gram2424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2424_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a0))).map Grid.toRows)
private def box17503_15_gram2424_run16 : Option (Grid 11) := box17503_15_gram2424_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2424_run16_eq : (box17503_15_gram2424_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a0)) = box17503_15_gram2424_run16 := by decide +kernel

private def box17503_15_gram2424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2424_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a285))).map Grid.toRows)
private def box17503_15_gram2424_run24 : Option (Grid 11) := box17503_15_gram2424_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2424_run24_eq : (box17503_15_gram2424_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941918091a2905221a092a8a285)) = box17503_15_gram2424_run24 := by decide +kernel

private def box17503_15_gram2424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2424_run24.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_15_gram2424_run32 : Option (Grid 11) := box17503_15_gram2424_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2424_run32_eq : (box17503_15_gram2424_run24.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_15_gram2424_run32 := by decide +kernel

private theorem box17503_15_gram2424_run : box17503_15_gram2423_left.bind (run row17503Orientation.signs 35 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a89184908484a140a1a981a381a0818031) = box17503_15_gram2424_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a89184908484a140a1a981a381a0818031 box17503_15_gram2424_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a8 box17503_15_gram2424_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a0 box17503_15_gram2424_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a941918091a2905221a092a8a285 box17503_15_gram2424_run24_eq (box17503_15_gram2424_run32_eq))))

def box17503_15_gram2424 : Tree 11 := .close 35 0x809490a2905292a1a941918091a2905221a092a8a2859285a943954382a093a8a285a94382a054a1938143819081a25153a851a850a89184908484a140a1a981a381a0818031
private theorem box17503_15_gram2424_checked : box17503_15_gram2424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2423_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2424_run (by decide +kernel)

private def box17503_15_gram2425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2423_right.bind (run row17503Orientation.signs 8 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a851a850a884a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram2425_run0 : Option (Grid 11) := box17503_15_gram2425_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2425_run0_eq : (box17503_15_gram2423_right.bind (run row17503Orientation.signs 8 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a851a850a884a190a1a981a381a0818031)) = box17503_15_gram2425_run0 := by decide +kernel

private def box17503_15_gram2425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2425_run0.bind (run row17503Orientation.signs 8 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a8))).map Grid.toRows)
private def box17503_15_gram2425_run8 : Option (Grid 11) := box17503_15_gram2425_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2425_run8_eq : (box17503_15_gram2425_run0.bind (run row17503Orientation.signs 8 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a8)) = box17503_15_gram2425_run8 := by decide +kernel

private def box17503_15_gram2425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2425_run8.bind (run row17503Orientation.signs 6 0x95a882a093a8a28582a0a943))).map Grid.toRows)
private def box17503_15_gram2425_run16 : Option (Grid 11) := box17503_15_gram2425_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2425_run16_eq : (box17503_15_gram2425_run8.bind (run row17503Orientation.signs 6 0x95a882a093a8a28582a0a943)) = box17503_15_gram2425_run16 := by decide +kernel

private theorem box17503_15_gram2425_run : box17503_15_gram2423_right.bind (run row17503Orientation.signs 22 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a851a850a884a190a1a981a381a0818031) = box17503_15_gram2425_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a851a850a884a190a1a981a381a0818031 box17503_15_gram2425_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a8 box17503_15_gram2425_run8_eq (box17503_15_gram2425_run16_eq))

private def box17503_15_gram2425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2425_run16 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram2425_left : Option (Grid 11) := box17503_15_gram2425_leftRows.map Grid.ofRows
private theorem box17503_15_gram2425_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2425_run16 0 0 1 10 (158120333435148) false = box17503_15_gram2425_left := by decide +kernel

private def box17503_15_gram2425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2425_run16 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram2425_right : Option (Grid 11) := box17503_15_gram2425_rightRows.map Grid.ofRows
private theorem box17503_15_gram2425_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2425_run16 0 0 1 10 (158120333435148) true = box17503_15_gram2425_right := by decide +kernel

private def box17503_15_gram2426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2425_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943438182a093a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2426_run0 : Option (Grid 11) := box17503_15_gram2426_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2426_run0_eq : (box17503_15_gram2425_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943438182a093a850a884a140a1a381a081)) = box17503_15_gram2426_run0 := by decide +kernel

private def box17503_15_gram2426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2426_run0.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943))).map Grid.toRows)
private def box17503_15_gram2426_run8 : Option (Grid 11) := box17503_15_gram2426_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2426_run8_eq : (box17503_15_gram2426_run0.bind (run row17503Orientation.signs 6 0x809490a29052a2859285a943)) = box17503_15_gram2426_run8 := by decide +kernel

private theorem box17503_15_gram2426_run : box17503_15_gram2425_left.bind (run row17503Orientation.signs 14 0x809490a29052a2859285a943438182a093a850a884a140a1a381a081) = box17503_15_gram2426_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a29052a2859285a943438182a093a850a884a140a1a381a081 box17503_15_gram2426_run0_eq (box17503_15_gram2426_run8_eq)

def box17503_15_gram2426 : Tree 11 := .close 14 0x809490a29052a2859285a943438182a093a850a884a140a1a381a081
private theorem box17503_15_gram2426_checked : box17503_15_gram2426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2425_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2426_run (by decide +kernel)

private def box17503_15_gram2427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2425_right.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a095a893a89285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2427_run0 : Option (Grid 11) := box17503_15_gram2427_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2427_run0_eq : (box17503_15_gram2425_right.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a095a893a89285a94384a140a1a381a081)) = box17503_15_gram2427_run0 := by decide +kernel

private def box17503_15_gram2427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2427_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a0))).map Grid.toRows)
private def box17503_15_gram2427_run8 : Option (Grid 11) := box17503_15_gram2427_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2427_run8_eq : (box17503_15_gram2427_run0.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a0)) = box17503_15_gram2427_run8 := by decide +kernel

private def box17503_15_gram2427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2427_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180905292a191802130321032a993a8))).map Grid.toRows)
private def box17503_15_gram2427_run16 : Option (Grid 11) := box17503_15_gram2427_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2427_run16_eq : (box17503_15_gram2427_run8.bind (run row17503Orientation.signs 8 0x809490a24081a94184909180905292a191802130321032a993a8)) = box17503_15_gram2427_run16 := by decide +kernel

private def box17503_15_gram2427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2427_run16.bind (run row17503Orientation.signs 5 0x809490a24081a9418490))).map Grid.toRows)
private def box17503_15_gram2427_run24 : Option (Grid 11) := box17503_15_gram2427_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2427_run24_eq : (box17503_15_gram2427_run16.bind (run row17503Orientation.signs 5 0x809490a24081a9418490)) = box17503_15_gram2427_run24 := by decide +kernel

private theorem box17503_15_gram2427_run : box17503_15_gram2425_right.bind (run row17503Orientation.signs 29 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a095a893a89285a94384a140a1a381a081) = box17503_15_gram2427_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a095a893a89285a94384a140a1a381a081 box17503_15_gram2427_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a0 box17503_15_gram2427_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a24081a94184909180905292a191802130321032a993a8 box17503_15_gram2427_run16_eq (box17503_15_gram2427_run24_eq)))

def box17503_15_gram2427 : Tree 11 := .close 29 0x809490a24081a94184909180905292a191802130321032a993a8a28591a4a94390524381908182a021a095a893a89285a94384a140a1a381a081
private theorem box17503_15_gram2427_checked : box17503_15_gram2427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2425_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2427_run (by decide +kernel)

def box17503_15_gram2425 : Tree 11 := .split 22 0x95a882a093a8a28582a0a943954354a193814381a251215053a891a851a850a884a190a1a981a381a0818031 1 10 (158120333435148) box17503_15_gram2426 box17503_15_gram2427
private theorem box17503_15_gram2425_checked : box17503_15_gram2425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2423_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2425_run box17503_15_gram2425_left_eq box17503_15_gram2425_right_eq box17503_15_gram2426_checked box17503_15_gram2427_checked

def box17503_15_gram2423 : Tree 11 := .split 4 0x9031938191a4a981 1 8 (141423225660397) box17503_15_gram2424 box17503_15_gram2425
private theorem box17503_15_gram2423_checked : box17503_15_gram2423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2422_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2423_run box17503_15_gram2423_left_eq box17503_15_gram2423_right_eq box17503_15_gram2424_checked box17503_15_gram2425_checked

private def box17503_15_gram2428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2422_right.bind (run row17503Orientation.signs 3 0xa25151a884a1))).map Grid.toRows)
private def box17503_15_gram2428_run0 : Option (Grid 11) := box17503_15_gram2428_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2428_run0_eq : (box17503_15_gram2422_right.bind (run row17503Orientation.signs 3 0xa25151a884a1)) = box17503_15_gram2428_run0 := by decide +kernel

private theorem box17503_15_gram2428_run : box17503_15_gram2422_right.bind (run row17503Orientation.signs 3 0xa25151a884a1) = box17503_15_gram2428_run0 :=
  box17503_15_gram2428_run0_eq

private def box17503_15_gram2428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2428_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2428_left : Option (Grid 11) := box17503_15_gram2428_leftRows.map Grid.ofRows
private theorem box17503_15_gram2428_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2428_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2428_left := by decide +kernel

private def box17503_15_gram2428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2428_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2428_right : Option (Grid 11) := box17503_15_gram2428_rightRows.map Grid.ofRows
private theorem box17503_15_gram2428_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2428_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2428_right := by decide +kernel

private def box17503_15_gram2429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2428_left.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a891849084908384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_15_gram2429_run0 : Option (Grid 11) := box17503_15_gram2429_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2429_run0_eq : (box17503_15_gram2428_left.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a891849084908384a1a3819381a08140818031)) = box17503_15_gram2429_run0 := by decide +kernel

private def box17503_15_gram2429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2429_run0.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a89184))).map Grid.toRows)
private def box17503_15_gram2429_run8 : Option (Grid 11) := box17503_15_gram2429_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2429_run8_eq : (box17503_15_gram2429_run0.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a89184)) = box17503_15_gram2429_run8 := by decide +kernel

private def box17503_15_gram2429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2429_run8.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a981))).map Grid.toRows)
private def box17503_15_gram2429_run16 : Option (Grid 11) := box17503_15_gram2429_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2429_run16_eq : (box17503_15_gram2429_run8.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a981)) = box17503_15_gram2429_run16 := by decide +kernel

private def box17503_15_gram2429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2429_run16.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a285))).map Grid.toRows)
private def box17503_15_gram2429_run24 : Option (Grid 11) := box17503_15_gram2429_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2429_run24_eq : (box17503_15_gram2429_run16.bind (run row17503Orientation.signs 8 0x809490a29052a940a2859285905282a0a285)) = box17503_15_gram2429_run24 := by decide +kernel

private def box17503_15_gram2429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2429_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram2429_run32 : Option (Grid 11) := box17503_15_gram2429_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2429_run32_eq : (box17503_15_gram2429_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram2429_run32 := by decide +kernel

private theorem box17503_15_gram2429_run : box17503_15_gram2428_left.bind (run row17503Orientation.signs 33 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a891849084908384a1a3819381a08140818031) = box17503_15_gram2429_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a891849084908384a1a3819381a08140818031 box17503_15_gram2429_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a89184 box17503_15_gram2429_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a981 box17503_15_gram2429_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a29052a940a2859285905282a0a285 box17503_15_gram2429_run24_eq (box17503_15_gram2429_run32_eq))))

def box17503_15_gram2429 : Tree 11 := .close 33 0x809490a29052a940a2859285905282a0a2859285954382a093a8a285a94354a1a98193814381408182a053a851a850a891849084908384a1a3819381a08140818031
private theorem box17503_15_gram2429_checked : box17503_15_gram2429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2428_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2429_run (by decide +kernel)

private def box17503_15_gram2430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2428_right.bind (run row17503Orientation.signs 8 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2430_run0 : Option (Grid 11) := box17503_15_gram2430_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2430_run0_eq : (box17503_15_gram2428_right.bind (run row17503Orientation.signs 8 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_15_gram2430_run0 := by decide +kernel

private def box17503_15_gram2430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2430_run0.bind (run row17503Orientation.signs 8 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_15_gram2430_run8 : Option (Grid 11) := box17503_15_gram2430_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2430_run8_eq : (box17503_15_gram2430_run0.bind (run row17503Orientation.signs 8 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a8)) = box17503_15_gram2430_run8 := by decide +kernel

private def box17503_15_gram2430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2430_run8.bind (run row17503Orientation.signs 8 0x4310409880949052928582a095a8a285a943954382a093a8a285))).map Grid.toRows)
private def box17503_15_gram2430_run16 : Option (Grid 11) := box17503_15_gram2430_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2430_run16_eq : (box17503_15_gram2430_run8.bind (run row17503Orientation.signs 8 0x4310409880949052928582a095a8a285a943954382a093a8a285)) = box17503_15_gram2430_run16 := by decide +kernel

private def box17503_15_gram2430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2430_run16.bind (run row17503Orientation.signs 5 0x43104098809490529285))).map Grid.toRows)
private def box17503_15_gram2430_run24 : Option (Grid 11) := box17503_15_gram2430_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2430_run24_eq : (box17503_15_gram2430_run16.bind (run row17503Orientation.signs 5 0x43104098809490529285)) = box17503_15_gram2430_run24 := by decide +kernel

private theorem box17503_15_gram2430_run : box17503_15_gram2428_right.bind (run row17503Orientation.signs 29 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_15_gram2430_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_15_gram2430_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a8 box17503_15_gram2430_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4310409880949052928582a095a8a285a943954382a093a8a285 box17503_15_gram2430_run16_eq (box17503_15_gram2430_run24_eq)))

def box17503_15_gram2430 : Tree 11 := .close 29 0x4310409880949052928582a095a8a285a943954382a093a8a285a94354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_15_gram2430_checked : box17503_15_gram2430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2428_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2430_run (by decide +kernel)

def box17503_15_gram2428 : Tree 11 := .split 3 0xa25151a884a1 1 8 (141423225660397) box17503_15_gram2429 box17503_15_gram2430
private theorem box17503_15_gram2428_checked : box17503_15_gram2428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2422_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2428_run box17503_15_gram2428_left_eq box17503_15_gram2428_right_eq box17503_15_gram2429_checked box17503_15_gram2430_checked

def box17503_15_gram2422 : Tree 11 := .split 2 0x91a451a4 8 10 (-66030530111298) box17503_15_gram2423 box17503_15_gram2428
private theorem box17503_15_gram2422_checked : box17503_15_gram2422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2421_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2422_run box17503_15_gram2422_left_eq box17503_15_gram2422_right_eq box17503_15_gram2423_checked box17503_15_gram2428_checked

private def box17503_15_gram2431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2421_right.bind (run row17503Orientation.signs 6 0x91a451a4a98191a4a981a031))).map Grid.toRows)
private def box17503_15_gram2431_run0 : Option (Grid 11) := box17503_15_gram2431_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2431_run0_eq : (box17503_15_gram2421_right.bind (run row17503Orientation.signs 6 0x91a451a4a98191a4a981a031)) = box17503_15_gram2431_run0 := by decide +kernel

private theorem box17503_15_gram2431_run : box17503_15_gram2421_right.bind (run row17503Orientation.signs 6 0x91a451a4a98191a4a981a031) = box17503_15_gram2431_run0 :=
  box17503_15_gram2431_run0_eq

private def box17503_15_gram2431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2431_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2431_left : Option (Grid 11) := box17503_15_gram2431_leftRows.map Grid.ofRows
private theorem box17503_15_gram2431_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2431_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram2431_left := by decide +kernel

private def box17503_15_gram2431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2431_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2431_right : Option (Grid 11) := box17503_15_gram2431_rightRows.map Grid.ofRows
private theorem box17503_15_gram2431_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2431_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram2431_right := by decide +kernel

private def box17503_15_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2431_left.bind (run row17503Orientation.signs 8 0x9031504354a19381438153a891a851a887a184a140a1a381))).map Grid.toRows)
private def box17503_15_gram2432_run0 : Option (Grid 11) := box17503_15_gram2432_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2432_run0_eq : (box17503_15_gram2431_left.bind (run row17503Orientation.signs 8 0x9031504354a19381438153a891a851a887a184a140a1a381)) = box17503_15_gram2432_run0 := by decide +kernel

private def box17503_15_gram2432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2432_run0.bind (run row17503Orientation.signs 4 0x9031504354a19381))).map Grid.toRows)
private def box17503_15_gram2432_run8 : Option (Grid 11) := box17503_15_gram2432_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2432_run8_eq : (box17503_15_gram2432_run0.bind (run row17503Orientation.signs 4 0x9031504354a19381)) = box17503_15_gram2432_run8 := by decide +kernel

private theorem box17503_15_gram2432_run : box17503_15_gram2431_left.bind (run row17503Orientation.signs 12 0x9031504354a19381438153a891a851a887a184a140a1a381) = box17503_15_gram2432_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9031504354a19381438153a891a851a887a184a140a1a381 box17503_15_gram2432_run0_eq (box17503_15_gram2432_run8_eq)

private def box17503_15_gram2432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2432_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2432_left : Option (Grid 11) := box17503_15_gram2432_leftRows.map Grid.ofRows
private theorem box17503_15_gram2432_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2432_run8 0 0 1 8 (141423225660397) false = box17503_15_gram2432_left := by decide +kernel

private def box17503_15_gram2432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2432_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2432_right : Option (Grid 11) := box17503_15_gram2432_rightRows.map Grid.ofRows
private theorem box17503_15_gram2432_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2432_run8 0 0 1 8 (141423225660397) true = box17503_15_gram2432_right := by decide +kernel

private def box17503_15_gram2433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2432_left.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2433_run0 : Option (Grid 11) := box17503_15_gram2433_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run0_eq : (box17503_15_gram2432_left.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3a94384a1a981a38193814381a0818031)) = box17503_15_gram2433_run0 := by decide +kernel

private def box17503_15_gram2433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run0.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3))).map Grid.toRows)
private def box17503_15_gram2433_run8 : Option (Grid 11) := box17503_15_gram2433_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run8_eq : (box17503_15_gram2433_run0.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3)) = box17503_15_gram2433_run8 := by decide +kernel

private def box17503_15_gram2433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run8.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a193814381))).map Grid.toRows)
private def box17503_15_gram2433_run16 : Option (Grid 11) := box17503_15_gram2433_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run16_eq : (box17503_15_gram2433_run8.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a193814381)) = box17503_15_gram2433_run16 := by decide +kernel

private def box17503_15_gram2433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run16.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a943))).map Grid.toRows)
private def box17503_15_gram2433_run24 : Option (Grid 11) := box17503_15_gram2433_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run24_eq : (box17503_15_gram2433_run16.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a943)) = box17503_15_gram2433_run24 := by decide +kernel

private def box17503_15_gram2433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run24.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285))).map Grid.toRows)
private def box17503_15_gram2433_run32 : Option (Grid 11) := box17503_15_gram2433_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run32_eq : (box17503_15_gram2433_run24.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285)) = box17503_15_gram2433_run32 := by decide +kernel

private def box17503_15_gram2433_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run32.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4))).map Grid.toRows)
private def box17503_15_gram2433_run40 : Option (Grid 11) := box17503_15_gram2433_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run40_eq : (box17503_15_gram2433_run32.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4)) = box17503_15_gram2433_run40 := by decide +kernel

private def box17503_15_gram2433_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run40.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a4))).map Grid.toRows)
private def box17503_15_gram2433_run48 : Option (Grid 11) := box17503_15_gram2433_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run48_eq : (box17503_15_gram2433_run40.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a4)) = box17503_15_gram2433_run48 := by decide +kernel

private def box17503_15_gram2433_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run48.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081))).map Grid.toRows)
private def box17503_15_gram2433_run56 : Option (Grid 11) := box17503_15_gram2433_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run56_eq : (box17503_15_gram2433_run48.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081)) = box17503_15_gram2433_run56 := by decide +kernel

private def box17503_15_gram2433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2433_run56.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a9))).map Grid.toRows)
private def box17503_15_gram2433_run64 : Option (Grid 11) := box17503_15_gram2433_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2433_run64_eq : (box17503_15_gram2433_run56.bind (run row17503Orientation.signs 8 0x953292319180324021304320321032a9)) = box17503_15_gram2433_run64 := by decide +kernel

private theorem box17503_15_gram2433_run : box17503_15_gram2432_left.bind (run row17503Orientation.signs 72 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3a94384a1a981a38193814381a0818031) = box17503_15_gram2433_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3a94384a1a981a38193814381a0818031 box17503_15_gram2433_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3 box17503_15_gram2433_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a193814381 box17503_15_gram2433_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a943 box17503_15_gram2433_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285 box17503_15_gram2433_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4 box17503_15_gram2433_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a4 box17503_15_gram2433_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x953292319180324021304320321032a993a8429691a4a943905292a143819081 box17503_15_gram2433_run56_eq (box17503_15_gram2433_run64_eq))))))))

def box17503_15_gram2433 : Tree 11 := .close 72 0x953292319180324021304320321032a993a8429691a4a943905292a143819081408184906480213032a995a893a891a490524081a941849091803210928591a4a9439052908142a021a095a893a8a285928591a4a94382a095a893a8a285a94382a093a8a9439543605254a1938143814081a25153a851a850a886a791a487a3a94384a1a981a38193814381a0818031
private theorem box17503_15_gram2433_checked : box17503_15_gram2433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2432_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2433_run (by decide +kernel)

private def box17503_15_gram2434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2432_right.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2434_run0 : Option (Grid 11) := box17503_15_gram2434_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run0_eq : (box17503_15_gram2432_right.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a94387a184a140a1a38193814381a0818031)) = box17503_15_gram2434_run0 := by decide +kernel

private def box17503_15_gram2434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run0.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a943))).map Grid.toRows)
private def box17503_15_gram2434_run8 : Option (Grid 11) := box17503_15_gram2434_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run8_eq : (box17503_15_gram2434_run0.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a943)) = box17503_15_gram2434_run8 := by decide +kernel

private def box17503_15_gram2434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run8.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a193814381))).map Grid.toRows)
private def box17503_15_gram2434_run16 : Option (Grid 11) := box17503_15_gram2434_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run16_eq : (box17503_15_gram2434_run8.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a193814381)) = box17503_15_gram2434_run16 := by decide +kernel

private def box17503_15_gram2434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run16.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a4))).map Grid.toRows)
private def box17503_15_gram2434_run24 : Option (Grid 11) := box17503_15_gram2434_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run24_eq : (box17503_15_gram2434_run16.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a4)) = box17503_15_gram2434_run24 := by decide +kernel

private def box17503_15_gram2434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run24.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943))).map Grid.toRows)
private def box17503_15_gram2434_run32 : Option (Grid 11) := box17503_15_gram2434_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run32_eq : (box17503_15_gram2434_run24.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943)) = box17503_15_gram2434_run32 := by decide +kernel

private def box17503_15_gram2434_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run32.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a8))).map Grid.toRows)
private def box17503_15_gram2434_run40 : Option (Grid 11) := box17503_15_gram2434_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run40_eq : (box17503_15_gram2434_run32.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a8)) = box17503_15_gram2434_run40 := by decide +kernel

private def box17503_15_gram2434_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run40.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a461946084))).map Grid.toRows)
private def box17503_15_gram2434_run48 : Option (Grid 11) := box17503_15_gram2434_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run48_eq : (box17503_15_gram2434_run40.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a461946084)) = box17503_15_gram2434_run48 := by decide +kernel

private def box17503_15_gram2434_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run48.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a3719271))).map Grid.toRows)
private def box17503_15_gram2434_run56 : Option (Grid 11) := box17503_15_gram2434_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run56_eq : (box17503_15_gram2434_run48.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a3719271)) = box17503_15_gram2434_run56 := by decide +kernel

private def box17503_15_gram2434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run56.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a84296))).map Grid.toRows)
private def box17503_15_gram2434_run64 : Option (Grid 11) := box17503_15_gram2434_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run64_eq : (box17503_15_gram2434_run56.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a84296)) = box17503_15_gram2434_run64 := by decide +kernel

private def box17503_15_gram2434_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run64.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a9439243))).map Grid.toRows)
private def box17503_15_gram2434_run72 : Option (Grid 11) := box17503_15_gram2434_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run72_eq : (box17503_15_gram2434_run64.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a9439243)) = box17503_15_gram2434_run72 := by decide +kernel

private def box17503_15_gram2434_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run72.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a8429692439052))).map Grid.toRows)
private def box17503_15_gram2434_run80 : Option (Grid 11) := box17503_15_gram2434_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run80_eq : (box17503_15_gram2434_run72.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a8429692439052)) = box17503_15_gram2434_run80 := by decide +kernel

private def box17503_15_gram2434_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run80.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253))).map Grid.toRows)
private def box17503_15_gram2434_run88 : Option (Grid 11) := box17503_15_gram2434_run88Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run88_eq : (box17503_15_gram2434_run80.bind (run row17503Orientation.signs 8 0x312032a9219882a5a28592a382a3a293a253)) = box17503_15_gram2434_run88 := by decide +kernel

private def box17503_15_gram2434_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2434_run88.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_15_gram2434_run96 : Option (Grid 11) := box17503_15_gram2434_run96Rows.map Grid.ofRows
private theorem box17503_15_gram2434_run96_eq : (box17503_15_gram2434_run88.bind (run row17503Orientation.signs 1 0x3120)) = box17503_15_gram2434_run96 := by decide +kernel

private theorem box17503_15_gram2434_run : box17503_15_gram2432_right.bind (run row17503Orientation.signs 97 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a94387a184a140a1a38193814381a0818031) = box17503_15_gram2434_run96 :=
  run_from_eq row17503Orientation.signs 8 89 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a94387a184a140a1a38193814381a0818031 box17503_15_gram2434_run0_eq (run_from_eq row17503Orientation.signs 8 81 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a943 box17503_15_gram2434_run8_eq (run_from_eq row17503Orientation.signs 8 73 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a193814381 box17503_15_gram2434_run16_eq (run_from_eq row17503Orientation.signs 8 65 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a4 box17503_15_gram2434_run24_eq (run_from_eq row17503Orientation.signs 8 57 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943 box17503_15_gram2434_run32_eq (run_from_eq row17503Orientation.signs 8 49 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a8 box17503_15_gram2434_run40_eq (run_from_eq row17503Orientation.signs 8 41 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a461946084 box17503_15_gram2434_run48_eq (run_from_eq row17503Orientation.signs 8 33 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a3719271 box17503_15_gram2434_run56_eq (run_from_eq row17503Orientation.signs 8 25 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a84296 box17503_15_gram2434_run64_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a9439243 box17503_15_gram2434_run72_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a8429692439052 box17503_15_gram2434_run80_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a9219882a5a28592a382a3a293a253 box17503_15_gram2434_run88_eq (box17503_15_gram2434_run96_eq))))))))))))

def box17503_15_gram2434 : Tree 11 := .close 97 0x312032a9219882a5a28592a382a3a293a253a25191803240213053a842969243905290816480324095a893a84296a943924386714251648021506120321093a8429651a46194608454a3a9438671a371927172516480215093a891a451a46194608454a37183a94375a197818671648093a853a886a7a69791a46194608487a3a943978143814081a371648093a886a791a47183a9439543605284a154a19381438191a861a851a850a891a487a384a3a94387a184a140a1a38193814381a0818031
private theorem box17503_15_gram2434_checked : box17503_15_gram2434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2432_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2434_run (by decide +kernel)

def box17503_15_gram2432 : Tree 11 := .split 12 0x9031504354a19381438153a891a851a887a184a140a1a381 1 8 (141423225660397) box17503_15_gram2433 box17503_15_gram2434
private theorem box17503_15_gram2432_checked : box17503_15_gram2432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2431_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2432_run box17503_15_gram2432_left_eq box17503_15_gram2432_right_eq box17503_15_gram2433_checked box17503_15_gram2434_checked

private def box17503_15_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2431_right.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_15_gram2435_run0 : Option (Grid 11) := box17503_15_gram2435_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2435_run0_eq : (box17503_15_gram2431_right.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_15_gram2435_run0 := by decide +kernel

private theorem box17503_15_gram2435_run : box17503_15_gram2431_right.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_15_gram2435_run0 :=
  box17503_15_gram2435_run0_eq

private def box17503_15_gram2435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2435_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2435_left : Option (Grid 11) := box17503_15_gram2435_leftRows.map Grid.ofRows
private theorem box17503_15_gram2435_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2435_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2435_left := by decide +kernel

private def box17503_15_gram2435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2435_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2435_right : Option (Grid 11) := box17503_15_gram2435_rightRows.map Grid.ofRows
private theorem box17503_15_gram2435_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2435_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2435_right := by decide +kernel

private def box17503_15_gram2436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2435_left.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a851a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2436_run0 : Option (Grid 11) := box17503_15_gram2436_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2436_run0_eq : (box17503_15_gram2435_left.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a851a850a884a1a981a3819381a0818031)) = box17503_15_gram2436_run0 := by decide +kernel

private def box17503_15_gram2436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2436_run0.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a8))).map Grid.toRows)
private def box17503_15_gram2436_run8 : Option (Grid 11) := box17503_15_gram2436_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2436_run8_eq : (box17503_15_gram2436_run0.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a8)) = box17503_15_gram2436_run8 := by decide +kernel

private def box17503_15_gram2436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2436_run8.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a9439543))).map Grid.toRows)
private def box17503_15_gram2436_run16 : Option (Grid 11) := box17503_15_gram2436_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2436_run16_eq : (box17503_15_gram2436_run8.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a9439543)) = box17503_15_gram2436_run16 := by decide +kernel

private theorem box17503_15_gram2436_run : box17503_15_gram2435_left.bind (run row17503Orientation.signs 24 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a851a850a884a1a981a3819381a0818031) = box17503_15_gram2436_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a851a850a884a1a981a3819381a0818031 box17503_15_gram2436_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a8 box17503_15_gram2436_run8_eq (box17503_15_gram2436_run16_eq))

def box17503_15_gram2436 : Tree 11 := .close 24 0x40989052928582a095a8a285a943954382a093a8a94354a143814081a25153a851a850a884a1a981a3819381a0818031
private theorem box17503_15_gram2436_checked : box17503_15_gram2436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2435_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2436_run (by decide +kernel)

private def box17503_15_gram2437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2435_right.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2437_run0 : Option (Grid 11) := box17503_15_gram2437_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run0_eq : (box17503_15_gram2435_right.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8a94384a1a981a38193814381a0818031)) = box17503_15_gram2437_run0 := by decide +kernel

private def box17503_15_gram2437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram2437_run8 : Option (Grid 11) := box17503_15_gram2437_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run8_eq : (box17503_15_gram2437_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8)) = box17503_15_gram2437_run8 := by decide +kernel

private def box17503_15_gram2437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a1))).map Grid.toRows)
private def box17503_15_gram2437_run16 : Option (Grid 11) := box17503_15_gram2437_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run16_eq : (box17503_15_gram2437_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a1)) = box17503_15_gram2437_run16 := by decide +kernel

private def box17503_15_gram2437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run16.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a0))).map Grid.toRows)
private def box17503_15_gram2437_run24 : Option (Grid 11) := box17503_15_gram2437_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run24_eq : (box17503_15_gram2437_run16.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a0)) = box17503_15_gram2437_run24 := by decide +kernel

private def box17503_15_gram2437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run24.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a285))).map Grid.toRows)
private def box17503_15_gram2437_run32 : Option (Grid 11) := box17503_15_gram2437_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run32_eq : (box17503_15_gram2437_run24.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a285)) = box17503_15_gram2437_run32 := by decide +kernel

private def box17503_15_gram2437_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run32.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a8))).map Grid.toRows)
private def box17503_15_gram2437_run40 : Option (Grid 11) := box17503_15_gram2437_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run40_eq : (box17503_15_gram2437_run32.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a8)) = box17503_15_gram2437_run40 := by decide +kernel

private def box17503_15_gram2437_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run40.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a9))).map Grid.toRows)
private def box17503_15_gram2437_run48 : Option (Grid 11) := box17503_15_gram2437_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run48_eq : (box17503_15_gram2437_run40.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a9)) = box17503_15_gram2437_run48 := by decide +kernel

private def box17503_15_gram2437_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run48.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098))).map Grid.toRows)
private def box17503_15_gram2437_run56 : Option (Grid 11) := box17503_15_gram2437_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run56_eq : (box17503_15_gram2437_run48.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098)) = box17503_15_gram2437_run56 := by decide +kernel

private def box17503_15_gram2437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run56.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a0))).map Grid.toRows)
private def box17503_15_gram2437_run64 : Option (Grid 11) := box17503_15_gram2437_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run64_eq : (box17503_15_gram2437_run56.bind (run row17503Orientation.signs 8 0x321032a993a82198a285928591a4a941a32182a0)) = box17503_15_gram2437_run64 := by decide +kernel

private def box17503_15_gram2437_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2437_run64.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_15_gram2437_run72 : Option (Grid 11) := box17503_15_gram2437_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2437_run72_eq : (box17503_15_gram2437_run64.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_15_gram2437_run72 := by decide +kernel

private theorem box17503_15_gram2437_run : box17503_15_gram2435_right.bind (run row17503Orientation.signs 74 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8a94384a1a981a38193814381a0818031) = box17503_15_gram2437_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8a94384a1a981a38193814381a0818031 box17503_15_gram2437_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8 box17503_15_gram2437_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a1 box17503_15_gram2437_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a0 box17503_15_gram2437_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a285 box17503_15_gram2437_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a8 box17503_15_gram2437_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a9 box17503_15_gram2437_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098 box17503_15_gram2437_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a993a82198a285928591a4a941a32182a0 box17503_15_gram2437_run64_eq (box17503_15_gram2437_run72_eq)))))))))

def box17503_15_gram2437 : Tree 11 := .close 74 0x321032a993a82198a285928591a4a941a32182a091802130321032a993a890a8a298a098829591a4a943905243818490213032a995a89285a943905243814081849095a893a8a943438140818490905295a8a2859285a94382a095a893a8a285a94382a093a8a285a94382a093a8a943954354a143814081a251903193a853a851a850a8a94384a1a981a38193814381a0818031
private theorem box17503_15_gram2437_checked : box17503_15_gram2437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2435_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2437_run (by decide +kernel)

def box17503_15_gram2435 : Tree 11 := .split 2 0x91a884a1 1 8 (141423225660397) box17503_15_gram2436 box17503_15_gram2437
private theorem box17503_15_gram2435_checked : box17503_15_gram2435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2431_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2435_run box17503_15_gram2435_left_eq box17503_15_gram2435_right_eq box17503_15_gram2436_checked box17503_15_gram2437_checked

def box17503_15_gram2431 : Tree 11 := .split 6 0x91a451a4a98191a4a981a031 8 10 (-66030530111298) box17503_15_gram2432 box17503_15_gram2435
private theorem box17503_15_gram2431_checked : box17503_15_gram2431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2421_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2431_run box17503_15_gram2431_left_eq box17503_15_gram2431_right_eq box17503_15_gram2432_checked box17503_15_gram2435_checked

def box17503_15_gram2421 : Tree 11 := .split 0 0x0 1 10 (164259653656738) box17503_15_gram2422 box17503_15_gram2431
private theorem box17503_15_gram2421_checked : box17503_15_gram2421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2407_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2421_run box17503_15_gram2421_left_eq box17503_15_gram2421_right_eq box17503_15_gram2422_checked box17503_15_gram2431_checked

def box17503_15_gram2407 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram2408 box17503_15_gram2421
theorem box17503_15_gram2407_checked : box17503_15_gram2407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2369_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2407_run box17503_15_gram2407_left_eq box17503_15_gram2407_right_eq box17503_15_gram2408_checked box17503_15_gram2421_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
