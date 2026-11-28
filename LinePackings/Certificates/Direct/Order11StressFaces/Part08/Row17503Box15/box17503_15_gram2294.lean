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
private def box17503_15_gram2294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2276_right.bind (run row17503Orientation.signs 3 0x904151a4a041))).map Grid.toRows)
private def box17503_15_gram2294_run0 : Option (Grid 11) := box17503_15_gram2294_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2294_run0_eq : (box17503_15_gram2276_right.bind (run row17503Orientation.signs 3 0x904151a4a041)) = box17503_15_gram2294_run0 := by decide +kernel

private theorem box17503_15_gram2294_run : box17503_15_gram2276_right.bind (run row17503Orientation.signs 3 0x904151a4a041) = box17503_15_gram2294_run0 :=
  box17503_15_gram2294_run0_eq

private def box17503_15_gram2294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2294_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2294_left : Option (Grid 11) := box17503_15_gram2294_leftRows.map Grid.ofRows
private theorem box17503_15_gram2294_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2294_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2294_left := by decide +kernel

private def box17503_15_gram2294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2294_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2294_right : Option (Grid 11) := box17503_15_gram2294_rightRows.map Grid.ofRows
private theorem box17503_15_gram2294_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2294_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2294_right := by decide +kernel

private def box17503_15_gram2295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2294_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram2295_run0 : Option (Grid 11) := box17503_15_gram2295_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2295_run0_eq : (box17503_15_gram2294_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram2295_run0 := by decide +kernel

private theorem box17503_15_gram2295_run : box17503_15_gram2294_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram2295_run0 :=
  box17503_15_gram2295_run0_eq

private def box17503_15_gram2295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2295_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2295_left : Option (Grid 11) := box17503_15_gram2295_leftRows.map Grid.ofRows
private theorem box17503_15_gram2295_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2295_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2295_left := by decide +kernel

private def box17503_15_gram2295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2295_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2295_right : Option (Grid 11) := box17503_15_gram2295_rightRows.map Grid.ofRows
private theorem box17503_15_gram2295_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2295_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2295_right := by decide +kernel

private def box17503_15_gram2296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2295_left.bind (run row17503Orientation.signs 3 0x9381a0818031))).map Grid.toRows)
private def box17503_15_gram2296_run0 : Option (Grid 11) := box17503_15_gram2296_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2296_run0_eq : (box17503_15_gram2295_left.bind (run row17503Orientation.signs 3 0x9381a0818031)) = box17503_15_gram2296_run0 := by decide +kernel

private theorem box17503_15_gram2296_run : box17503_15_gram2295_left.bind (run row17503Orientation.signs 3 0x9381a0818031) = box17503_15_gram2296_run0 :=
  box17503_15_gram2296_run0_eq

private def box17503_15_gram2296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2296_run0 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2296_left : Option (Grid 11) := box17503_15_gram2296_leftRows.map Grid.ofRows
private theorem box17503_15_gram2296_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2296_run0 0 0 1 10 (145841692991968) false = box17503_15_gram2296_left := by decide +kernel

private def box17503_15_gram2296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2296_run0 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2296_right : Option (Grid 11) := box17503_15_gram2296_rightRows.map Grid.ofRows
private theorem box17503_15_gram2296_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2296_run0 0 0 1 10 (145841692991968) true = box17503_15_gram2296_right := by decide +kernel

private def box17503_15_gram2297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2296_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1a981438153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2297_run0 : Option (Grid 11) := box17503_15_gram2297_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2297_run0_eq : (box17503_15_gram2296_left.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1a981438153a851a8918484a1a381a081)) = box17503_15_gram2297_run0 := by decide +kernel

private def box17503_15_gram2297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2297_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1))).map Grid.toRows)
private def box17503_15_gram2297_run8 : Option (Grid 11) := box17503_15_gram2297_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2297_run8_eq : (box17503_15_gram2297_run0.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1)) = box17503_15_gram2297_run8 := by decide +kernel

private def box17503_15_gram2297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2297_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a251))).map Grid.toRows)
private def box17503_15_gram2297_run16 : Option (Grid 11) := box17503_15_gram2297_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2297_run16_eq : (box17503_15_gram2297_run8.bind (run row17503Orientation.signs 8 0xa2512130328582a0a2512130328582a0a251)) = box17503_15_gram2297_run16 := by decide +kernel

private def box17503_15_gram2297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2297_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram2297_run24 : Option (Grid 11) := box17503_15_gram2297_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2297_run24_eq : (box17503_15_gram2297_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram2297_run24 := by decide +kernel

private theorem box17503_15_gram2297_run : box17503_15_gram2296_left.bind (run row17503Orientation.signs 25 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1a981438153a851a8918484a1a381a081) = box17503_15_gram2297_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1a981438153a851a8918484a1a381a081 box17503_15_gram2297_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1 box17503_15_gram2297_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa2512130328582a0a2512130328582a0a251 box17503_15_gram2297_run16_eq (box17503_15_gram2297_run24_eq)))

private def box17503_15_gram2297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2297_run24 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2297_left : Option (Grid 11) := box17503_15_gram2297_leftRows.map Grid.ofRows
private theorem box17503_15_gram2297_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2297_run24 0 0 8 10 (-23055288560168) false = box17503_15_gram2297_left := by decide +kernel

private def box17503_15_gram2297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2297_run24 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2297_right : Option (Grid 11) := box17503_15_gram2297_rightRows.map Grid.ofRows
private theorem box17503_15_gram2297_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2297_run24 0 0 8 10 (-23055288560168) true = box17503_15_gram2297_right := by decide +kernel

private def box17503_15_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2297_left.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a853a851a850a8a285918484a1a38182a0))).map Grid.toRows)
private def box17503_15_gram2298_run0 : Option (Grid 11) := box17503_15_gram2298_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run0_eq : (box17503_15_gram2297_left.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a853a851a850a8a285918484a1a38182a0)) = box17503_15_gram2298_run0 := by decide +kernel

private def box17503_15_gram2298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a8))).map Grid.toRows)
private def box17503_15_gram2298_run8 : Option (Grid 11) := box17503_15_gram2298_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run8_eq : (box17503_15_gram2298_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a8)) = box17503_15_gram2298_run8 := by decide +kernel

private def box17503_15_gram2298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285))).map Grid.toRows)
private def box17503_15_gram2298_run16 : Option (Grid 11) := box17503_15_gram2298_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run16_eq : (box17503_15_gram2298_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285)) = box17503_15_gram2298_run16 := by decide +kernel

private def box17503_15_gram2298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a28592859052))).map Grid.toRows)
private def box17503_15_gram2298_run24 : Option (Grid 11) := box17503_15_gram2298_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run24_eq : (box17503_15_gram2298_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a28592859052)) = box17503_15_gram2298_run24 := by decide +kernel

private def box17503_15_gram2298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a285))).map Grid.toRows)
private def box17503_15_gram2298_run32 : Option (Grid 11) := box17503_15_gram2298_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run32_eq : (box17503_15_gram2298_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a285)) = box17503_15_gram2298_run32 := by decide +kernel

private def box17503_15_gram2298_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a0))).map Grid.toRows)
private def box17503_15_gram2298_run40 : Option (Grid 11) := box17503_15_gram2298_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run40_eq : (box17503_15_gram2298_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a0)) = box17503_15_gram2298_run40 := by decide +kernel

private def box17503_15_gram2298_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run40.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a8))).map Grid.toRows)
private def box17503_15_gram2298_run48 : Option (Grid 11) := box17503_15_gram2298_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run48_eq : (box17503_15_gram2298_run40.bind (run row17503Orientation.signs 8 0x905295a192a1a9419031a980958091802130321093a8)) = box17503_15_gram2298_run48 := by decide +kernel

private def box17503_15_gram2298_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2298_run48.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_15_gram2298_run56 : Option (Grid 11) := box17503_15_gram2298_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2298_run56_eq : (box17503_15_gram2298_run48.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_15_gram2298_run56 := by decide +kernel

private theorem box17503_15_gram2298_run : box17503_15_gram2297_left.bind (run row17503Orientation.signs 59 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a853a851a850a8a285918484a1a38182a0) = box17503_15_gram2298_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a853a851a850a8a285918484a1a38182a0 box17503_15_gram2298_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a8 box17503_15_gram2298_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285 box17503_15_gram2298_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a28592859052 box17503_15_gram2298_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a285 box17503_15_gram2298_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a0 box17503_15_gram2298_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a9419031a980958091802130321093a8 box17503_15_gram2298_run48_eq (box17503_15_gram2298_run56_eq)))))))

def box17503_15_gram2298 : Tree 11 := .close 59 0x905295a192a1a9419031a980958091802130321093a890a8a28591a4219391835092905282a032a0a980a94095a893a892a890a8a28591a4905282a0a980a940a2859285905240519231903182a032a0213093a8a285a943954354a1438182a032a095a893a853a851a850a8a285918484a1a38182a0
private theorem box17503_15_gram2298_checked : box17503_15_gram2298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2297_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2298_run (by decide +kernel)

private def box17503_15_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2297_right.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8a285328587a384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2299_run0 : Option (Grid 11) := box17503_15_gram2299_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run0_eq : (box17503_15_gram2297_right.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8a285328587a384a140a1a381a08182a0)) = box17503_15_gram2299_run0 := by decide +kernel

private def box17503_15_gram2299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run0.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram2299_run8 : Option (Grid 11) := box17503_15_gram2299_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run8_eq : (box17503_15_gram2299_run0.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8)) = box17503_15_gram2299_run8 := by decide +kernel

private def box17503_15_gram2299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run8.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0))).map Grid.toRows)
private def box17503_15_gram2299_run16 : Option (Grid 11) := box17503_15_gram2299_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run16_eq : (box17503_15_gram2299_run8.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0)) = box17503_15_gram2299_run16 := by decide +kernel

private def box17503_15_gram2299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run16.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a83285))).map Grid.toRows)
private def box17503_15_gram2299_run24 : Option (Grid 11) := box17503_15_gram2299_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run24_eq : (box17503_15_gram2299_run16.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a83285)) = box17503_15_gram2299_run24 := by decide +kernel

private def box17503_15_gram2299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run24.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a251))).map Grid.toRows)
private def box17503_15_gram2299_run32 : Option (Grid 11) := box17503_15_gram2299_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run32_eq : (box17503_15_gram2299_run24.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a251)) = box17503_15_gram2299_run32 := by decide +kernel

private def box17503_15_gram2299_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run32.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a0))).map Grid.toRows)
private def box17503_15_gram2299_run40 : Option (Grid 11) := box17503_15_gram2299_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run40_eq : (box17503_15_gram2299_run32.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a0)) = box17503_15_gram2299_run40 := by decide +kernel

private def box17503_15_gram2299_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run40.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296))).map Grid.toRows)
private def box17503_15_gram2299_run48 : Option (Grid 11) := box17503_15_gram2299_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run48_eq : (box17503_15_gram2299_run40.bind (run row17503Orientation.signs 8 0x9084906260519231849021306120321061988694219365926072906292316450324021307296)) = box17503_15_gram2299_run48 := by decide +kernel

private def box17503_15_gram2299_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run48.bind (run row17503Orientation.signs 8 0x90849062605192318490213061203210619886942193))).map Grid.toRows)
private def box17503_15_gram2299_run56 : Option (Grid 11) := box17503_15_gram2299_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run56_eq : (box17503_15_gram2299_run48.bind (run row17503Orientation.signs 8 0x90849062605192318490213061203210619886942193)) = box17503_15_gram2299_run56 := by decide +kernel

private def box17503_15_gram2299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2299_run56.bind (run row17503Orientation.signs 3 0x908490626051))).map Grid.toRows)
private def box17503_15_gram2299_run64 : Option (Grid 11) := box17503_15_gram2299_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2299_run64_eq : (box17503_15_gram2299_run56.bind (run row17503Orientation.signs 3 0x908490626051)) = box17503_15_gram2299_run64 := by decide +kernel

private theorem box17503_15_gram2299_run : box17503_15_gram2297_right.bind (run row17503Orientation.signs 67 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8a285328587a384a140a1a381a08182a0) = box17503_15_gram2299_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8a285328587a384a140a1a381a08182a0 box17503_15_gram2299_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8 box17503_15_gram2299_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0 box17503_15_gram2299_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a83285 box17503_15_gram2299_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a251 box17503_15_gram2299_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a0 box17503_15_gram2299_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x9084906260519231849021306120321061988694219365926072906292316450324021307296 box17503_15_gram2299_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x90849062605192318490213061203210619886942193 box17503_15_gram2299_run56_eq (box17503_15_gram2299_run64_eq))))))))

def box17503_15_gram2299 : Tree 11 := .close 67 0x9084906260519231849021306120321061988694219365926072906292316450324021307296429691849084954360724251923184a032a0645021307296978143816571a25140519231903132a02130612093a8328591849183a94354a1a25184a082a021a0213095a875a893a853a851a870a850a8a285328587a384a140a1a381a08182a0
private theorem box17503_15_gram2299_checked : box17503_15_gram2299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2297_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2299_run (by decide +kernel)

def box17503_15_gram2297 : Tree 11 := .split 25 0xa2512130328582a0a2512130328582a0a2512130328582a0a25121303254425154a1a981438153a851a8918484a1a381a081 8 10 (-23055288560168) box17503_15_gram2298 box17503_15_gram2299
private theorem box17503_15_gram2297_checked : box17503_15_gram2297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2296_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2297_run box17503_15_gram2297_left_eq box17503_15_gram2297_right_eq box17503_15_gram2298_checked box17503_15_gram2299_checked

private def box17503_15_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2296_right.bind (run row17503Orientation.signs 8 0xa25121303254425121303254425121303254425154a1a981438153a851a8918484a1a381a041))).map Grid.toRows)
private def box17503_15_gram2300_run0 : Option (Grid 11) := box17503_15_gram2300_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2300_run0_eq : (box17503_15_gram2296_right.bind (run row17503Orientation.signs 8 0xa25121303254425121303254425121303254425154a1a981438153a851a8918484a1a381a041)) = box17503_15_gram2300_run0 := by decide +kernel

private def box17503_15_gram2300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2300_run0.bind (run row17503Orientation.signs 8 0xa25121303254425121303254425121303254425154a1))).map Grid.toRows)
private def box17503_15_gram2300_run8 : Option (Grid 11) := box17503_15_gram2300_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2300_run8_eq : (box17503_15_gram2300_run0.bind (run row17503Orientation.signs 8 0xa25121303254425121303254425121303254425154a1)) = box17503_15_gram2300_run8 := by decide +kernel

private def box17503_15_gram2300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2300_run8.bind (run row17503Orientation.signs 3 0xa25121303254))).map Grid.toRows)
private def box17503_15_gram2300_run16 : Option (Grid 11) := box17503_15_gram2300_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2300_run16_eq : (box17503_15_gram2300_run8.bind (run row17503Orientation.signs 3 0xa25121303254)) = box17503_15_gram2300_run16 := by decide +kernel

private theorem box17503_15_gram2300_run : box17503_15_gram2296_right.bind (run row17503Orientation.signs 19 0xa25121303254425121303254425121303254425154a1a981438153a851a8918484a1a381a041) = box17503_15_gram2300_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa25121303254425121303254425121303254425154a1a981438153a851a8918484a1a381a041 box17503_15_gram2300_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121303254425121303254425121303254425154a1 box17503_15_gram2300_run8_eq (box17503_15_gram2300_run16_eq))

private def box17503_15_gram2300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2300_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2300_left : Option (Grid 11) := box17503_15_gram2300_leftRows.map Grid.ofRows
private theorem box17503_15_gram2300_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2300_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2300_left := by decide +kernel

private def box17503_15_gram2300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2300_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2300_right : Option (Grid 11) := box17503_15_gram2300_rightRows.map Grid.ofRows
private theorem box17503_15_gram2300_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2300_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2300_right := by decide +kernel

private def box17503_15_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2300_left.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a851a850a8a285918484a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2301_run0 : Option (Grid 11) := box17503_15_gram2301_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2301_run0_eq : (box17503_15_gram2300_left.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a851a850a8a285918484a1a381a08182a0)) = box17503_15_gram2301_run0 := by decide +kernel

private def box17503_15_gram2301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2301_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2301_run8 : Option (Grid 11) := box17503_15_gram2301_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2301_run8_eq : (box17503_15_gram2301_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a8)) = box17503_15_gram2301_run8 := by decide +kernel

private def box17503_15_gram2301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2301_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a9439543))).map Grid.toRows)
private def box17503_15_gram2301_run16 : Option (Grid 11) := box17503_15_gram2301_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2301_run16_eq : (box17503_15_gram2301_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a9439543)) = box17503_15_gram2301_run16 := by decide +kernel

private def box17503_15_gram2301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2301_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051))).map Grid.toRows)
private def box17503_15_gram2301_run24 : Option (Grid 11) := box17503_15_gram2301_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2301_run24_eq : (box17503_15_gram2301_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051)) = box17503_15_gram2301_run24 := by decide +kernel

private def box17503_15_gram2301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2301_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a421939052))).map Grid.toRows)
private def box17503_15_gram2301_run32 : Option (Grid 11) := box17503_15_gram2301_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2301_run32_eq : (box17503_15_gram2301_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a941903195809180213093a890a891a421939052)) = box17503_15_gram2301_run32 := by decide +kernel

private def box17503_15_gram2301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2301_run32.bind (run row17503Orientation.signs 5 0x905295a192a1a9419031))).map Grid.toRows)
private def box17503_15_gram2301_run40 : Option (Grid 11) := box17503_15_gram2301_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2301_run40_eq : (box17503_15_gram2301_run32.bind (run row17503Orientation.signs 5 0x905295a192a1a9419031)) = box17503_15_gram2301_run40 := by decide +kernel

private theorem box17503_15_gram2301_run : box17503_15_gram2300_left.bind (run row17503Orientation.signs 45 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a851a850a8a285918484a1a381a08182a0) = box17503_15_gram2301_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a851a850a8a285918484a1a381a08182a0 box17503_15_gram2301_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a8 box17503_15_gram2301_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a9439543 box17503_15_gram2301_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051 box17503_15_gram2301_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a192a1a941903195809180213093a890a891a421939052 box17503_15_gram2301_run32_eq (box17503_15_gram2301_run40_eq)))))

def box17503_15_gram2301 : Tree 11 := .close 45 0x905295a192a1a941903195809180213093a890a891a42193905232a0a980a940a2859285918390524051923182a032a093a890a8a285a943954354a14381903182a0215095a893a853a851a850a8a285918484a1a381a08182a0
private theorem box17503_15_gram2301_checked : box17503_15_gram2301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2300_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2301_run (by decide +kernel)

private def box17503_15_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2300_right.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a25193a853a851a8a285918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2302_run0 : Option (Grid 11) := box17503_15_gram2302_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2302_run0_eq : (box17503_15_gram2300_right.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a25193a853a851a8a285918484a1a381a081)) = box17503_15_gram2302_run0 := by decide +kernel

private def box17503_15_gram2302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2302_run0.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a251))).map Grid.toRows)
private def box17503_15_gram2302_run8 : Option (Grid 11) := box17503_15_gram2302_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2302_run8_eq : (box17503_15_gram2302_run0.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a251)) = box17503_15_gram2302_run8 := by decide +kernel

private def box17503_15_gram2302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2302_run8.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251))).map Grid.toRows)
private def box17503_15_gram2302_run16 : Option (Grid 11) := box17503_15_gram2302_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2302_run16_eq : (box17503_15_gram2302_run8.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251)) = box17503_15_gram2302_run16 := by decide +kernel

private def box17503_15_gram2302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2302_run16.bind (run row17503Orientation.signs 8 0x934242a1a251a24192314321213032102154429342519231213032102193213032102193213032102193))).map Grid.toRows)
private def box17503_15_gram2302_run24 : Option (Grid 11) := box17503_15_gram2302_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2302_run24_eq : (box17503_15_gram2302_run16.bind (run row17503Orientation.signs 8 0x934242a1a251a24192314321213032102154429342519231213032102193213032102193213032102193)) = box17503_15_gram2302_run24 := by decide +kernel

private def box17503_15_gram2302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2302_run24.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130))).map Grid.toRows)
private def box17503_15_gram2302_run32 : Option (Grid 11) := box17503_15_gram2302_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2302_run32_eq : (box17503_15_gram2302_run24.bind (run row17503Orientation.signs 8 0x934242a1a251a241923143212130321021544293425192312130)) = box17503_15_gram2302_run32 := by decide +kernel

private def box17503_15_gram2302_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2302_run32.bind (run row17503Orientation.signs 5 0x934242a1a251a2419231))).map Grid.toRows)
private def box17503_15_gram2302_run40 : Option (Grid 11) := box17503_15_gram2302_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2302_run40_eq : (box17503_15_gram2302_run32.bind (run row17503Orientation.signs 5 0x934242a1a251a2419231)) = box17503_15_gram2302_run40 := by decide +kernel

private theorem box17503_15_gram2302_run : box17503_15_gram2300_right.bind (run row17503Orientation.signs 45 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a25193a853a851a8a285918484a1a381a081) = box17503_15_gram2302_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a25193a853a851a8a285918484a1a381a081 box17503_15_gram2302_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a251 box17503_15_gram2302_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251 box17503_15_gram2302_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a1a251a24192314321213032102154429342519231213032102193213032102193213032102193 box17503_15_gram2302_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a251a241923143212130321021544293425192312130 box17503_15_gram2302_run32_eq (box17503_15_gram2302_run40_eq)))))

def box17503_15_gram2302 : Tree 11 := .close 45 0x934242a1a251a241923143212130321021544293425192312130321021932130321021932130321021933210219332a02130a28582a032a0a251213032a093a832549183a94354a1a25193a853a851a8a285918484a1a381a081
private theorem box17503_15_gram2302_checked : box17503_15_gram2302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2300_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2302_run (by decide +kernel)

def box17503_15_gram2300 : Tree 11 := .split 19 0xa25121303254425121303254425121303254425154a1a981438153a851a8918484a1a381a041 8 10 (-23055288560168) box17503_15_gram2301 box17503_15_gram2302
private theorem box17503_15_gram2300_checked : box17503_15_gram2300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2296_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2300_run box17503_15_gram2300_left_eq box17503_15_gram2300_right_eq box17503_15_gram2301_checked box17503_15_gram2302_checked

def box17503_15_gram2296 : Tree 11 := .split 3 0x9381a0818031 1 10 (145841692991968) box17503_15_gram2297 box17503_15_gram2300
private theorem box17503_15_gram2296_checked : box17503_15_gram2296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2295_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2296_run box17503_15_gram2296_left_eq box17503_15_gram2296_right_eq box17503_15_gram2297_checked box17503_15_gram2300_checked

private def box17503_15_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2295_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_15_gram2303_run0 : Option (Grid 11) := box17503_15_gram2303_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2303_run0_eq : (box17503_15_gram2295_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_15_gram2303_run0 := by decide +kernel

private theorem box17503_15_gram2303_run : box17503_15_gram2295_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_15_gram2303_run0 :=
  box17503_15_gram2303_run0_eq

private def box17503_15_gram2303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2303_run0 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2303_left : Option (Grid 11) := box17503_15_gram2303_leftRows.map Grid.ofRows
private theorem box17503_15_gram2303_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2303_run0 0 0 1 10 (145841692991968) false = box17503_15_gram2303_left := by decide +kernel

private def box17503_15_gram2303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2303_run0 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2303_right : Option (Grid 11) := box17503_15_gram2303_rightRows.map Grid.ofRows
private theorem box17503_15_gram2303_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2303_run0 0 0 1 10 (145841692991968) true = box17503_15_gram2303_right := by decide +kernel

private def box17503_15_gram2304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2303_left.bind (run row17503Orientation.signs 3 0x9184918384a1))).map Grid.toRows)
private def box17503_15_gram2304_run0 : Option (Grid 11) := box17503_15_gram2304_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2304_run0_eq : (box17503_15_gram2303_left.bind (run row17503Orientation.signs 3 0x9184918384a1)) = box17503_15_gram2304_run0 := by decide +kernel

private theorem box17503_15_gram2304_run : box17503_15_gram2303_left.bind (run row17503Orientation.signs 3 0x9184918384a1) = box17503_15_gram2304_run0 :=
  box17503_15_gram2304_run0_eq

private def box17503_15_gram2304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2304_run0 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2304_left : Option (Grid 11) := box17503_15_gram2304_leftRows.map Grid.ofRows
private theorem box17503_15_gram2304_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2304_run0 0 0 8 10 (-23055288560168) false = box17503_15_gram2304_left := by decide +kernel

private def box17503_15_gram2304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2304_run0 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2304_right : Option (Grid 11) := box17503_15_gram2304_rightRows.map Grid.ofRows
private theorem box17503_15_gram2304_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2304_run0 0 0 8 10 (-23055288560168) true = box17503_15_gram2304_right := by decide +kernel

private def box17503_15_gram2305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2304_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a850a8a28587a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2305_run0 : Option (Grid 11) := box17503_15_gram2305_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2305_run0_eq : (box17503_15_gram2304_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a850a8a28587a384a140a1a381a081a941)) = box17503_15_gram2305_run0 := by decide +kernel

private def box17503_15_gram2305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2305_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a8))).map Grid.toRows)
private def box17503_15_gram2305_run8 : Option (Grid 11) := box17503_15_gram2305_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2305_run8_eq : (box17503_15_gram2305_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a8)) = box17503_15_gram2305_run8 := by decide +kernel

private def box17503_15_gram2305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2305_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a9439543))).map Grid.toRows)
private def box17503_15_gram2305_run16 : Option (Grid 11) := box17503_15_gram2305_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2305_run16_eq : (box17503_15_gram2305_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a9439543)) = box17503_15_gram2305_run16 := by decide +kernel

private def box17503_15_gram2305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2305_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a0))).map Grid.toRows)
private def box17503_15_gram2305_run24 : Option (Grid 11) := box17503_15_gram2305_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2305_run24_eq : (box17503_15_gram2305_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a0)) = box17503_15_gram2305_run24 := by decide +kernel

private def box17503_15_gram2305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2305_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a9809285))).map Grid.toRows)
private def box17503_15_gram2305_run32 : Option (Grid 11) := box17503_15_gram2305_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2305_run32_eq : (box17503_15_gram2305_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a94095a8409891a49062a9809285)) = box17503_15_gram2305_run32 := by decide +kernel

private def box17503_15_gram2305_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2305_run32.bind (run row17503Orientation.signs 4 0x905290a150a1a041))).map Grid.toRows)
private def box17503_15_gram2305_run40 : Option (Grid 11) := box17503_15_gram2305_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2305_run40_eq : (box17503_15_gram2305_run32.bind (run row17503Orientation.signs 4 0x905290a150a1a041)) = box17503_15_gram2305_run40 := by decide +kernel

private theorem box17503_15_gram2305_run : box17503_15_gram2304_left.bind (run row17503Orientation.signs 44 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a850a8a28587a384a140a1a381a081a941) = box17503_15_gram2305_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a850a8a28587a384a140a1a381a081a941 box17503_15_gram2305_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a8 box17503_15_gram2305_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a9439543 box17503_15_gram2305_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a0 box17503_15_gram2305_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905290a150a1a041a980a94095a8409891a49062a9809285 box17503_15_gram2305_run32_eq (box17503_15_gram2305_run40_eq)))))

def box17503_15_gram2305 : Tree 11 := .close 44 0x905290a150a1a041a980a94095a8409891a49062a98092856072906282a07296a2859285607282a07296a285928582a097a890a8a943954354a14381a251215093a853a851a870a850a8a28587a384a140a1a381a081a941
private theorem box17503_15_gram2305_checked : box17503_15_gram2305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2304_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2305_run (by decide +kernel)

private def box17503_15_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2304_right.bind (run row17503Orientation.signs 8 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a853a851a8a285918484a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2306_run0 : Option (Grid 11) := box17503_15_gram2306_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2306_run0_eq : (box17503_15_gram2304_right.bind (run row17503Orientation.signs 8 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a853a851a8a285918484a1a381a081a941)) = box17503_15_gram2306_run0 := by decide +kernel

private def box17503_15_gram2306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2306_run0.bind (run row17503Orientation.signs 8 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a8))).map Grid.toRows)
private def box17503_15_gram2306_run8 : Option (Grid 11) := box17503_15_gram2306_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2306_run8_eq : (box17503_15_gram2306_run0.bind (run row17503Orientation.signs 8 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a8)) = box17503_15_gram2306_run8 := by decide +kernel

private def box17503_15_gram2306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2306_run8.bind (run row17503Orientation.signs 8 0x82a093a8a251a9412130325491834251213093a8))).map Grid.toRows)
private def box17503_15_gram2306_run16 : Option (Grid 11) := box17503_15_gram2306_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2306_run16_eq : (box17503_15_gram2306_run8.bind (run row17503Orientation.signs 8 0x82a093a8a251a9412130325491834251213093a8)) = box17503_15_gram2306_run16 := by decide +kernel

private def box17503_15_gram2306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2306_run16.bind (run row17503Orientation.signs 2 0x82a093a8))).map Grid.toRows)
private def box17503_15_gram2306_run24 : Option (Grid 11) := box17503_15_gram2306_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2306_run24_eq : (box17503_15_gram2306_run16.bind (run row17503Orientation.signs 2 0x82a093a8)) = box17503_15_gram2306_run24 := by decide +kernel

private theorem box17503_15_gram2306_run : box17503_15_gram2304_right.bind (run row17503Orientation.signs 26 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a853a851a8a285918484a1a381a081a941) = box17503_15_gram2306_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a853a851a8a285918484a1a381a081a941 box17503_15_gram2306_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a8 box17503_15_gram2306_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x82a093a8a251a9412130325491834251213093a8 box17503_15_gram2306_run16_eq (box17503_15_gram2306_run24_eq)))

private def box17503_15_gram2306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2306_run24 0 0 1 8 (171259400323337) false).map Grid.toRows)
private def box17503_15_gram2306_left : Option (Grid 11) := box17503_15_gram2306_leftRows.map Grid.ofRows
private theorem box17503_15_gram2306_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2306_run24 0 0 1 8 (171259400323337) false = box17503_15_gram2306_left := by decide +kernel

private def box17503_15_gram2306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2306_run24 0 0 1 8 (171259400323337) true).map Grid.toRows)
private def box17503_15_gram2306_right : Option (Grid 11) := box17503_15_gram2306_rightRows.map Grid.ofRows
private theorem box17503_15_gram2306_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2306_run24 0 0 1 8 (171259400323337) true = box17503_15_gram2306_right := by decide +kernel

private def box17503_15_gram2307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2306_left.bind (run row17503Orientation.signs 8 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a872969285918497a387a3954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2307_run0 : Option (Grid 11) := box17503_15_gram2307_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2307_run0_eq : (box17503_15_gram2306_left.bind (run row17503Orientation.signs 8 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a872969285918497a387a3954384a1a3814381a0818031)) = box17503_15_gram2307_run0 := by decide +kernel

private def box17503_15_gram2307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2307_run0.bind (run row17503Orientation.signs 8 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a8729692859184))).map Grid.toRows)
private def box17503_15_gram2307_run8 : Option (Grid 11) := box17503_15_gram2307_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2307_run8_eq : (box17503_15_gram2307_run0.bind (run row17503Orientation.signs 8 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a8729692859184)) = box17503_15_gram2307_run8 := by decide +kernel

private def box17503_15_gram2307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2307_run8.bind (run row17503Orientation.signs 8 0x4098907660546592976254a140817251923132a02150))).map Grid.toRows)
private def box17503_15_gram2307_run16 : Option (Grid 11) := box17503_15_gram2307_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2307_run16_eq : (box17503_15_gram2307_run8.bind (run row17503Orientation.signs 8 0x4098907660546592976254a140817251923132a02150)) = box17503_15_gram2307_run16 := by decide +kernel

private def box17503_15_gram2307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2307_run16.bind (run row17503Orientation.signs 3 0x409890766054))).map Grid.toRows)
private def box17503_15_gram2307_run24 : Option (Grid 11) := box17503_15_gram2307_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2307_run24_eq : (box17503_15_gram2307_run16.bind (run row17503Orientation.signs 3 0x409890766054)) = box17503_15_gram2307_run24 := by decide +kernel

private theorem box17503_15_gram2307_run : box17503_15_gram2306_left.bind (run row17503Orientation.signs 27 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a872969285918497a387a3954384a1a3814381a0818031) = box17503_15_gram2307_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a872969285918497a387a3954384a1a3814381a0818031 box17503_15_gram2307_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a8729692859184 box17503_15_gram2307_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4098907660546592976254a140817251923132a02150 box17503_15_gram2307_run16_eq (box17503_15_gram2307_run24_eq)))

def box17503_15_gram2307 : Tree 11 := .close 27 0x4098907660546592976254a140817251923132a0215097a875a851a870a850a872969285918497a387a3954384a1a3814381a0818031
private theorem box17503_15_gram2307_checked : box17503_15_gram2307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2306_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2307_run (by decide +kernel)

private def box17503_15_gram2308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2306_right.bind (run row17503Orientation.signs 8 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3a943954384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2308_run0 : Option (Grid 11) := box17503_15_gram2308_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2308_run0_eq : (box17503_15_gram2306_right.bind (run row17503Orientation.signs 8 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3a943954384a140a1a3814381a0818031)) = box17503_15_gram2308_run0 := by decide +kernel

private def box17503_15_gram2308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2308_run0.bind (run row17503Orientation.signs 8 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3))).map Grid.toRows)
private def box17503_15_gram2308_run8 : Option (Grid 11) := box17503_15_gram2308_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2308_run8_eq : (box17503_15_gram2308_run0.bind (run row17503Orientation.signs 8 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3)) = box17503_15_gram2308_run8 := by decide +kernel

private def box17503_15_gram2308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2308_run8.bind (run row17503Orientation.signs 8 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a8))).map Grid.toRows)
private def box17503_15_gram2308_run16 : Option (Grid 11) := box17503_15_gram2308_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2308_run16_eq : (box17503_15_gram2308_run8.bind (run row17503Orientation.signs 8 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a8)) = box17503_15_gram2308_run16 := by decide +kernel

private def box17503_15_gram2308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2308_run16.bind (run row17503Orientation.signs 8 0x5420421040989076215460544293659297629052))).map Grid.toRows)
private def box17503_15_gram2308_run24 : Option (Grid 11) := box17503_15_gram2308_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2308_run24_eq : (box17503_15_gram2308_run16.bind (run row17503Orientation.signs 8 0x5420421040989076215460544293659297629052)) = box17503_15_gram2308_run24 := by decide +kernel

private def box17503_15_gram2308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2308_run24.bind (run row17503Orientation.signs 2 0x54204210))).map Grid.toRows)
private def box17503_15_gram2308_run32 : Option (Grid 11) := box17503_15_gram2308_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2308_run32_eq : (box17503_15_gram2308_run24.bind (run row17503Orientation.signs 2 0x54204210)) = box17503_15_gram2308_run32 := by decide +kernel

private theorem box17503_15_gram2308_run : box17503_15_gram2306_right.bind (run row17503Orientation.signs 34 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3a943954384a140a1a3814381a0818031) = box17503_15_gram2308_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3a943954384a140a1a3814381a0818031 box17503_15_gram2308_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3 box17503_15_gram2308_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a8 box17503_15_gram2308_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5420421040989076215460544293659297629052 box17503_15_gram2308_run24_eq (box17503_15_gram2308_run32_eq))))

def box17503_15_gram2308 : Tree 11 := .close 34 0x542042104098907621546054429365929762905254a17251923132a0215097a875a893a851a870a850a872969285918497a387a3a943954384a140a1a3814381a0818031
private theorem box17503_15_gram2308_checked : box17503_15_gram2308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2306_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2308_run (by decide +kernel)

def box17503_15_gram2306 : Tree 11 := .split 26 0x82a093a8a251a9412130325491834251213093a832544251a941918354a1438195a893a853a851a8a285918484a1a381a081a941 1 8 (171259400323337) box17503_15_gram2307 box17503_15_gram2308
private theorem box17503_15_gram2306_checked : box17503_15_gram2306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2304_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2306_run box17503_15_gram2306_left_eq box17503_15_gram2306_right_eq box17503_15_gram2307_checked box17503_15_gram2308_checked

def box17503_15_gram2304 : Tree 11 := .split 3 0x9184918384a1 8 10 (-23055288560168) box17503_15_gram2305 box17503_15_gram2306
private theorem box17503_15_gram2304_checked : box17503_15_gram2304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2303_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2304_run box17503_15_gram2304_left_eq box17503_15_gram2304_right_eq box17503_15_gram2305_checked box17503_15_gram2306_checked

private def box17503_15_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2303_right.bind (run row17503Orientation.signs 4 0xa9419184918384a1))).map Grid.toRows)
private def box17503_15_gram2309_run0 : Option (Grid 11) := box17503_15_gram2309_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2309_run0_eq : (box17503_15_gram2303_right.bind (run row17503Orientation.signs 4 0xa9419184918384a1)) = box17503_15_gram2309_run0 := by decide +kernel

private theorem box17503_15_gram2309_run : box17503_15_gram2303_right.bind (run row17503Orientation.signs 4 0xa9419184918384a1) = box17503_15_gram2309_run0 :=
  box17503_15_gram2309_run0_eq

private def box17503_15_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2309_run0 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2309_left : Option (Grid 11) := box17503_15_gram2309_leftRows.map Grid.ofRows
private theorem box17503_15_gram2309_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2309_run0 0 0 8 10 (-23055288560168) false = box17503_15_gram2309_left := by decide +kernel

private def box17503_15_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2309_run0 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2309_right : Option (Grid 11) := box17503_15_gram2309_rightRows.map Grid.ofRows
private theorem box17503_15_gram2309_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2309_run0 0 0 8 10 (-23055288560168) true = box17503_15_gram2309_right := by decide +kernel

private def box17503_15_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2309_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081))).map Grid.toRows)
private def box17503_15_gram2310_run0 : Option (Grid 11) := box17503_15_gram2310_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2310_run0_eq : (box17503_15_gram2309_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081)) = box17503_15_gram2310_run0 := by decide +kernel

private def box17503_15_gram2310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2310_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a8))).map Grid.toRows)
private def box17503_15_gram2310_run8 : Option (Grid 11) := box17503_15_gram2310_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2310_run8_eq : (box17503_15_gram2310_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a8)) = box17503_15_gram2310_run8 := by decide +kernel

private def box17503_15_gram2310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2310_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a2859285))).map Grid.toRows)
private def box17503_15_gram2310_run16 : Option (Grid 11) := box17503_15_gram2310_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2310_run16_eq : (box17503_15_gram2310_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a2859285)) = box17503_15_gram2310_run16 := by decide +kernel

private def box17503_15_gram2310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2310_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a8))).map Grid.toRows)
private def box17503_15_gram2310_run24 : Option (Grid 11) := box17503_15_gram2310_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2310_run24_eq : (box17503_15_gram2310_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a1a9419180913095a893a890a8)) = box17503_15_gram2310_run24 := by decide +kernel

private def box17503_15_gram2310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2310_run24.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_15_gram2310_run32 : Option (Grid 11) := box17503_15_gram2310_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2310_run32_eq : (box17503_15_gram2310_run24.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_15_gram2310_run32 := by decide +kernel

private theorem box17503_15_gram2310_run : box17503_15_gram2309_left.bind (run row17503Orientation.signs 34 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081) = box17503_15_gram2310_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081 box17503_15_gram2310_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a8 box17503_15_gram2310_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a2859285 box17503_15_gram2310_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a190a1a9419180913095a893a890a8 box17503_15_gram2310_run24_eq (box17503_15_gram2310_run32_eq))))

def box17503_15_gram2310 : Tree 11 := .close 34 0x905295a192a190a1a9419180913095a893a890a891a49052a9809285905282a0a285928582a0a943954354a14381a251215095a893a853a851a850a8a28584a1a381a081
private theorem box17503_15_gram2310_checked : box17503_15_gram2310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2309_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2310_run (by decide +kernel)

private def box17503_15_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2309_right.bind (run row17503Orientation.signs 8 0x42512130325454a1425151a454a1438195a893a853a851a8a381))).map Grid.toRows)
private def box17503_15_gram2311_run0 : Option (Grid 11) := box17503_15_gram2311_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2311_run0_eq : (box17503_15_gram2309_right.bind (run row17503Orientation.signs 8 0x42512130325454a1425151a454a1438195a893a853a851a8a381)) = box17503_15_gram2311_run0 := by decide +kernel

private def box17503_15_gram2311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2311_run0.bind (run row17503Orientation.signs 5 0x42512130325454a14251))).map Grid.toRows)
private def box17503_15_gram2311_run8 : Option (Grid 11) := box17503_15_gram2311_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2311_run8_eq : (box17503_15_gram2311_run0.bind (run row17503Orientation.signs 5 0x42512130325454a14251)) = box17503_15_gram2311_run8 := by decide +kernel

private theorem box17503_15_gram2311_run : box17503_15_gram2309_right.bind (run row17503Orientation.signs 13 0x42512130325454a1425151a454a1438195a893a853a851a8a381) = box17503_15_gram2311_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x42512130325454a1425151a454a1438195a893a853a851a8a381 box17503_15_gram2311_run0_eq (box17503_15_gram2311_run8_eq)

private def box17503_15_gram2311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2311_run8 0 0 1 8 (171259400323337) false).map Grid.toRows)
private def box17503_15_gram2311_left : Option (Grid 11) := box17503_15_gram2311_leftRows.map Grid.ofRows
private theorem box17503_15_gram2311_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2311_run8 0 0 1 8 (171259400323337) false = box17503_15_gram2311_left := by decide +kernel

private def box17503_15_gram2311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2311_run8 0 0 1 8 (171259400323337) true).map Grid.toRows)
private def box17503_15_gram2311_right : Option (Grid 11) := box17503_15_gram2311_rightRows.map Grid.ofRows
private theorem box17503_15_gram2311_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2311_run8 0 0 1 8 (171259400323337) true = box17503_15_gram2311_right := by decide +kernel

private def box17503_15_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2311_left.bind (run row17503Orientation.signs 8 0x409890524081923132a0a250215050a89184954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2312_run0 : Option (Grid 11) := box17503_15_gram2312_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2312_run0_eq : (box17503_15_gram2311_left.bind (run row17503Orientation.signs 8 0x409890524081923132a0a250215050a89184954384a1a3814381a0818031)) = box17503_15_gram2312_run0 := by decide +kernel

private def box17503_15_gram2312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2312_run0.bind (run row17503Orientation.signs 7 0x409890524081923132a0a2502150))).map Grid.toRows)
private def box17503_15_gram2312_run8 : Option (Grid 11) := box17503_15_gram2312_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2312_run8_eq : (box17503_15_gram2312_run0.bind (run row17503Orientation.signs 7 0x409890524081923132a0a2502150)) = box17503_15_gram2312_run8 := by decide +kernel

private theorem box17503_15_gram2312_run : box17503_15_gram2311_left.bind (run row17503Orientation.signs 15 0x409890524081923132a0a250215050a89184954384a1a3814381a0818031) = box17503_15_gram2312_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x409890524081923132a0a250215050a89184954384a1a3814381a0818031 box17503_15_gram2312_run0_eq (box17503_15_gram2312_run8_eq)

def box17503_15_gram2312 : Tree 11 := .close 15 0x409890524081923132a0a250215050a89184954384a1a3814381a0818031
private theorem box17503_15_gram2312_checked : box17503_15_gram2312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2311_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2312_run (by decide +kernel)

private def box17503_15_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2311_right.bind (run row17503Orientation.signs 8 0x4098905292312150324051a850a891849183954384a140a14381a0818031))).map Grid.toRows)
private def box17503_15_gram2313_run0 : Option (Grid 11) := box17503_15_gram2313_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2313_run0_eq : (box17503_15_gram2311_right.bind (run row17503Orientation.signs 8 0x4098905292312150324051a850a891849183954384a140a14381a0818031)) = box17503_15_gram2313_run0 := by decide +kernel

private def box17503_15_gram2313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2313_run0.bind (run row17503Orientation.signs 7 0x4098905292312150324051a850a8))).map Grid.toRows)
private def box17503_15_gram2313_run8 : Option (Grid 11) := box17503_15_gram2313_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2313_run8_eq : (box17503_15_gram2313_run0.bind (run row17503Orientation.signs 7 0x4098905292312150324051a850a8)) = box17503_15_gram2313_run8 := by decide +kernel

private theorem box17503_15_gram2313_run : box17503_15_gram2311_right.bind (run row17503Orientation.signs 15 0x4098905292312150324051a850a891849183954384a140a14381a0818031) = box17503_15_gram2313_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4098905292312150324051a850a891849183954384a140a14381a0818031 box17503_15_gram2313_run0_eq (box17503_15_gram2313_run8_eq)

def box17503_15_gram2313 : Tree 11 := .close 15 0x4098905292312150324051a850a891849183954384a140a14381a0818031
private theorem box17503_15_gram2313_checked : box17503_15_gram2313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2311_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2313_run (by decide +kernel)

def box17503_15_gram2311 : Tree 11 := .split 13 0x42512130325454a1425151a454a1438195a893a853a851a8a381 1 8 (171259400323337) box17503_15_gram2312 box17503_15_gram2313
private theorem box17503_15_gram2311_checked : box17503_15_gram2311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2309_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2311_run box17503_15_gram2311_left_eq box17503_15_gram2311_right_eq box17503_15_gram2312_checked box17503_15_gram2313_checked

def box17503_15_gram2309 : Tree 11 := .split 4 0xa9419184918384a1 8 10 (-23055288560168) box17503_15_gram2310 box17503_15_gram2311
private theorem box17503_15_gram2309_checked : box17503_15_gram2309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2303_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2309_run box17503_15_gram2309_left_eq box17503_15_gram2309_right_eq box17503_15_gram2310_checked box17503_15_gram2311_checked

def box17503_15_gram2303 : Tree 11 := .split 2 0x93818031 1 10 (145841692991968) box17503_15_gram2304 box17503_15_gram2309
private theorem box17503_15_gram2303_checked : box17503_15_gram2303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2295_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2303_run box17503_15_gram2303_left_eq box17503_15_gram2303_right_eq box17503_15_gram2304_checked box17503_15_gram2309_checked

def box17503_15_gram2295 : Tree 11 := .split 1 0xa285 1 8 (165292165390749) box17503_15_gram2296 box17503_15_gram2303
private theorem box17503_15_gram2295_checked : box17503_15_gram2295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2294_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2295_run box17503_15_gram2295_left_eq box17503_15_gram2295_right_eq box17503_15_gram2296_checked box17503_15_gram2303_checked

private def box17503_15_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2294_right.bind (run row17503Orientation.signs 6 0x54a153a851a8a28584a1a381))).map Grid.toRows)
private def box17503_15_gram2314_run0 : Option (Grid 11) := box17503_15_gram2314_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2314_run0_eq : (box17503_15_gram2294_right.bind (run row17503Orientation.signs 6 0x54a153a851a8a28584a1a381)) = box17503_15_gram2314_run0 := by decide +kernel

private theorem box17503_15_gram2314_run : box17503_15_gram2294_right.bind (run row17503Orientation.signs 6 0x54a153a851a8a28584a1a381) = box17503_15_gram2314_run0 :=
  box17503_15_gram2314_run0_eq

private def box17503_15_gram2314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2314_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2314_left : Option (Grid 11) := box17503_15_gram2314_leftRows.map Grid.ofRows
private theorem box17503_15_gram2314_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2314_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2314_left := by decide +kernel

private def box17503_15_gram2314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2314_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2314_right : Option (Grid 11) := box17503_15_gram2314_rightRows.map Grid.ofRows
private theorem box17503_15_gram2314_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2314_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2314_right := by decide +kernel

private def box17503_15_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2314_left.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3918384a1a3819381a0814081a2518031))).map Grid.toRows)
private def box17503_15_gram2315_run0 : Option (Grid 11) := box17503_15_gram2315_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run0_eq : (box17503_15_gram2314_left.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3918384a1a3819381a0814081a2518031)) = box17503_15_gram2315_run0 := by decide +kernel

private def box17503_15_gram2315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run0.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3))).map Grid.toRows)
private def box17503_15_gram2315_run8 : Option (Grid 11) := box17503_15_gram2315_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run8_eq : (box17503_15_gram2315_run0.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3)) = box17503_15_gram2315_run8 := by decide +kernel

private def box17503_15_gram2315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run8.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0))).map Grid.toRows)
private def box17503_15_gram2315_run16 : Option (Grid 11) := box17503_15_gram2315_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run16_eq : (box17503_15_gram2315_run8.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0)) = box17503_15_gram2315_run16 := by decide +kernel

private def box17503_15_gram2315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run16.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a021306120))).map Grid.toRows)
private def box17503_15_gram2315_run24 : Option (Grid 11) := box17503_15_gram2315_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run24_eq : (box17503_15_gram2315_run16.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a021306120)) = box17503_15_gram2315_run24 := by decide +kernel

private def box17503_15_gram2315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run24.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a59184))).map Grid.toRows)
private def box17503_15_gram2315_run32 : Option (Grid 11) := box17503_15_gram2315_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run32_eq : (box17503_15_gram2315_run24.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a59184)) = box17503_15_gram2315_run32 := by decide +kernel

private def box17503_15_gram2315_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run32.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a9419231))).map Grid.toRows)
private def box17503_15_gram2315_run40 : Option (Grid 11) := box17503_15_gram2315_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run40_eq : (box17503_15_gram2315_run32.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a9419231)) = box17503_15_gram2315_run40 := by decide +kernel

private def box17503_15_gram2315_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run40.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296))).map Grid.toRows)
private def box17503_15_gram2315_run48 : Option (Grid 11) := box17503_15_gram2315_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run48_eq : (box17503_15_gram2315_run40.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296)) = box17503_15_gram2315_run48 := by decide +kernel

private def box17503_15_gram2315_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run48.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231))).map Grid.toRows)
private def box17503_15_gram2315_run56 : Option (Grid 11) := box17503_15_gram2315_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run56_eq : (box17503_15_gram2315_run48.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231)) = box17503_15_gram2315_run56 := by decide +kernel

private def box17503_15_gram2315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run56.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a0))).map Grid.toRows)
private def box17503_15_gram2315_run64 : Option (Grid 11) := box17503_15_gram2315_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run64_eq : (box17503_15_gram2315_run56.bind (run row17503Orientation.signs 8 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a0)) = box17503_15_gram2315_run64 := by decide +kernel

private def box17503_15_gram2315_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run64.bind (run row17503Orientation.signs 8 0x2130324042964251403154a06450213043816571))).map Grid.toRows)
private def box17503_15_gram2315_run72 : Option (Grid 11) := box17503_15_gram2315_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run72_eq : (box17503_15_gram2315_run64.bind (run row17503Orientation.signs 8 0x2130324042964251403154a06450213043816571)) = box17503_15_gram2315_run72 := by decide +kernel

private def box17503_15_gram2315_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_run72.bind (run row17503Orientation.signs 2 0x21303240))).map Grid.toRows)
private def box17503_15_gram2315_run80 : Option (Grid 11) := box17503_15_gram2315_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2315_run80_eq : (box17503_15_gram2315_run72.bind (run row17503Orientation.signs 2 0x21303240)) = box17503_15_gram2315_run80 := by decide +kernel

private theorem box17503_15_gram2315_run : box17503_15_gram2314_left.bind (run row17503Orientation.signs 82 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3918384a1a3819381a0814081a2518031) = box17503_15_gram2315_run80 :=
  run_from_eq row17503Orientation.signs 8 74 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3918384a1a3819381a0814081a2518031 box17503_15_gram2315_run0_eq (run_from_eq row17503Orientation.signs 8 66 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3 box17503_15_gram2315_run8_eq (run_from_eq row17503Orientation.signs 8 58 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0 box17503_15_gram2315_run16_eq (run_from_eq row17503Orientation.signs 8 50 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a021306120 box17503_15_gram2315_run24_eq (run_from_eq row17503Orientation.signs 8 42 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a59184 box17503_15_gram2315_run32_eq (run_from_eq row17503Orientation.signs 8 34 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a9419231 box17503_15_gram2315_run40_eq (run_from_eq row17503Orientation.signs 8 26 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296 box17503_15_gram2315_run48_eq (run_from_eq row17503Orientation.signs 8 18 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231 box17503_15_gram2315_run56_eq (run_from_eq row17503Orientation.signs 8 10 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a0 box17503_15_gram2315_run64_eq (run_from_eq row17503Orientation.signs 8 2 0x2130324042964251403154a06450213043816571 box17503_15_gram2315_run72_eq (box17503_15_gram2315_run80_eq))))))))))

private def box17503_15_gram2315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2315_run80 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2315_left : Option (Grid 11) := box17503_15_gram2315_leftRows.map Grid.ofRows
private theorem box17503_15_gram2315_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2315_run80 0 0 1 10 (145841692991968) false = box17503_15_gram2315_left := by decide +kernel

private def box17503_15_gram2315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2315_run80 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2315_right : Option (Grid 11) := box17503_15_gram2315_rightRows.map Grid.ofRows
private theorem box17503_15_gram2315_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2315_run80 0 0 1 10 (145841692991968) true = box17503_15_gram2315_right := by decide +kernel

private def box17503_15_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_left.bind (run row17503Orientation.signs 8 0x4310409890624381923132a06054605284a154a140a1a0816571a2516120))).map Grid.toRows)
private def box17503_15_gram2316_run0 : Option (Grid 11) := box17503_15_gram2316_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2316_run0_eq : (box17503_15_gram2315_left.bind (run row17503Orientation.signs 8 0x4310409890624381923132a06054605284a154a140a1a0816571a2516120)) = box17503_15_gram2316_run0 := by decide +kernel

private def box17503_15_gram2316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2316_run0.bind (run row17503Orientation.signs 7 0x4310409890624381923132a06054))).map Grid.toRows)
private def box17503_15_gram2316_run8 : Option (Grid 11) := box17503_15_gram2316_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2316_run8_eq : (box17503_15_gram2316_run0.bind (run row17503Orientation.signs 7 0x4310409890624381923132a06054)) = box17503_15_gram2316_run8 := by decide +kernel

private theorem box17503_15_gram2316_run : box17503_15_gram2315_left.bind (run row17503Orientation.signs 15 0x4310409890624381923132a06054605284a154a140a1a0816571a2516120) = box17503_15_gram2316_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4310409890624381923132a06054605284a154a140a1a0816571a2516120 box17503_15_gram2316_run0_eq (box17503_15_gram2316_run8_eq)

def box17503_15_gram2316 : Tree 11 := .close 15 0x4310409890624381923132a06054605284a154a140a1a0816571a2516120
private theorem box17503_15_gram2316_checked : box17503_15_gram2316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2315_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2316_run (by decide +kernel)

private def box17503_15_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2315_right.bind (run row17503Orientation.signs 8 0x809490624051923190313240605454a16571425151a851a4))).map Grid.toRows)
private def box17503_15_gram2317_run0 : Option (Grid 11) := box17503_15_gram2317_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2317_run0_eq : (box17503_15_gram2315_right.bind (run row17503Orientation.signs 8 0x809490624051923190313240605454a16571425151a851a4)) = box17503_15_gram2317_run0 := by decide +kernel

private def box17503_15_gram2317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2317_run0.bind (run row17503Orientation.signs 4 0x8094906240519231))).map Grid.toRows)
private def box17503_15_gram2317_run8 : Option (Grid 11) := box17503_15_gram2317_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2317_run8_eq : (box17503_15_gram2317_run0.bind (run row17503Orientation.signs 4 0x8094906240519231)) = box17503_15_gram2317_run8 := by decide +kernel

private theorem box17503_15_gram2317_run : box17503_15_gram2315_right.bind (run row17503Orientation.signs 12 0x809490624051923190313240605454a16571425151a851a4) = box17503_15_gram2317_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490624051923190313240605454a16571425151a851a4 box17503_15_gram2317_run0_eq (box17503_15_gram2317_run8_eq)

def box17503_15_gram2317 : Tree 11 := .close 12 0x809490624051923190313240605454a16571425151a851a4
private theorem box17503_15_gram2317_checked : box17503_15_gram2317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2315_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2317_run (by decide +kernel)

def box17503_15_gram2315 : Tree 11 := .split 82 0x2130324042964251403154a0645021304381657132406120429642519231403184a054a021306450324042964381657142519231403184a054a064503240612093a84296918491834381408165714251a941923184a054a064502130612093a832a5918440816571a251a94184a054a02130612032a59184918393814081a25184a021a0213075a853a851a850a832a5918487a3918384a1a3819381a0814081a2518031 1 10 (145841692991968) box17503_15_gram2316 box17503_15_gram2317
private theorem box17503_15_gram2315_checked : box17503_15_gram2315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2314_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2315_run box17503_15_gram2315_left_eq box17503_15_gram2315_right_eq box17503_15_gram2316_checked box17503_15_gram2317_checked

private def box17503_15_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2314_right.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184325487a384a1a3814381a08142518031))).map Grid.toRows)
private def box17503_15_gram2318_run0 : Option (Grid 11) := box17503_15_gram2318_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run0_eq : (box17503_15_gram2314_right.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184325487a384a1a3814381a08142518031)) = box17503_15_gram2318_run0 := by decide +kernel

private def box17503_15_gram2318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run0.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184))).map Grid.toRows)
private def box17503_15_gram2318_run8 : Option (Grid 11) := box17503_15_gram2318_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run8_eq : (box17503_15_gram2318_run0.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184)) = box17503_15_gram2318_run8 := by decide +kernel

private def box17503_15_gram2318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run8.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a19381))).map Grid.toRows)
private def box17503_15_gram2318_run16 : Option (Grid 11) := box17503_15_gram2318_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run16_eq : (box17503_15_gram2318_run8.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a19381)) = box17503_15_gram2318_run16 := by decide +kernel

private def box17503_15_gram2318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run16.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a94121306120))).map Grid.toRows)
private def box17503_15_gram2318_run24 : Option (Grid 11) := box17503_15_gram2318_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run24_eq : (box17503_15_gram2318_run16.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a94121306120)) = box17503_15_gram2318_run24 := by decide +kernel

private def box17503_15_gram2318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run24.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a980645032402130612042966054906265714251923164503240213061204296605465714251923132402130612042964251923164503240213042966571425192316450324021306120429632546054657142519231645021306120))).map Grid.toRows)
private def box17503_15_gram2318_run32 : Option (Grid 11) := box17503_15_gram2318_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run32_eq : (box17503_15_gram2318_run24.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a980645032402130612042966054906265714251923164503240213061204296605465714251923132402130612042964251923164503240213042966571425192316450324021306120429632546054657142519231645021306120)) = box17503_15_gram2318_run32 := by decide +kernel

private def box17503_15_gram2318_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run32.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a9806450324021306120429660549062657142519231645032402130612042966054657142519231324021306120429642519231645032402130429665714251923164503240213061204296))).map Grid.toRows)
private def box17503_15_gram2318_run40 : Option (Grid 11) := box17503_15_gram2318_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run40_eq : (box17503_15_gram2318_run32.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a9806450324021306120429660549062657142519231645032402130612042966054657142519231324021306120429642519231645032402130429665714251923164503240213061204296)) = box17503_15_gram2318_run40 := by decide +kernel

private def box17503_15_gram2318_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run40.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296))).map Grid.toRows)
private def box17503_15_gram2318_run48 : Option (Grid 11) := box17503_15_gram2318_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run48_eq : (box17503_15_gram2318_run40.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296)) = box17503_15_gram2318_run48 := by decide +kernel

private def box17503_15_gram2318_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run48.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a980645032402130612042966054906265714251923164503240213061204296605465714251923132402130))).map Grid.toRows)
private def box17503_15_gram2318_run56 : Option (Grid 11) := box17503_15_gram2318_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run56_eq : (box17503_15_gram2318_run48.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a980645032402130612042966054906265714251923164503240213061204296605465714251923132402130)) = box17503_15_gram2318_run56 := by decide +kernel

private def box17503_15_gram2318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run56.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a9806450324021306120429660549062657142519231645032402130))).map Grid.toRows)
private def box17503_15_gram2318_run64 : Option (Grid 11) := box17503_15_gram2318_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run64_eq : (box17503_15_gram2318_run56.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a9806450324021306120429660549062657142519231645032402130)) = box17503_15_gram2318_run64 := by decide +kernel

private def box17503_15_gram2318_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run64.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296))).map Grid.toRows)
private def box17503_15_gram2318_run72 : Option (Grid 11) := box17503_15_gram2318_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run72_eq : (box17503_15_gram2318_run64.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296)) = box17503_15_gram2318_run72 := by decide +kernel

private def box17503_15_gram2318_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run72.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a4605490626571))).map Grid.toRows)
private def box17503_15_gram2318_run80 : Option (Grid 11) := box17503_15_gram2318_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run80_eq : (box17503_15_gram2318_run72.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a4605490626571)) = box17503_15_gram2318_run80 := by decide +kernel

private def box17503_15_gram2318_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run80.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450))).map Grid.toRows)
private def box17503_15_gram2318_run88 : Option (Grid 11) := box17503_15_gram2318_run88Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run88_eq : (box17503_15_gram2318_run80.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450)) = box17503_15_gram2318_run88 := by decide +kernel

private def box17503_15_gram2318_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run88.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4))).map Grid.toRows)
private def box17503_15_gram2318_run96 : Option (Grid 11) := box17503_15_gram2318_run96Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run96_eq : (box17503_15_gram2318_run88.bind (run row17503Orientation.signs 8 0x90a8409891a49062a94192319031a98032402130429691a4)) = box17503_15_gram2318_run96 := by decide +kernel

private def box17503_15_gram2318_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_run96.bind (run row17503Orientation.signs 4 0x90a8409891a49062))).map Grid.toRows)
private def box17503_15_gram2318_run104 : Option (Grid 11) := box17503_15_gram2318_run104Rows.map Grid.ofRows
private theorem box17503_15_gram2318_run104_eq : (box17503_15_gram2318_run96.bind (run row17503Orientation.signs 4 0x90a8409891a49062)) = box17503_15_gram2318_run104 := by decide +kernel

private theorem box17503_15_gram2318_run : box17503_15_gram2314_right.bind (run row17503Orientation.signs 108 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184325487a384a1a3814381a08142518031) = box17503_15_gram2318_run104 :=
  run_from_eq row17503Orientation.signs 8 100 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184325487a384a1a3814381a08142518031 box17503_15_gram2318_run0_eq (run_from_eq row17503Orientation.signs 8 92 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184 box17503_15_gram2318_run8_eq (run_from_eq row17503Orientation.signs 8 84 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a19381 box17503_15_gram2318_run16_eq (run_from_eq row17503Orientation.signs 8 76 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a94121306120 box17503_15_gram2318_run24_eq (run_from_eq row17503Orientation.signs 8 68 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a980645032402130612042966054906265714251923164503240213061204296605465714251923132402130612042964251923164503240213042966571425192316450324021306120429632546054657142519231645021306120 box17503_15_gram2318_run32_eq (run_from_eq row17503Orientation.signs 8 60 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a9806450324021306120429660549062657142519231645032402130612042966054657142519231324021306120429642519231645032402130429665714251923164503240213061204296 box17503_15_gram2318_run40_eq (run_from_eq row17503Orientation.signs 8 52 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296 box17503_15_gram2318_run48_eq (run_from_eq row17503Orientation.signs 8 44 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a980645032402130612042966054906265714251923164503240213061204296605465714251923132402130 box17503_15_gram2318_run56_eq (run_from_eq row17503Orientation.signs 8 36 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a9806450324021306120429660549062657142519231645032402130 box17503_15_gram2318_run64_eq (run_from_eq row17503Orientation.signs 8 28 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296 box17503_15_gram2318_run72_eq (run_from_eq row17503Orientation.signs 8 20 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a4605490626571 box17503_15_gram2318_run80_eq (run_from_eq row17503Orientation.signs 8 12 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450 box17503_15_gram2318_run88_eq (run_from_eq row17503Orientation.signs 8 4 0x90a8409891a49062a94192319031a98032402130429691a4 box17503_15_gram2318_run96_eq (box17503_15_gram2318_run104_eq)))))))))))))

private def box17503_15_gram2318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2318_run104 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram2318_left : Option (Grid 11) := box17503_15_gram2318_leftRows.map Grid.ofRows
private theorem box17503_15_gram2318_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2318_run104 0 0 1 10 (145841692991968) false = box17503_15_gram2318_left := by decide +kernel

private def box17503_15_gram2318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2318_run104 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram2318_right : Option (Grid 11) := box17503_15_gram2318_rightRows.map Grid.ofRows
private theorem box17503_15_gram2318_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2318_run104 0 0 1 10 (145841692991968) true = box17503_15_gram2318_right := by decide +kernel

private def box17503_15_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_left.bind (run row17503Orientation.signs 5 0xa091a941a041a9809180))).map Grid.toRows)
private def box17503_15_gram2319_run0 : Option (Grid 11) := box17503_15_gram2319_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2319_run0_eq : (box17503_15_gram2318_left.bind (run row17503Orientation.signs 5 0xa091a941a041a9809180)) = box17503_15_gram2319_run0 := by decide +kernel

private theorem box17503_15_gram2319_run : box17503_15_gram2318_left.bind (run row17503Orientation.signs 5 0xa091a941a041a9809180) = box17503_15_gram2319_run0 :=
  box17503_15_gram2319_run0_eq

def box17503_15_gram2319 : Tree 11 := .close 5 0xa091a941a041a9809180
private theorem box17503_15_gram2319_checked : box17503_15_gram2319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2318_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2319_run (by decide +kernel)

private def box17503_15_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2318_right.bind (run row17503Orientation.signs 3 0xa941a9809180))).map Grid.toRows)
private def box17503_15_gram2320_run0 : Option (Grid 11) := box17503_15_gram2320_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2320_run0_eq : (box17503_15_gram2318_right.bind (run row17503Orientation.signs 3 0xa941a9809180)) = box17503_15_gram2320_run0 := by decide +kernel

private theorem box17503_15_gram2320_run : box17503_15_gram2318_right.bind (run row17503Orientation.signs 3 0xa941a9809180) = box17503_15_gram2320_run0 :=
  box17503_15_gram2320_run0_eq

def box17503_15_gram2320 : Tree 11 := .close 3 0xa941a9809180
private theorem box17503_15_gram2320_checked : box17503_15_gram2320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2318_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2320_run (by decide +kernel)

def box17503_15_gram2318 : Tree 11 := .split 108 0x90a8409891a49062a94192319031a98032402130429691a4605491839062657142519231a9806450324021306120429691a460549062657142519231a98064503240213061204296605490626571425192316450324021306120429660546571425192313240213061204296425192316450324021304296657142519231645032402130612042963254605465714251923164502130612093a83254605465714251a941213061203254918342514051213032a554a193814381a251213075a853a851a850a89184325487a384a1a3814381a08142518031 1 10 (145841692991968) box17503_15_gram2319 box17503_15_gram2320
private theorem box17503_15_gram2318_checked : box17503_15_gram2318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2314_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2318_run box17503_15_gram2318_left_eq box17503_15_gram2318_right_eq box17503_15_gram2319_checked box17503_15_gram2320_checked

def box17503_15_gram2314 : Tree 11 := .split 6 0x54a153a851a8a28584a1a381 1 8 (165292165390749) box17503_15_gram2315 box17503_15_gram2318
private theorem box17503_15_gram2314_checked : box17503_15_gram2314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2294_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2314_run box17503_15_gram2314_left_eq box17503_15_gram2314_right_eq box17503_15_gram2315_checked box17503_15_gram2318_checked

def box17503_15_gram2294 : Tree 11 := .split 3 0x904151a4a041 8 10 (-16915968338578) box17503_15_gram2295 box17503_15_gram2314
theorem box17503_15_gram2294_checked : box17503_15_gram2294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2276_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2294_run box17503_15_gram2294_left_eq box17503_15_gram2294_right_eq box17503_15_gram2295_checked box17503_15_gram2314_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
