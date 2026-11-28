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
private theorem box17503_9_gram1586_run : box17503_9_gram1585_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1585_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1585_left

private def box17503_9_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1585_left 0 0 8 10 (-22478031068009) false).map Grid.toRows)
private def box17503_9_gram1586_left : Option (Grid 11) := box17503_9_gram1586_leftRows.map Grid.ofRows
private theorem box17503_9_gram1586_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1585_left 0 0 8 10 (-22478031068009) false = box17503_9_gram1586_left := by decide +kernel

private def box17503_9_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1585_left 0 0 8 10 (-22478031068009) true).map Grid.toRows)
private def box17503_9_gram1586_right : Option (Grid 11) := box17503_9_gram1586_rightRows.map Grid.ofRows
private theorem box17503_9_gram1586_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1585_left 0 0 8 10 (-22478031068009) true = box17503_9_gram1586_right := by decide +kernel

private theorem box17503_9_gram1587_run : box17503_9_gram1586_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1586_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1586_left

private def box17503_9_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1586_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1587_left : Option (Grid 11) := box17503_9_gram1587_leftRows.map Grid.ofRows
private theorem box17503_9_gram1587_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1586_left 0 0 1 8 (125347651575098) false = box17503_9_gram1587_left := by decide +kernel

private def box17503_9_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1586_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1587_right : Option (Grid 11) := box17503_9_gram1587_rightRows.map Grid.ofRows
private theorem box17503_9_gram1587_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1586_left 0 0 1 8 (125347651575098) true = box17503_9_gram1587_right := by decide +kernel

private def box17503_9_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1587_left.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a2859184438184a082a0a25050a890a440a1a0818031))).map Grid.toRows)
private def box17503_9_gram1588_run0 : Option (Grid 11) := box17503_9_gram1588_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1588_run0_eq : (box17503_9_gram1587_left.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a2859184438184a082a0a25050a890a440a1a0818031)) = box17503_9_gram1588_run0 := by decide +kernel

private def box17503_9_gram1588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1588_run0.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a28591844381))).map Grid.toRows)
private def box17503_9_gram1588_run8 : Option (Grid 11) := box17503_9_gram1588_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1588_run8_eq : (box17503_9_gram1588_run0.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a28591844381)) = box17503_9_gram1588_run8 := by decide +kernel

private def box17503_9_gram1588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1588_run8.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a285))).map Grid.toRows)
private def box17503_9_gram1588_run16 : Option (Grid 11) := box17503_9_gram1588_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1588_run16_eq : (box17503_9_gram1588_run8.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a285)) = box17503_9_gram1588_run16 := by decide +kernel

private def box17503_9_gram1588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1588_run16.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a0))).map Grid.toRows)
private def box17503_9_gram1588_run24 : Option (Grid 11) := box17503_9_gram1588_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1588_run24_eq : (box17503_9_gram1588_run16.bind (run row17503Orientation.signs 8 0x80949062603292314031324021304310429882a042a032404298a2859231403182a0)) = box17503_9_gram1588_run24 := by decide +kernel

private def box17503_9_gram1588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1588_run24.bind (run row17503Orientation.signs 8 0x809490626032923140313240213043104298))).map Grid.toRows)
private def box17503_9_gram1588_run32 : Option (Grid 11) := box17503_9_gram1588_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1588_run32_eq : (box17503_9_gram1588_run24.bind (run row17503Orientation.signs 8 0x809490626032923140313240213043104298)) = box17503_9_gram1588_run32 := by decide +kernel

private def box17503_9_gram1588_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1588_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1588_run40 : Option (Grid 11) := box17503_9_gram1588_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1588_run40_eq : (box17503_9_gram1588_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1588_run40 := by decide +kernel

private theorem box17503_9_gram1588_run : box17503_9_gram1587_left.bind (run row17503Orientation.signs 41 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a2859184438184a082a0a25050a890a440a1a0818031) = box17503_9_gram1588_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a2859184438184a082a0a25050a890a440a1a0818031 box17503_9_gram1588_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a28591844381 box17503_9_gram1588_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a285 box17503_9_gram1588_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x80949062603292314031324021304310429882a042a032404298a2859231403182a0 box17503_9_gram1588_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490626032923140313240213043104298 box17503_9_gram1588_run32_eq (box17503_9_gram1588_run40_eq)))))

def box17503_9_gram1588 : Tree 11 := .close 41 0x80949062603292314031324021304310429882a042a032404298a2859231403182a042a032a04310a285403182a04310a2859381a341403182a04310a2859184438184a082a0a25050a890a440a1a0818031
private theorem box17503_9_gram1588_checked : box17503_9_gram1588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1587_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1588_run (by decide +kernel)

private def box17503_9_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1587_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_9_gram1589_run0 : Option (Grid 11) := box17503_9_gram1589_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1589_run0_eq : (box17503_9_gram1587_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_9_gram1589_run0 := by decide +kernel

private theorem box17503_9_gram1589_run : box17503_9_gram1587_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_9_gram1589_run0 :=
  box17503_9_gram1589_run0_eq

private def box17503_9_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1589_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1589_left : Option (Grid 11) := box17503_9_gram1589_leftRows.map Grid.ofRows
private theorem box17503_9_gram1589_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1589_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1589_left := by decide +kernel

private def box17503_9_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1589_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1589_right : Option (Grid 11) := box17503_9_gram1589_rightRows.map Grid.ofRows
private theorem box17503_9_gram1589_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1589_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1589_right := by decide +kernel

private def box17503_9_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1589_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381a251904151a851a4918484a140a1a081))).map Grid.toRows)
private def box17503_9_gram1590_run0 : Option (Grid 11) := box17503_9_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1590_run0_eq : (box17503_9_gram1589_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381a251904151a851a4918484a140a1a081)) = box17503_9_gram1590_run0 := by decide +kernel

private def box17503_9_gram1590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1590_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381))).map Grid.toRows)
private def box17503_9_gram1590_run8 : Option (Grid 11) := box17503_9_gram1590_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1590_run8_eq : (box17503_9_gram1590_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381)) = box17503_9_gram1590_run8 := by decide +kernel

private def box17503_9_gram1590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1590_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1590_run16 : Option (Grid 11) := box17503_9_gram1590_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1590_run16_eq : (box17503_9_gram1590_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_9_gram1590_run16 := by decide +kernel

private def box17503_9_gram1590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1590_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_9_gram1590_run24 : Option (Grid 11) := box17503_9_gram1590_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1590_run24_eq : (box17503_9_gram1590_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_9_gram1590_run24 := by decide +kernel

private theorem box17503_9_gram1590_run : box17503_9_gram1589_left.bind (run row17503Orientation.signs 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381a251904151a851a4918484a140a1a081) = box17503_9_gram1590_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381a251904151a851a4918484a140a1a081 box17503_9_gram1590_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381 box17503_9_gram1590_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_9_gram1590_run16_eq (box17503_9_gram1590_run24_eq)))

private def box17503_9_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1590_run24 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1590_left : Option (Grid 11) := box17503_9_gram1590_leftRows.map Grid.ofRows
private theorem box17503_9_gram1590_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1590_run24 0 0 8 10 (-35052199176745) false = box17503_9_gram1590_left := by decide +kernel

private def box17503_9_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1590_run24 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1590_right : Option (Grid 11) := box17503_9_gram1590_rightRows.map Grid.ofRows
private theorem box17503_9_gram1590_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1590_run24 0 0 8 10 (-35052199176745) true = box17503_9_gram1590_right := by decide +kernel

private def box17503_9_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1590_left.bind (run row17503Orientation.signs 7 0xa28554a182a053a851a8a285a381))).map Grid.toRows)
private def box17503_9_gram1591_run0 : Option (Grid 11) := box17503_9_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1591_run0_eq : (box17503_9_gram1590_left.bind (run row17503Orientation.signs 7 0xa28554a182a053a851a8a285a381)) = box17503_9_gram1591_run0 := by decide +kernel

private theorem box17503_9_gram1591_run : box17503_9_gram1590_left.bind (run row17503Orientation.signs 7 0xa28554a182a053a851a8a285a381) = box17503_9_gram1591_run0 :=
  box17503_9_gram1591_run0_eq

private def box17503_9_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1591_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1591_left : Option (Grid 11) := box17503_9_gram1591_leftRows.map Grid.ofRows
private theorem box17503_9_gram1591_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1591_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1591_left := by decide +kernel

private def box17503_9_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1591_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1591_right : Option (Grid 11) := box17503_9_gram1591_rightRows.map Grid.ofRows
private theorem box17503_9_gram1591_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1591_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1591_right := by decide +kernel

private def box17503_9_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1591_left.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1592_run0 : Option (Grid 11) := box17503_9_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1592_run0_eq : (box17503_9_gram1591_left.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184954384a140a1a38193814381a0818031)) = box17503_9_gram1592_run0 := by decide +kernel

private def box17503_9_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1592_run0.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184))).map Grid.toRows)
private def box17503_9_gram1592_run8 : Option (Grid 11) := box17503_9_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1592_run8_eq : (box17503_9_gram1592_run0.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184)) = box17503_9_gram1592_run8 := by decide +kernel

private def box17503_9_gram1592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1592_run8.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a0))).map Grid.toRows)
private def box17503_9_gram1592_run16 : Option (Grid 11) := box17503_9_gram1592_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1592_run16_eq : (box17503_9_gram1592_run8.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a0)) = box17503_9_gram1592_run16 := by decide +kernel

private def box17503_9_gram1592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1592_run16.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982))).map Grid.toRows)
private def box17503_9_gram1592_run24 : Option (Grid 11) := box17503_9_gram1592_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1592_run24_eq : (box17503_9_gram1592_run16.bind (run row17503Orientation.signs 8 0x321021a9a2982198a985a285928591a43294a9439543a982)) = box17503_9_gram1592_run24 := by decide +kernel

private def box17503_9_gram1592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1592_run24.bind (run row17503Orientation.signs 4 0x321021a9a2982198))).map Grid.toRows)
private def box17503_9_gram1592_run32 : Option (Grid 11) := box17503_9_gram1592_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1592_run32_eq : (box17503_9_gram1592_run24.bind (run row17503Orientation.signs 4 0x321021a9a2982198)) = box17503_9_gram1592_run32 := by decide +kernel

private theorem box17503_9_gram1592_run : box17503_9_gram1591_left.bind (run row17503Orientation.signs 36 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184954384a140a1a38193814381a0818031) = box17503_9_gram1592_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184954384a140a1a38193814381a0818031 box17503_9_gram1592_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184 box17503_9_gram1592_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a0 box17503_9_gram1592_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a9a2982198a985a285928591a43294a9439543a982 box17503_9_gram1592_run24_eq (box17503_9_gram1592_run32_eq))))

def box17503_9_gram1592 : Tree 11 := .close 36 0x321021a9a2982198a985a285928591a43294a9439543a982958254a1a98193814381923184a082a042a032a021a053a851a8429892859184954384a140a1a38193814381a0818031
private theorem box17503_9_gram1592_checked : box17503_9_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1591_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1592_run (by decide +kernel)

private def box17503_9_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1591_right.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1593_run0 : Option (Grid 11) := box17503_9_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1593_run0_eq : (box17503_9_gram1591_right.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031)) = box17503_9_gram1593_run0 := by decide +kernel

private def box17503_9_gram1593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1593_run0.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a89285))).map Grid.toRows)
private def box17503_9_gram1593_run8 : Option (Grid 11) := box17503_9_gram1593_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1593_run8_eq : (box17503_9_gram1593_run0.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a89285)) = box17503_9_gram1593_run8 := by decide +kernel

private def box17503_9_gram1593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1593_run8.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a285928595439052))).map Grid.toRows)
private def box17503_9_gram1593_run16 : Option (Grid 11) := box17503_9_gram1593_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1593_run16_eq : (box17503_9_gram1593_run8.bind (run row17503Orientation.signs 8 0xa04240a1a04142984098a285928595439052)) = box17503_9_gram1593_run16 := by decide +kernel

private def box17503_9_gram1593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1593_run16.bind (run row17503Orientation.signs 1 0xa042))).map Grid.toRows)
private def box17503_9_gram1593_run24 : Option (Grid 11) := box17503_9_gram1593_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1593_run24_eq : (box17503_9_gram1593_run16.bind (run row17503Orientation.signs 1 0xa042)) = box17503_9_gram1593_run24 := by decide +kernel

private theorem box17503_9_gram1593_run : box17503_9_gram1591_right.bind (run row17503Orientation.signs 25 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031) = box17503_9_gram1593_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031 box17503_9_gram1593_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a89285 box17503_9_gram1593_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa04240a1a04142984098a285928595439052 box17503_9_gram1593_run16_eq (box17503_9_gram1593_run24_eq)))

def box17503_9_gram1593 : Tree 11 := .close 25 0xa04240a1a04142984098a28592859543905254a19381438182a053a851a850a892859184954384a1a38193814381a0818031
private theorem box17503_9_gram1593_checked : box17503_9_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1591_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1593_run (by decide +kernel)

def box17503_9_gram1591 : Tree 11 := .split 7 0xa28554a182a053a851a8a285a381 1 8 (137542440410966) box17503_9_gram1592 box17503_9_gram1593
private theorem box17503_9_gram1591_checked : box17503_9_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1590_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1591_run box17503_9_gram1591_left_eq box17503_9_gram1591_right_eq box17503_9_gram1592_checked box17503_9_gram1593_checked

private def box17503_9_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1590_right.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298a2859285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_9_gram1594_run0 : Option (Grid 11) := box17503_9_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1594_run0_eq : (box17503_9_gram1590_right.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298a2859285918484a140a1a381a08182a0)) = box17503_9_gram1594_run0 := by decide +kernel

private def box17503_9_gram1594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1594_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298))).map Grid.toRows)
private def box17503_9_gram1594_run8 : Option (Grid 11) := box17503_9_gram1594_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1594_run8_eq : (box17503_9_gram1594_run0.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298)) = box17503_9_gram1594_run8 := by decide +kernel

private def box17503_9_gram1594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1594_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381))).map Grid.toRows)
private def box17503_9_gram1594_run16 : Option (Grid 11) := box17503_9_gram1594_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1594_run16_eq : (box17503_9_gram1594_run8.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381)) = box17503_9_gram1594_run16 := by decide +kernel

private def box17503_9_gram1594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1594_run16.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a0))).map Grid.toRows)
private def box17503_9_gram1594_run24 : Option (Grid 11) := box17503_9_gram1594_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1594_run24_eq : (box17503_9_gram1594_run16.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a0)) = box17503_9_gram1594_run24 := by decide +kernel

private def box17503_9_gram1594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1594_run24.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210))).map Grid.toRows)
private def box17503_9_gram1594_run32 : Option (Grid 11) := box17503_9_gram1594_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1594_run32_eq : (box17503_9_gram1594_run24.bind (run row17503Orientation.signs 8 0x321021a4329442939381923142a021a03210)) = box17503_9_gram1594_run32 := by decide +kernel

private def box17503_9_gram1594_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1594_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram1594_run40 : Option (Grid 11) := box17503_9_gram1594_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1594_run40_eq : (box17503_9_gram1594_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram1594_run40 := by decide +kernel

private theorem box17503_9_gram1594_run : box17503_9_gram1590_right.bind (run row17503Orientation.signs 41 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298a2859285918484a140a1a381a08182a0) = box17503_9_gram1594_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298a2859285918484a140a1a381a08182a0 box17503_9_gram1594_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298 box17503_9_gram1594_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381 box17503_9_gram1594_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a0 box17503_9_gram1594_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a4329442939381923142a021a03210 box17503_9_gram1594_run32_eq (box17503_9_gram1594_run40_eq)))))

def box17503_9_gram1594 : Tree 11 := .close 41 0x321021a4329442939381923142a021a03210a28591a421a4a982a981923182a042a021a032404298a2859184924393814381923184a082a042a021a0431032a84298a2859285918484a140a1a381a08182a0
private theorem box17503_9_gram1594_checked : box17503_9_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1590_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1594_run (by decide +kernel)

def box17503_9_gram1590 : Tree 11 := .split 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0958050a8908450a19381a251904151a851a4918484a140a1a081 8 10 (-35052199176745) box17503_9_gram1591 box17503_9_gram1594
private theorem box17503_9_gram1590_checked : box17503_9_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1589_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1590_run box17503_9_gram1590_left_eq box17503_9_gram1590_right_eq box17503_9_gram1591_checked box17503_9_gram1594_checked

private def box17503_9_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1589_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041))).map Grid.toRows)
private def box17503_9_gram1595_run0 : Option (Grid 11) := box17503_9_gram1595_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1595_run0_eq : (box17503_9_gram1589_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041)) = box17503_9_gram1595_run0 := by decide +kernel

private theorem box17503_9_gram1595_run : box17503_9_gram1589_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041) = box17503_9_gram1595_run0 :=
  box17503_9_gram1595_run0_eq

private def box17503_9_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1595_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1595_left : Option (Grid 11) := box17503_9_gram1595_leftRows.map Grid.ofRows
private theorem box17503_9_gram1595_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1595_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1595_left := by decide +kernel

private def box17503_9_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1595_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1595_right : Option (Grid 11) := box17503_9_gram1595_rightRows.map Grid.ofRows
private theorem box17503_9_gram1595_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1595_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1595_right := by decide +kernel

private def box17503_9_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1595_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_9_gram1596_run0 : Option (Grid 11) := box17503_9_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1596_run0_eq : (box17503_9_gram1595_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8)) = box17503_9_gram1596_run0 := by decide +kernel

private theorem box17503_9_gram1596_run : box17503_9_gram1595_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a25151a8) = box17503_9_gram1596_run0 :=
  box17503_9_gram1596_run0_eq

private def box17503_9_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1596_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1596_left : Option (Grid 11) := box17503_9_gram1596_leftRows.map Grid.ofRows
private theorem box17503_9_gram1596_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1596_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1596_left := by decide +kernel

private def box17503_9_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1596_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1596_right : Option (Grid 11) := box17503_9_gram1596_rightRows.map Grid.ofRows
private theorem box17503_9_gram1596_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1596_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1596_right := by decide +kernel

private def box17503_9_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1596_left.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1597_run0 : Option (Grid 11) := box17503_9_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1597_run0_eq : (box17503_9_gram1596_left.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031)) = box17503_9_gram1597_run0 := by decide +kernel

private def box17503_9_gram1597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1597_run0.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a8))).map Grid.toRows)
private def box17503_9_gram1597_run8 : Option (Grid 11) := box17503_9_gram1597_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1597_run8_eq : (box17503_9_gram1597_run0.bind (run row17503Orientation.signs 8 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a8)) = box17503_9_gram1597_run8 := by decide +kernel

private def box17503_9_gram1597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1597_run8.bind (run row17503Orientation.signs 7 0x9052908192a8a28592859184a943))).map Grid.toRows)
private def box17503_9_gram1597_run16 : Option (Grid 11) := box17503_9_gram1597_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1597_run16_eq : (box17503_9_gram1597_run8.bind (run row17503Orientation.signs 7 0x9052908192a8a28592859184a943)) = box17503_9_gram1597_run16 := by decide +kernel

private theorem box17503_9_gram1597_run : box17503_9_gram1596_left.bind (run row17503Orientation.signs 23 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031) = box17503_9_gram1597_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031 box17503_9_gram1597_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a8 box17503_9_gram1597_run8_eq (box17503_9_gram1597_run16_eq))

def box17503_9_gram1597 : Tree 11 := .close 23 0x9052908192a8a28592859184a943954354a1a9819381438184a082a053a851a850a89184908484a1a381a0818031
private theorem box17503_9_gram1597_checked : box17503_9_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1596_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1597_run (by decide +kernel)

private def box17503_9_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1596_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381))).map Grid.toRows)
private def box17503_9_gram1598_run0 : Option (Grid 11) := box17503_9_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1598_run0_eq : (box17503_9_gram1596_right.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381)) = box17503_9_gram1598_run0 := by decide +kernel

private def box17503_9_gram1598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1598_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981))).map Grid.toRows)
private def box17503_9_gram1598_run8 : Option (Grid 11) := box17503_9_gram1598_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1598_run8_eq : (box17503_9_gram1598_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a981)) = box17503_9_gram1598_run8 := by decide +kernel

private def box17503_9_gram1598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1598_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1598_run16 : Option (Grid 11) := box17503_9_gram1598_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1598_run16_eq : (box17503_9_gram1598_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1598_run16 := by decide +kernel

private theorem box17503_9_gram1598_run : box17503_9_gram1596_right.bind (run row17503Orientation.signs 17 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381) = box17503_9_gram1598_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381 box17503_9_gram1598_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a8a2859285a943954354a1a981 box17503_9_gram1598_run8_eq (box17503_9_gram1598_run16_eq))

def box17503_9_gram1598 : Tree 11 := .close 17 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a1a381
private theorem box17503_9_gram1598_checked : box17503_9_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1596_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1598_run (by decide +kernel)

def box17503_9_gram1596 : Tree 11 := .split 6 0xa28582a0a28582a0a25151a8 1 8 (137542440410966) box17503_9_gram1597 box17503_9_gram1598
private theorem box17503_9_gram1596_checked : box17503_9_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1595_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1596_run box17503_9_gram1596_left_eq box17503_9_gram1596_right_eq box17503_9_gram1597_checked box17503_9_gram1598_checked

private def box17503_9_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1595_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a053a854a1a251a31051a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram1599_run0 : Option (Grid 11) := box17503_9_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1599_run0_eq : (box17503_9_gram1595_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a053a854a1a251a31051a8918484a1a081)) = box17503_9_gram1599_run0 := by decide +kernel

private def box17503_9_gram1599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1599_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1599_run8 : Option (Grid 11) := box17503_9_gram1599_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1599_run8_eq : (box17503_9_gram1599_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_9_gram1599_run8 := by decide +kernel

private theorem box17503_9_gram1599_run : box17503_9_gram1595_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a053a854a1a251a31051a8918484a1a081) = box17503_9_gram1599_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a053a854a1a251a31051a8918484a1a081 box17503_9_gram1599_run0_eq (box17503_9_gram1599_run8_eq)

private def box17503_9_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1599_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1599_left : Option (Grid 11) := box17503_9_gram1599_leftRows.map Grid.ofRows
private theorem box17503_9_gram1599_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1599_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1599_left := by decide +kernel

private def box17503_9_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1599_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1599_right : Option (Grid 11) := box17503_9_gram1599_rightRows.map Grid.ofRows
private theorem box17503_9_gram1599_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1599_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1599_right := by decide +kernel

private def box17503_9_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1599_left.bind (run row17503Orientation.signs 8 0x409890524081923184a032a021a050a89184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1600_run0 : Option (Grid 11) := box17503_9_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1600_run0_eq : (box17503_9_gram1599_left.bind (run row17503Orientation.signs 8 0x409890524081923184a032a021a050a89184954384a1a38193814381a0818031)) = box17503_9_gram1600_run0 := by decide +kernel

private def box17503_9_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1600_run0.bind (run row17503Orientation.signs 8 0x409890524081923184a032a021a050a8))).map Grid.toRows)
private def box17503_9_gram1600_run8 : Option (Grid 11) := box17503_9_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1600_run8_eq : (box17503_9_gram1600_run0.bind (run row17503Orientation.signs 8 0x409890524081923184a032a021a050a8)) = box17503_9_gram1600_run8 := by decide +kernel

private theorem box17503_9_gram1600_run : box17503_9_gram1599_left.bind (run row17503Orientation.signs 16 0x409890524081923184a032a021a050a89184954384a1a38193814381a0818031) = box17503_9_gram1600_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x409890524081923184a032a021a050a89184954384a1a38193814381a0818031 box17503_9_gram1600_run0_eq (box17503_9_gram1600_run8_eq)

def box17503_9_gram1600 : Tree 11 := .close 16 0x409890524081923184a032a021a050a89184954384a1a38193814381a0818031
private theorem box17503_9_gram1600_checked : box17503_9_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1599_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1600_run (by decide +kernel)

private def box17503_9_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1599_right.bind (run row17503Orientation.signs 8 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1601_run0 : Option (Grid 11) := box17503_9_gram1601_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1601_run0_eq : (box17503_9_gram1599_right.bind (run row17503Orientation.signs 8 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184954384a140a1a38193814381a0818031)) = box17503_9_gram1601_run0 := by decide +kernel

private def box17503_9_gram1601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1601_run0.bind (run row17503Orientation.signs 8 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184))).map Grid.toRows)
private def box17503_9_gram1601_run8 : Option (Grid 11) := box17503_9_gram1601_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1601_run8_eq : (box17503_9_gram1601_run0.bind (run row17503Orientation.signs 8 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184)) = box17503_9_gram1601_run8 := by decide +kernel

private def box17503_9_gram1601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1601_run8.bind (run row17503Orientation.signs 8 0xa0929052a940a92092a890a8a298a285a94395439052))).map Grid.toRows)
private def box17503_9_gram1601_run16 : Option (Grid 11) := box17503_9_gram1601_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1601_run16_eq : (box17503_9_gram1601_run8.bind (run row17503Orientation.signs 8 0xa0929052a940a92092a890a8a298a285a94395439052)) = box17503_9_gram1601_run16 := by decide +kernel

private def box17503_9_gram1601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1601_run16.bind (run row17503Orientation.signs 3 0xa0929052a940))).map Grid.toRows)
private def box17503_9_gram1601_run24 : Option (Grid 11) := box17503_9_gram1601_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1601_run24_eq : (box17503_9_gram1601_run16.bind (run row17503Orientation.signs 3 0xa0929052a940)) = box17503_9_gram1601_run24 := by decide +kernel

private theorem box17503_9_gram1601_run : box17503_9_gram1599_right.bind (run row17503Orientation.signs 27 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184954384a140a1a38193814381a0818031) = box17503_9_gram1601_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184954384a140a1a38193814381a0818031 box17503_9_gram1601_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184 box17503_9_gram1601_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa0929052a940a92092a890a8a298a285a94395439052 box17503_9_gram1601_run16_eq (box17503_9_gram1601_run24_eq)))

def box17503_9_gram1601 : Tree 11 := .close 27 0xa0929052a940a92092a890a8a298a285a9439543905254a1a981938182a051a850a892859184954384a140a1a38193814381a0818031
private theorem box17503_9_gram1601_checked : box17503_9_gram1601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1599_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1601_run (by decide +kernel)

def box17503_9_gram1599 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a053a854a1a251a31051a8918484a1a081 1 8 (137542440410966) box17503_9_gram1600 box17503_9_gram1601
private theorem box17503_9_gram1599_checked : box17503_9_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1595_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1599_run box17503_9_gram1599_left_eq box17503_9_gram1599_right_eq box17503_9_gram1600_checked box17503_9_gram1601_checked

def box17503_9_gram1595 : Tree 11 := .split 6 0x904151a4918484a140a1a041 8 10 (-35052199176745) box17503_9_gram1596 box17503_9_gram1599
private theorem box17503_9_gram1595_checked : box17503_9_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1589_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1595_run box17503_9_gram1595_left_eq box17503_9_gram1595_right_eq box17503_9_gram1596_checked box17503_9_gram1599_checked

def box17503_9_gram1589 : Tree 11 := .split 2 0xa0818031 1 10 (160793880264098) box17503_9_gram1590 box17503_9_gram1595
private theorem box17503_9_gram1589_checked : box17503_9_gram1589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1587_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1589_run box17503_9_gram1589_left_eq box17503_9_gram1589_right_eq box17503_9_gram1590_checked box17503_9_gram1595_checked

def box17503_9_gram1587 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1588 box17503_9_gram1589
private theorem box17503_9_gram1587_checked : box17503_9_gram1587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1586_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1587_run box17503_9_gram1587_left_eq box17503_9_gram1587_right_eq box17503_9_gram1588_checked box17503_9_gram1589_checked

private def box17503_9_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1586_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081))).map Grid.toRows)
private def box17503_9_gram1602_run0 : Option (Grid 11) := box17503_9_gram1602_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1602_run0_eq : (box17503_9_gram1586_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081)) = box17503_9_gram1602_run0 := by decide +kernel

private theorem box17503_9_gram1602_run : box17503_9_gram1586_right.bind (run row17503Orientation.signs 4 0x904184a040a1a081) = box17503_9_gram1602_run0 :=
  box17503_9_gram1602_run0_eq

private def box17503_9_gram1602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1602_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1602_left : Option (Grid 11) := box17503_9_gram1602_leftRows.map Grid.ofRows
private theorem box17503_9_gram1602_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1602_run0 0 0 1 8 (125347651575098) false = box17503_9_gram1602_left := by decide +kernel

private def box17503_9_gram1602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1602_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1602_right : Option (Grid 11) := box17503_9_gram1602_rightRows.map Grid.ofRows
private theorem box17503_9_gram1602_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1602_run0 0 0 1 8 (125347651575098) true = box17503_9_gram1602_right := by decide +kernel

private def box17503_9_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1602_left.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381403184a04310a9814381a08140818031))).map Grid.toRows)
private def box17503_9_gram1603_run0 : Option (Grid 11) := box17503_9_gram1603_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1603_run0_eq : (box17503_9_gram1602_left.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381403184a04310a9814381a08140818031)) = box17503_9_gram1603_run0 := by decide +kernel

private def box17503_9_gram1603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1603_run0.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381))).map Grid.toRows)
private def box17503_9_gram1603_run8 : Option (Grid 11) := box17503_9_gram1603_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1603_run8_eq : (box17503_9_gram1603_run0.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381)) = box17503_9_gram1603_run8 := by decide +kernel

private def box17503_9_gram1603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1603_run8.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a341804184314031))).map Grid.toRows)
private def box17503_9_gram1603_run16 : Option (Grid 11) := box17503_9_gram1603_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1603_run16_eq : (box17503_9_gram1603_run8.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a341804184314031)) = box17503_9_gram1603_run16 := by decide +kernel

private def box17503_9_gram1603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1603_run16.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a89184))).map Grid.toRows)
private def box17503_9_gram1603_run24 : Option (Grid 11) := box17503_9_gram1603_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1603_run24_eq : (box17503_9_gram1603_run16.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a89184)) = box17503_9_gram1603_run24 := by decide +kernel

private def box17503_9_gram1603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1603_run24.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a3418041))).map Grid.toRows)
private def box17503_9_gram1603_run32 : Option (Grid 11) := box17503_9_gram1603_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1603_run32_eq : (box17503_9_gram1603_run24.bind (run row17503Orientation.signs 8 0x4310409890766072972184a070a87296918487a39781a3418041)) = box17503_9_gram1603_run32 := by decide +kernel

private def box17503_9_gram1603_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1603_run32.bind (run row17503Orientation.signs 5 0x43104098907660729721))).map Grid.toRows)
private def box17503_9_gram1603_run40 : Option (Grid 11) := box17503_9_gram1603_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1603_run40_eq : (box17503_9_gram1603_run32.bind (run row17503Orientation.signs 5 0x43104098907660729721)) = box17503_9_gram1603_run40 := by decide +kernel

private theorem box17503_9_gram1603_run : box17503_9_gram1602_left.bind (run row17503Orientation.signs 45 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381403184a04310a9814381a08140818031) = box17503_9_gram1603_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381403184a04310a9814381a08140818031 box17503_9_gram1603_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381 box17503_9_gram1603_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a341804184314031 box17503_9_gram1603_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a89184 box17503_9_gram1603_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4310409890766072972184a070a87296918487a39781a3418041 box17503_9_gram1603_run32_eq (box17503_9_gram1603_run40_eq)))))

def box17503_9_gram1603 : Tree 11 := .close 45 0x4310409890766072972184a070a87296918487a39781a341804184319231403184a0a840431093a8918487a3a9439381a941a34180418431403184a0431091844381403184a043104381403184a04310a9814381a08140818031
private theorem box17503_9_gram1603_checked : box17503_9_gram1603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1602_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1603_run (by decide +kernel)

private def box17503_9_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1602_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_9_gram1604_run0 : Option (Grid 11) := box17503_9_gram1604_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1604_run0_eq : (box17503_9_gram1602_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_9_gram1604_run0 := by decide +kernel

private theorem box17503_9_gram1604_run : box17503_9_gram1602_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_9_gram1604_run0 :=
  box17503_9_gram1604_run0_eq

private def box17503_9_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1604_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram1604_left : Option (Grid 11) := box17503_9_gram1604_leftRows.map Grid.ofRows
private theorem box17503_9_gram1604_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1604_run0 0 0 1 10 (160793880264098) false = box17503_9_gram1604_left := by decide +kernel

private def box17503_9_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1604_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram1604_right : Option (Grid 11) := box17503_9_gram1604_rightRows.map Grid.ofRows
private theorem box17503_9_gram1604_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1604_run0 0 0 1 10 (160793880264098) true = box17503_9_gram1604_right := by decide +kernel

private def box17503_9_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1604_left.bind (run row17503Orientation.signs 8 0x938151a491849084438184a0431040a1a081))).map Grid.toRows)
private def box17503_9_gram1605_run0 : Option (Grid 11) := box17503_9_gram1605_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1605_run0_eq : (box17503_9_gram1604_left.bind (run row17503Orientation.signs 8 0x938151a491849084438184a0431040a1a081)) = box17503_9_gram1605_run0 := by decide +kernel

private def box17503_9_gram1605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1605_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_9_gram1605_run8 : Option (Grid 11) := box17503_9_gram1605_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1605_run8_eq : (box17503_9_gram1605_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_9_gram1605_run8 := by decide +kernel

private theorem box17503_9_gram1605_run : box17503_9_gram1604_left.bind (run row17503Orientation.signs 9 0x938151a491849084438184a0431040a1a081) = box17503_9_gram1605_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938151a491849084438184a0431040a1a081 box17503_9_gram1605_run0_eq (box17503_9_gram1605_run8_eq)

private def box17503_9_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1605_run8 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1605_left : Option (Grid 11) := box17503_9_gram1605_leftRows.map Grid.ofRows
private theorem box17503_9_gram1605_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1605_run8 0 0 8 10 (-9903862959274) false = box17503_9_gram1605_left := by decide +kernel

private def box17503_9_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1605_run8 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1605_right : Option (Grid 11) := box17503_9_gram1605_rightRows.map Grid.ofRows
private theorem box17503_9_gram1605_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1605_run8 0 0 8 10 (-9903862959274) true = box17503_9_gram1605_right := by decide +kernel

private def box17503_9_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1605_left.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8a28582a050a850a1a25151a8a285a381))).map Grid.toRows)
private def box17503_9_gram1606_run0 : Option (Grid 11) := box17503_9_gram1606_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1606_run0_eq : (box17503_9_gram1605_left.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8a28582a050a850a1a25151a8a285a381)) = box17503_9_gram1606_run0 := by decide +kernel

private def box17503_9_gram1606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1606_run0.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8))).map Grid.toRows)
private def box17503_9_gram1606_run8 : Option (Grid 11) := box17503_9_gram1606_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1606_run8_eq : (box17503_9_gram1606_run0.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8)) = box17503_9_gram1606_run8 := by decide +kernel

private def box17503_9_gram1606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1606_run8.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a0))).map Grid.toRows)
private def box17503_9_gram1606_run16 : Option (Grid 11) := box17503_9_gram1606_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1606_run16_eq : (box17503_9_gram1606_run8.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a0)) = box17503_9_gram1606_run16 := by decide +kernel

private def box17503_9_gram1606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1606_run16.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a4429365929582865260329231))).map Grid.toRows)
private def box17503_9_gram1606_run24 : Option (Grid 11) := box17503_9_gram1606_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1606_run24_eq : (box17503_9_gram1606_run16.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210619821a4429365929582865260329231)) = box17503_9_gram1606_run24 := by decide +kernel

private def box17503_9_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1606_run24.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210))).map Grid.toRows)
private def box17503_9_gram1606_run32 : Option (Grid 11) := box17503_9_gram1606_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1606_run32_eq : (box17503_9_gram1606_run24.bind (run row17503Orientation.signs 8 0x908440934392906242a16051923165215021213061203210)) = box17503_9_gram1606_run32 := by decide +kernel

private def box17503_9_gram1606_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1606_run32.bind (run row17503Orientation.signs 4 0x9084409343929062))).map Grid.toRows)
private def box17503_9_gram1606_run40 : Option (Grid 11) := box17503_9_gram1606_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1606_run40_eq : (box17503_9_gram1606_run32.bind (run row17503Orientation.signs 4 0x9084409343929062)) = box17503_9_gram1606_run40 := by decide +kernel

private theorem box17503_9_gram1606_run : box17503_9_gram1605_left.bind (run row17503Orientation.signs 44 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8a28582a050a850a1a25151a8a285a381) = box17503_9_gram1606_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8a28582a050a850a1a25151a8a285a381 box17503_9_gram1606_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8 box17503_9_gram1606_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a0 box17503_9_gram1606_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x908440934392906242a16051923165215021213061203210619821a4429365929582865260329231 box17503_9_gram1606_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x908440934392906242a16051923165215021213061203210 box17503_9_gram1606_run32_eq (box17503_9_gram1606_run40_eq)))))

def box17503_9_gram1606 : Tree 11 := .close 44 0x908440934392906242a16051923165215021213061203210619821a442936592958286526032923182a021a0958032404298a285923182a042a032404298a285923182a042a032a8a28582a050a850a1a25151a8a285a381
private theorem box17503_9_gram1606_checked : box17503_9_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1605_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1606_run (by decide +kernel)

private def box17503_9_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1605_right.bind (run row17503Orientation.signs 8 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0a38095a851a850a8a28540a1a981a081))).map Grid.toRows)
private def box17503_9_gram1607_run0 : Option (Grid 11) := box17503_9_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1607_run0_eq : (box17503_9_gram1605_right.bind (run row17503Orientation.signs 8 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0a38095a851a850a8a28540a1a981a081)) = box17503_9_gram1607_run0 := by decide +kernel

private def box17503_9_gram1607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1607_run0.bind (run row17503Orientation.signs 8 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0))).map Grid.toRows)
private def box17503_9_gram1607_run8 : Option (Grid 11) := box17503_9_gram1607_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1607_run8_eq : (box17503_9_gram1607_run0.bind (run row17503Orientation.signs 8 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0)) = box17503_9_gram1607_run8 := by decide +kernel

private def box17503_9_gram1607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1607_run8.bind (run row17503Orientation.signs 8 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130))).map Grid.toRows)
private def box17503_9_gram1607_run16 : Option (Grid 11) := box17503_9_gram1607_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1607_run16_eq : (box17503_9_gram1607_run8.bind (run row17503Orientation.signs 8 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130)) = box17503_9_gram1607_run16 := by decide +kernel

private def box17503_9_gram1607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1607_run16.bind (run row17503Orientation.signs 8 0x729197617261725121306120321061986054219386926592958192313240213043104298425192314031))).map Grid.toRows)
private def box17503_9_gram1607_run24 : Option (Grid 11) := box17503_9_gram1607_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1607_run24_eq : (box17503_9_gram1607_run16.bind (run row17503Orientation.signs 8 0x729197617261725121306120321061986054219386926592958192313240213043104298425192314031)) = box17503_9_gram1607_run24 := by decide +kernel

private def box17503_9_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1607_run24.bind (run row17503Orientation.signs 8 0x7291976172617251213061203210619860542193869265929581))).map Grid.toRows)
private def box17503_9_gram1607_run32 : Option (Grid 11) := box17503_9_gram1607_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1607_run32_eq : (box17503_9_gram1607_run24.bind (run row17503Orientation.signs 8 0x7291976172617251213061203210619860542193869265929581)) = box17503_9_gram1607_run32 := by decide +kernel

private def box17503_9_gram1607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1607_run32.bind (run row17503Orientation.signs 5 0x72919761726172512130))).map Grid.toRows)
private def box17503_9_gram1607_run40 : Option (Grid 11) := box17503_9_gram1607_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1607_run40_eq : (box17503_9_gram1607_run32.bind (run row17503Orientation.signs 5 0x72919761726172512130)) = box17503_9_gram1607_run40 := by decide +kernel

private theorem box17503_9_gram1607_run : box17503_9_gram1605_right.bind (run row17503Orientation.signs 45 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0a38095a851a850a8a28540a1a981a081) = box17503_9_gram1607_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0a38095a851a850a8a28540a1a981a081 box17503_9_gram1607_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0 box17503_9_gram1607_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130 box17503_9_gram1607_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x729197617261725121306120321061986054219386926592958192313240213043104298425192314031 box17503_9_gram1607_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x7291976172617251213061203210619860542193869265929581 box17503_9_gram1607_run32_eq (box17503_9_gram1607_run40_eq)))))

def box17503_9_gram1607 : Tree 11 := .close 45 0x72919761726172512130612032106198605421938692659295819231324021304310429842519231403182a032a02130431032109381a2512130321075a8439851a4918484a054a021a0a38095a851a850a8a28540a1a981a081
private theorem box17503_9_gram1607_checked : box17503_9_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1605_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1607_run (by decide +kernel)

def box17503_9_gram1605 : Tree 11 := .split 9 0x938151a491849084438184a0431040a1a081 8 10 (-9903862959274) box17503_9_gram1606 box17503_9_gram1607
private theorem box17503_9_gram1605_checked : box17503_9_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1604_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1605_run box17503_9_gram1605_left_eq box17503_9_gram1605_right_eq box17503_9_gram1606_checked box17503_9_gram1607_checked

private def box17503_9_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1604_right.bind (run row17503Orientation.signs 8 0x82a0a25151a454a1938151a49184438184a054a0431051a840a1a041))).map Grid.toRows)
private def box17503_9_gram1608_run0 : Option (Grid 11) := box17503_9_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1608_run0_eq : (box17503_9_gram1604_right.bind (run row17503Orientation.signs 8 0x82a0a25151a454a1938151a49184438184a054a0431051a840a1a041)) = box17503_9_gram1608_run0 := by decide +kernel

private def box17503_9_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1608_run0.bind (run row17503Orientation.signs 6 0x82a0a25151a454a1938151a4))).map Grid.toRows)
private def box17503_9_gram1608_run8 : Option (Grid 11) := box17503_9_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1608_run8_eq : (box17503_9_gram1608_run0.bind (run row17503Orientation.signs 6 0x82a0a25151a454a1938151a4)) = box17503_9_gram1608_run8 := by decide +kernel

private theorem box17503_9_gram1608_run : box17503_9_gram1604_right.bind (run row17503Orientation.signs 14 0x82a0a25151a454a1938151a49184438184a054a0431051a840a1a041) = box17503_9_gram1608_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a0a25151a454a1938151a49184438184a054a0431051a840a1a041 box17503_9_gram1608_run0_eq (box17503_9_gram1608_run8_eq)

private def box17503_9_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1608_run8 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1608_left : Option (Grid 11) := box17503_9_gram1608_leftRows.map Grid.ofRows
private theorem box17503_9_gram1608_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1608_run8 0 0 8 10 (-9903862959274) false = box17503_9_gram1608_left := by decide +kernel

private def box17503_9_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1608_run8 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1608_right : Option (Grid 11) := box17503_9_gram1608_rightRows.map Grid.ofRows
private theorem box17503_9_gram1608_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1608_run8 0 0 8 10 (-9903862959274) true = box17503_9_gram1608_right := by decide +kernel

private def box17503_9_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1608_left.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a032a0a28582a0a28582a0a285a981a380))).map Grid.toRows)
private def box17503_9_gram1609_run0 : Option (Grid 11) := box17503_9_gram1609_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run0_eq : (box17503_9_gram1608_left.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a032a0a28582a0a28582a0a285a981a380)) = box17503_9_gram1609_run0 := by decide +kernel

private def box17503_9_gram1609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run0.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1609_run8 : Option (Grid 11) := box17503_9_gram1609_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run8_eq : (box17503_9_gram1609_run0.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a0)) = box17503_9_gram1609_run8 := by decide +kernel

private def box17503_9_gram1609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run8.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a03240))).map Grid.toRows)
private def box17503_9_gram1609_run16 : Option (Grid 11) := box17503_9_gram1609_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run16_eq : (box17503_9_gram1609_run8.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a03240)) = box17503_9_gram1609_run16 := by decide +kernel

private def box17503_9_gram1609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run16.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a0))).map Grid.toRows)
private def box17503_9_gram1609_run24 : Option (Grid 11) := box17503_9_gram1609_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run24_eq : (box17503_9_gram1609_run16.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a0)) = box17503_9_gram1609_run24 := by decide +kernel

private def box17503_9_gram1609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run24.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a0))).map Grid.toRows)
private def box17503_9_gram1609_run32 : Option (Grid 11) := box17503_9_gram1609_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run32_eq : (box17503_9_gram1609_run24.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a0)) = box17503_9_gram1609_run32 := by decide +kernel

private def box17503_9_gram1609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run32.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a03240))).map Grid.toRows)
private def box17503_9_gram1609_run40 : Option (Grid 11) := box17503_9_gram1609_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run40_eq : (box17503_9_gram1609_run32.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a03240)) = box17503_9_gram1609_run40 := by decide +kernel

private def box17503_9_gram1609_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run40.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0))).map Grid.toRows)
private def box17503_9_gram1609_run48 : Option (Grid 11) := box17503_9_gram1609_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run48_eq : (box17503_9_gram1609_run40.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0)) = box17503_9_gram1609_run48 := by decide +kernel

private def box17503_9_gram1609_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run48.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a03240))).map Grid.toRows)
private def box17503_9_gram1609_run56 : Option (Grid 11) := box17503_9_gram1609_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run56_eq : (box17503_9_gram1609_run48.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a03240)) = box17503_9_gram1609_run56 := by decide +kernel

private def box17503_9_gram1609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_run56.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a285))).map Grid.toRows)
private def box17503_9_gram1609_run64 : Option (Grid 11) := box17503_9_gram1609_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1609_run64_eq : (box17503_9_gram1609_run56.bind (run row17503Orientation.signs 8 0x4298a28591a4a982a981923182a0a285)) = box17503_9_gram1609_run64 := by decide +kernel

private theorem box17503_9_gram1609_run : box17503_9_gram1608_left.bind (run row17503Orientation.signs 72 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a032a0a28582a0a28582a0a285a981a380) = box17503_9_gram1609_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a032a0a28582a0a28582a0a285a981a380 box17503_9_gram1609_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a0 box17503_9_gram1609_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a03240 box17503_9_gram1609_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a0 box17503_9_gram1609_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a0 box17503_9_gram1609_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a03240 box17503_9_gram1609_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0 box17503_9_gram1609_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a03240 box17503_9_gram1609_run56_eq (box17503_9_gram1609_run64_eq))))))))

private def box17503_9_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1609_run64 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1609_left : Option (Grid 11) := box17503_9_gram1609_leftRows.map Grid.ofRows
private theorem box17503_9_gram1609_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1609_run64 0 0 1 8 (137542440410966) false = box17503_9_gram1609_left := by decide +kernel

private def box17503_9_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1609_run64 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1609_right : Option (Grid 11) := box17503_9_gram1609_rightRows.map Grid.ofRows
private theorem box17503_9_gram1609_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1609_run64 0 0 1 8 (137542440410966) true = box17503_9_gram1609_right := by decide +kernel

private def box17503_9_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_left.bind (run row17503Orientation.signs 8 0x321021a4329442939381438142a021a03240))).map Grid.toRows)
private def box17503_9_gram1610_run0 : Option (Grid 11) := box17503_9_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1610_run0_eq : (box17503_9_gram1609_left.bind (run row17503Orientation.signs 8 0x321021a4329442939381438142a021a03240)) = box17503_9_gram1610_run0 := by decide +kernel

private def box17503_9_gram1610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1610_run0.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram1610_run8 : Option (Grid 11) := box17503_9_gram1610_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1610_run8_eq : (box17503_9_gram1610_run0.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram1610_run8 := by decide +kernel

private theorem box17503_9_gram1610_run : box17503_9_gram1609_left.bind (run row17503Orientation.signs 9 0x321021a4329442939381438142a021a03240) = box17503_9_gram1610_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x321021a4329442939381438142a021a03240 box17503_9_gram1610_run0_eq (box17503_9_gram1610_run8_eq)

def box17503_9_gram1610 : Tree 11 := .close 9 0x321021a4329442939381438142a021a03240
private theorem box17503_9_gram1610_checked : box17503_9_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1609_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1610_run (by decide +kernel)

private def box17503_9_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1609_right.bind (run row17503Orientation.signs 6 0x321021a43294429393814381))).map Grid.toRows)
private def box17503_9_gram1611_run0 : Option (Grid 11) := box17503_9_gram1611_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1611_run0_eq : (box17503_9_gram1609_right.bind (run row17503Orientation.signs 6 0x321021a43294429393814381)) = box17503_9_gram1611_run0 := by decide +kernel

private theorem box17503_9_gram1611_run : box17503_9_gram1609_right.bind (run row17503Orientation.signs 6 0x321021a43294429393814381) = box17503_9_gram1611_run0 :=
  box17503_9_gram1611_run0_eq

def box17503_9_gram1611 : Tree 11 := .close 6 0x321021a43294429393814381
private theorem box17503_9_gram1611_checked : box17503_9_gram1611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1609_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1611_run (by decide +kernel)

def box17503_9_gram1609 : Tree 11 := .split 72 0x4298a28591a4a982a981923182a0a28591a4a982a9819381923182a021a032404298a28591a4a982a9819381923182a0a28591a4a982a981938182a021a032404298a28591a49243a982a981938182a042a032404298a28591a49243a98282a042a032404298a285924382a042a032404298a285923182a042a021a0a28582a032a0a28582a0a28582a0a285a981a380 1 8 (137542440410966) box17503_9_gram1610 box17503_9_gram1611
private theorem box17503_9_gram1609_checked : box17503_9_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1608_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1609_run box17503_9_gram1609_left_eq box17503_9_gram1609_right_eq box17503_9_gram1610_checked box17503_9_gram1611_checked

private def box17503_9_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1608_right.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a25184a0a380431051a850a8a28540a1a081))).map Grid.toRows)
private def box17503_9_gram1612_run0 : Option (Grid 11) := box17503_9_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run0_eq : (box17503_9_gram1608_right.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a25184a0a380431051a850a8a28540a1a081)) = box17503_9_gram1612_run0 := by decide +kernel

private def box17503_9_gram1612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_run0.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a251))).map Grid.toRows)
private def box17503_9_gram1612_run8 : Option (Grid 11) := box17503_9_gram1612_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run8_eq : (box17503_9_gram1612_run0.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a251)) = box17503_9_gram1612_run8 := by decide +kernel

private def box17503_9_gram1612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_run8.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a83285))).map Grid.toRows)
private def box17503_9_gram1612_run16 : Option (Grid 11) := box17503_9_gram1612_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run16_eq : (box17503_9_gram1612_run8.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a83285)) = box17503_9_gram1612_run16 := by decide +kernel

private def box17503_9_gram1612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_run16.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a02130))).map Grid.toRows)
private def box17503_9_gram1612_run24 : Option (Grid 11) := box17503_9_gram1612_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run24_eq : (box17503_9_gram1612_run16.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a02130)) = box17503_9_gram1612_run24 := by decide +kernel

private def box17503_9_gram1612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_run24.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a0))).map Grid.toRows)
private def box17503_9_gram1612_run32 : Option (Grid 11) := box17503_9_gram1612_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run32_eq : (box17503_9_gram1612_run24.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a0)) = box17503_9_gram1612_run32 := by decide +kernel

private def box17503_9_gram1612_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_run32.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a25142519231324021304298))).map Grid.toRows)
private def box17503_9_gram1612_run40 : Option (Grid 11) := box17503_9_gram1612_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run40_eq : (box17503_9_gram1612_run32.bind (run row17503Orientation.signs 8 0x42984251923182a0324021304298a25142519231324021304298)) = box17503_9_gram1612_run40 := by decide +kernel

private def box17503_9_gram1612_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_run40.bind (run row17503Orientation.signs 5 0x42984251923182a03240))).map Grid.toRows)
private def box17503_9_gram1612_run48 : Option (Grid 11) := box17503_9_gram1612_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1612_run48_eq : (box17503_9_gram1612_run40.bind (run row17503Orientation.signs 5 0x42984251923182a03240)) = box17503_9_gram1612_run48 := by decide +kernel

private theorem box17503_9_gram1612_run : box17503_9_gram1608_right.bind (run row17503Orientation.signs 53 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a25184a0a380431051a850a8a28540a1a081) = box17503_9_gram1612_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a25184a0a380431051a850a8a28540a1a081 box17503_9_gram1612_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a251 box17503_9_gram1612_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a83285 box17503_9_gram1612_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a02130 box17503_9_gram1612_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a0 box17503_9_gram1612_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x42984251923182a0324021304298a25142519231324021304298 box17503_9_gram1612_run40_eq (box17503_9_gram1612_run48_eq))))))

private def box17503_9_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1612_run48 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1612_left : Option (Grid 11) := box17503_9_gram1612_leftRows.map Grid.ofRows
private theorem box17503_9_gram1612_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1612_run48 0 0 1 8 (137542440410966) false = box17503_9_gram1612_left := by decide +kernel

private def box17503_9_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1612_run48 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1612_right : Option (Grid 11) := box17503_9_gram1612_rightRows.map Grid.ofRows
private theorem box17503_9_gram1612_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1612_run48 0 0 1 8 (137542440410966) true = box17503_9_gram1612_right := by decide +kernel

private def box17503_9_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_left.bind (run row17503Orientation.signs 8 0x9062603232919231903121303210219393813240))).map Grid.toRows)
private def box17503_9_gram1613_run0 : Option (Grid 11) := box17503_9_gram1613_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1613_run0_eq : (box17503_9_gram1612_left.bind (run row17503Orientation.signs 8 0x9062603232919231903121303210219393813240)) = box17503_9_gram1613_run0 := by decide +kernel

private def box17503_9_gram1613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1613_run0.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_9_gram1613_run8 : Option (Grid 11) := box17503_9_gram1613_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1613_run8_eq : (box17503_9_gram1613_run0.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_9_gram1613_run8 := by decide +kernel

private theorem box17503_9_gram1613_run : box17503_9_gram1612_left.bind (run row17503Orientation.signs 10 0x9062603232919231903121303210219393813240) = box17503_9_gram1613_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9062603232919231903121303210219393813240 box17503_9_gram1613_run0_eq (box17503_9_gram1613_run8_eq)

def box17503_9_gram1613 : Tree 11 := .close 10 0x9062603232919231903121303210219393813240
private theorem box17503_9_gram1613_checked : box17503_9_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1612_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1613_run (by decide +kernel)

private def box17503_9_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1612_right.bind (run row17503Orientation.signs 8 0x90626032324090a84293a94393814381923132402130))).map Grid.toRows)
private def box17503_9_gram1614_run0 : Option (Grid 11) := box17503_9_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1614_run0_eq : (box17503_9_gram1612_right.bind (run row17503Orientation.signs 8 0x90626032324090a84293a94393814381923132402130)) = box17503_9_gram1614_run0 := by decide +kernel

private def box17503_9_gram1614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1614_run0.bind (run row17503Orientation.signs 3 0x906260323240))).map Grid.toRows)
private def box17503_9_gram1614_run8 : Option (Grid 11) := box17503_9_gram1614_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1614_run8_eq : (box17503_9_gram1614_run0.bind (run row17503Orientation.signs 3 0x906260323240)) = box17503_9_gram1614_run8 := by decide +kernel

private theorem box17503_9_gram1614_run : box17503_9_gram1612_right.bind (run row17503Orientation.signs 11 0x90626032324090a84293a94393814381923132402130) = box17503_9_gram1614_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90626032324090a84293a94393814381923132402130 box17503_9_gram1614_run0_eq (box17503_9_gram1614_run8_eq)

def box17503_9_gram1614 : Tree 11 := .close 11 0x90626032324090a84293a94393814381923132402130
private theorem box17503_9_gram1614_checked : box17503_9_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1612_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1614_run (by decide +kernel)

def box17503_9_gram1612 : Tree 11 := .split 53 0x42984251923182a0324021304298a2514251923132402130429851a44251923154a032402130429882a03240429850a1a2514251923182a0213032a0a251213032a0a251213093a8328551a4a98154a082a053a850a49184a25184a0a380431051a850a8a28540a1a081 1 8 (137542440410966) box17503_9_gram1613 box17503_9_gram1614
private theorem box17503_9_gram1612_checked : box17503_9_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1608_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1612_run box17503_9_gram1612_left_eq box17503_9_gram1612_right_eq box17503_9_gram1613_checked box17503_9_gram1614_checked

def box17503_9_gram1608 : Tree 11 := .split 14 0x82a0a25151a454a1938151a49184438184a054a0431051a840a1a041 8 10 (-9903862959274) box17503_9_gram1609 box17503_9_gram1612
private theorem box17503_9_gram1608_checked : box17503_9_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1604_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1608_run box17503_9_gram1608_left_eq box17503_9_gram1608_right_eq box17503_9_gram1609_checked box17503_9_gram1612_checked

def box17503_9_gram1604 : Tree 11 := .split 2 0xa0818031 1 10 (160793880264098) box17503_9_gram1605 box17503_9_gram1608
private theorem box17503_9_gram1604_checked : box17503_9_gram1604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1602_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1604_run box17503_9_gram1604_left_eq box17503_9_gram1604_right_eq box17503_9_gram1605_checked box17503_9_gram1608_checked

def box17503_9_gram1602 : Tree 11 := .split 4 0x904184a040a1a081 1 8 (125347651575098) box17503_9_gram1603 box17503_9_gram1604
private theorem box17503_9_gram1602_checked : box17503_9_gram1602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1586_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1602_run box17503_9_gram1602_left_eq box17503_9_gram1602_right_eq box17503_9_gram1603_checked box17503_9_gram1604_checked

def box17503_9_gram1586 : Tree 11 := .split 0 0x0 8 10 (-22478031068009) box17503_9_gram1587 box17503_9_gram1602
theorem box17503_9_gram1586_checked : box17503_9_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1585_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1586_run box17503_9_gram1586_left_eq box17503_9_gram1586_right_eq box17503_9_gram1587_checked box17503_9_gram1602_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
