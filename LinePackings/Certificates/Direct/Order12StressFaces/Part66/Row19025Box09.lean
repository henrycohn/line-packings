module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part66.Row19025Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19025 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19025_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19025Pattern row19025Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19025_9_start : Option (Grid 12) := box19025_9_startRows.map Grid.ofRows
private theorem box19025_9_start_eq : (some (angleStart row19025Pattern row19025Cuts (207112806300908, 207482242207841))) = box19025_9_start := by decide +kernel

private def box19025_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_start.bind (run row19025Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210a853215387b1814021303210))).map Grid.toRows)
private def box19025_9_gram0_run0 : Option (Grid 12) := box19025_9_gram0_run0Rows.map Grid.ofRows
private theorem box19025_9_gram0_run0_eq : (box19025_9_start.bind (run row19025Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210a853215387b1814021303210)) = box19025_9_gram0_run0 := by decide +kernel

private theorem box19025_9_gram0_run : box19025_9_start.bind (run row19025Orientation.signs 21 0x215321303210215321303210215321303210215321303210215321303210a853215387b1814021303210) = box19025_9_gram0_run0 :=
  box19025_9_gram0_run0_eq

private def box19025_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram0_run0 0 0 3 10 (-107463826868208) false).map Grid.toRows)
private def box19025_9_gram0_left : Option (Grid 12) := box19025_9_gram0_leftRows.map Grid.ofRows
private theorem box19025_9_gram0_left_eq : splitChild? row19025Orientation.signs box19025_9_gram0_run0 0 0 3 10 (-107463826868208) false = box19025_9_gram0_left := by decide +kernel

private def box19025_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram0_run0 0 0 3 10 (-107463826868208) true).map Grid.toRows)
private def box19025_9_gram0_right : Option (Grid 12) := box19025_9_gram0_rightRows.map Grid.ofRows
private theorem box19025_9_gram0_right_eq : splitChild? row19025Orientation.signs box19025_9_gram0_run0 0 0 3 10 (-107463826868208) true = box19025_9_gram0_right := by decide +kernel

private def box19025_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram0_left.bind (run row19025Orientation.signs 7 0x52b3b253b352b231b3a7ba53a352))).map Grid.toRows)
private def box19025_9_gram1_run0 : Option (Grid 12) := box19025_9_gram1_run0Rows.map Grid.ofRows
private theorem box19025_9_gram1_run0_eq : (box19025_9_gram0_left.bind (run row19025Orientation.signs 7 0x52b3b253b352b231b3a7ba53a352)) = box19025_9_gram1_run0 := by decide +kernel

private theorem box19025_9_gram1_run : box19025_9_gram0_left.bind (run row19025Orientation.signs 7 0x52b3b253b352b231b3a7ba53a352) = box19025_9_gram1_run0 :=
  box19025_9_gram1_run0_eq

def box19025_9_gram1 : Tree 12 := .close 7 0x52b3b253b352b231b3a7ba53a352
private theorem box19025_9_gram1_checked : box19025_9_gram1.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box19025_9_gram1_run (by decide +kernel)

private def box19025_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram0_right.bind (run row19025Orientation.signs 17 0x3210213032102153a152605232102153502121303210215321303210215321303210))).map Grid.toRows)
private def box19025_9_gram2_run0 : Option (Grid 12) := box19025_9_gram2_run0Rows.map Grid.ofRows
private theorem box19025_9_gram2_run0_eq : (box19025_9_gram0_right.bind (run row19025Orientation.signs 17 0x3210213032102153a152605232102153502121303210215321303210215321303210)) = box19025_9_gram2_run0 := by decide +kernel

private theorem box19025_9_gram2_run : box19025_9_gram0_right.bind (run row19025Orientation.signs 17 0x3210213032102153a152605232102153502121303210215321303210215321303210) = box19025_9_gram2_run0 :=
  box19025_9_gram2_run0_eq

private def box19025_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram2_run0 0 0 1 10 (128630928656924) false).map Grid.toRows)
private def box19025_9_gram2_left : Option (Grid 12) := box19025_9_gram2_leftRows.map Grid.ofRows
private theorem box19025_9_gram2_left_eq : splitChild? row19025Orientation.signs box19025_9_gram2_run0 0 0 1 10 (128630928656924) false = box19025_9_gram2_left := by decide +kernel

private def box19025_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram2_run0 0 0 1 10 (128630928656924) true).map Grid.toRows)
private def box19025_9_gram2_right : Option (Grid 12) := box19025_9_gram2_rightRows.map Grid.ofRows
private theorem box19025_9_gram2_right_eq : splitChild? row19025Orientation.signs box19025_9_gram2_run0 0 0 1 10 (128630928656924) true = box19025_9_gram2_right := by decide +kernel

private def box19025_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram2_left.bind (run row19025Orientation.signs 32 0xa152a231a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5))).map Grid.toRows)
private def box19025_9_gram3_run0 : Option (Grid 12) := box19025_9_gram3_run0Rows.map Grid.ofRows
private theorem box19025_9_gram3_run0_eq : (box19025_9_gram2_left.bind (run row19025Orientation.signs 32 0xa152a231a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5)) = box19025_9_gram3_run0 := by decide +kernel

private theorem box19025_9_gram3_run : box19025_9_gram2_left.bind (run row19025Orientation.signs 32 0xa152a231a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5) = box19025_9_gram3_run0 :=
  box19025_9_gram3_run0_eq

def box19025_9_gram3 : Tree 12 := .close 32 0xa152a231a3b721a5ba73b352b2a1ba21a32121303210a3b7b3a7a2b5ba73b352a132b2a1ba21a32121303210a3b7b3a7b352a152b2a1ba21a3212130321021a5
private theorem box19025_9_gram3_checked : box19025_9_gram3.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box19025_9_gram3_run (by decide +kernel)

private def box19025_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051))).map Grid.toRows)
private def box19025_9_gram4_run0 : Option (Grid 12) := box19025_9_gram4_run0Rows.map Grid.ofRows
private theorem box19025_9_gram4_run0_eq : (box19025_9_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051)) = box19025_9_gram4_run0 := by decide +kernel

private theorem box19025_9_gram4_run : box19025_9_gram2_right.bind (run row19025Orientation.signs 2 0xba71a051) = box19025_9_gram4_run0 :=
  box19025_9_gram4_run0_eq

private def box19025_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram4_run0 0 0 3 10 (-65390616865061) false).map Grid.toRows)
private def box19025_9_gram4_left : Option (Grid 12) := box19025_9_gram4_leftRows.map Grid.ofRows
private theorem box19025_9_gram4_left_eq : splitChild? row19025Orientation.signs box19025_9_gram4_run0 0 0 3 10 (-65390616865061) false = box19025_9_gram4_left := by decide +kernel

private def box19025_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram4_run0 0 0 3 10 (-65390616865061) true).map Grid.toRows)
private def box19025_9_gram4_right : Option (Grid 12) := box19025_9_gram4_rightRows.map Grid.ofRows
private theorem box19025_9_gram4_right_eq : splitChild? row19025Orientation.signs box19025_9_gram4_run0 0 0 3 10 (-65390616865061) true = box19025_9_gram4_right := by decide +kernel

private def box19025_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram4_left.bind (run row19025Orientation.signs 32 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b2532153ba3270b1a031b310b210a2b532b5b1a581a5b2a381a3a1837183ba73a873b352b052b031b1a581a587b3b2a3a183b073b3a781a570a3a873a073a853a132))).map Grid.toRows)
private def box19025_9_gram5_run0 : Option (Grid 12) := box19025_9_gram5_run0Rows.map Grid.ofRows
private theorem box19025_9_gram5_run0_eq : (box19025_9_gram4_left.bind (run row19025Orientation.signs 32 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b2532153ba3270b1a031b310b210a2b532b5b1a581a5b2a381a3a1837183ba73a873b352b052b031b1a581a587b3b2a3a183b073b3a781a570a3a873a073a853a132)) = box19025_9_gram5_run0 := by decide +kernel

private def box19025_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram5_run0.bind (run row19025Orientation.signs 23 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b253))).map Grid.toRows)
private def box19025_9_gram5_run32 : Option (Grid 12) := box19025_9_gram5_run32Rows.map Grid.ofRows
private theorem box19025_9_gram5_run32_eq : (box19025_9_gram5_run0.bind (run row19025Orientation.signs 23 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b253)) = box19025_9_gram5_run32 := by decide +kernel

private theorem box19025_9_gram5_run : box19025_9_gram4_left.bind (run row19025Orientation.signs 55 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b2532153ba3270b1a031b310b210a2b532b5b1a581a5b2a381a3a1837183ba73a873b352b052b031b1a581a587b3b2a3a183b073b3a781a570a3a873a073a853a132) = box19025_9_gram5_run32 :=
  run_from_eq row19025Orientation.signs 32 23 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b2532153ba3270b1a031b310b210a2b532b5b1a581a5b2a381a3a1837183ba73a873b352b052b031b1a581a587b3b2a3a183b073b3a781a570a3a873a073a853a132 box19025_9_gram5_run0_eq (box19025_9_gram5_run32_eq)

def box19025_9_gram5 : Tree 12 := .close 55 0x60b880b6867360b263726072b05272b1b03172a02130321063b7b3a7a2b572b5b1a570a375837183ba73a073b2532153ba3270b1a031b310b210a2b532b5b1a581a5b2a381a3a1837183ba73a873b352b052b031b1a581a587b3b2a3a183b073b3a781a570a3a873a073a853a132
private theorem box19025_9_gram5_checked : box19025_9_gram5.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box19025_9_gram5_run (by decide +kernel)

private def box19025_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram4_right.bind (run row19025Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box19025_9_gram6_run0 : Option (Grid 12) := box19025_9_gram6_run0Rows.map Grid.ofRows
private theorem box19025_9_gram6_run0_eq : (box19025_9_gram4_right.bind (run row19025Orientation.signs 1 0x63a7)) = box19025_9_gram6_run0 := by decide +kernel

private theorem box19025_9_gram6_run : box19025_9_gram4_right.bind (run row19025Orientation.signs 1 0x63a7) = box19025_9_gram6_run0 :=
  box19025_9_gram6_run0_eq

private def box19025_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram6_run0 0 0 1 10 (168056585432382) false).map Grid.toRows)
private def box19025_9_gram6_left : Option (Grid 12) := box19025_9_gram6_leftRows.map Grid.ofRows
private theorem box19025_9_gram6_left_eq : splitChild? row19025Orientation.signs box19025_9_gram6_run0 0 0 1 10 (168056585432382) false = box19025_9_gram6_left := by decide +kernel

private def box19025_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram6_run0 0 0 1 10 (168056585432382) true).map Grid.toRows)
private def box19025_9_gram6_right : Option (Grid 12) := box19025_9_gram6_rightRows.map Grid.ofRows
private theorem box19025_9_gram6_right_eq : splitChild? row19025Orientation.signs box19025_9_gram6_run0 0 0 1 10 (168056585432382) true = box19025_9_gram6_right := by decide +kernel

private def box19025_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram6_left.bind (run row19025Orientation.signs 1 0xa051))).map Grid.toRows)
private def box19025_9_gram7_run0 : Option (Grid 12) := box19025_9_gram7_run0Rows.map Grid.ofRows
private theorem box19025_9_gram7_run0_eq : (box19025_9_gram6_left.bind (run row19025Orientation.signs 1 0xa051)) = box19025_9_gram7_run0 := by decide +kernel

private theorem box19025_9_gram7_run : box19025_9_gram6_left.bind (run row19025Orientation.signs 1 0xa051) = box19025_9_gram7_run0 :=
  box19025_9_gram7_run0_eq

private def box19025_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram7_run0 0 0 3 10 (-44354011863488) false).map Grid.toRows)
private def box19025_9_gram7_left : Option (Grid 12) := box19025_9_gram7_leftRows.map Grid.ofRows
private theorem box19025_9_gram7_left_eq : splitChild? row19025Orientation.signs box19025_9_gram7_run0 0 0 3 10 (-44354011863488) false = box19025_9_gram7_left := by decide +kernel

private def box19025_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram7_run0 0 0 3 10 (-44354011863488) true).map Grid.toRows)
private def box19025_9_gram7_right : Option (Grid 12) := box19025_9_gram7_rightRows.map Grid.ofRows
private theorem box19025_9_gram7_right_eq : splitChild? row19025Orientation.signs box19025_9_gram7_run0 0 0 3 10 (-44354011863488) true = box19025_9_gram7_right := by decide +kernel

private def box19025_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram7_left.bind (run row19025Orientation.signs 2 0x87b3b3a7))).map Grid.toRows)
private def box19025_9_gram8_run0 : Option (Grid 12) := box19025_9_gram8_run0Rows.map Grid.ofRows
private theorem box19025_9_gram8_run0_eq : (box19025_9_gram7_left.bind (run row19025Orientation.signs 2 0x87b3b3a7)) = box19025_9_gram8_run0 := by decide +kernel

private theorem box19025_9_gram8_run : box19025_9_gram7_left.bind (run row19025Orientation.signs 2 0x87b3b3a7) = box19025_9_gram8_run0 :=
  box19025_9_gram8_run0_eq

private def box19025_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram8_run0 0 0 1 10 (148343757044653) false).map Grid.toRows)
private def box19025_9_gram8_left : Option (Grid 12) := box19025_9_gram8_leftRows.map Grid.ofRows
private theorem box19025_9_gram8_left_eq : splitChild? row19025Orientation.signs box19025_9_gram8_run0 0 0 1 10 (148343757044653) false = box19025_9_gram8_left := by decide +kernel

private def box19025_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram8_run0 0 0 1 10 (148343757044653) true).map Grid.toRows)
private def box19025_9_gram8_right : Option (Grid 12) := box19025_9_gram8_rightRows.map Grid.ofRows
private theorem box19025_9_gram8_right_eq : splitChild? row19025Orientation.signs box19025_9_gram8_run0 0 0 1 10 (148343757044653) true = box19025_9_gram8_right := by decide +kernel

private def box19025_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram8_left.bind (run row19025Orientation.signs 32 0xb652653263b1321063b8b3a786b5b1a521a5b265ba73615265322130b310321063b8b3a7a2b5ba73b352b052b031867021303210b3a7b0a7b1a587b3b2a370a36052a051ba21502121303210b3a7b1a521a5ba21))).map Grid.toRows)
private def box19025_9_gram9_run0 : Option (Grid 12) := box19025_9_gram9_run0Rows.map Grid.ofRows
private theorem box19025_9_gram9_run0_eq : (box19025_9_gram8_left.bind (run row19025Orientation.signs 32 0xb652653263b1321063b8b3a786b5b1a521a5b265ba73615265322130b310321063b8b3a7a2b5ba73b352b052b031867021303210b3a7b0a7b1a587b3b2a370a36052a051ba21502121303210b3a7b1a521a5ba21)) = box19025_9_gram9_run0 := by decide +kernel

private def box19025_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram9_run0.bind (run row19025Orientation.signs 10 0xb652653263b1321063b8b3a786b5b1a521a5b265))).map Grid.toRows)
private def box19025_9_gram9_run32 : Option (Grid 12) := box19025_9_gram9_run32Rows.map Grid.ofRows
private theorem box19025_9_gram9_run32_eq : (box19025_9_gram9_run0.bind (run row19025Orientation.signs 10 0xb652653263b1321063b8b3a786b5b1a521a5b265)) = box19025_9_gram9_run32 := by decide +kernel

private theorem box19025_9_gram9_run : box19025_9_gram8_left.bind (run row19025Orientation.signs 42 0xb652653263b1321063b8b3a786b5b1a521a5b265ba73615265322130b310321063b8b3a7a2b5ba73b352b052b031867021303210b3a7b0a7b1a587b3b2a370a36052a051ba21502121303210b3a7b1a521a5ba21) = box19025_9_gram9_run32 :=
  run_from_eq row19025Orientation.signs 32 10 0xb652653263b1321063b8b3a786b5b1a521a5b265ba73615265322130b310321063b8b3a7a2b5ba73b352b052b031867021303210b3a7b0a7b1a587b3b2a370a36052a051ba21502121303210b3a7b1a521a5ba21 box19025_9_gram9_run0_eq (box19025_9_gram9_run32_eq)

def box19025_9_gram9 : Tree 12 := .close 42 0xb652653263b1321063b8b3a786b5b1a521a5b265ba73615265322130b310321063b8b3a7a2b5ba73b352b052b031867021303210b3a7b0a7b1a587b3b2a370a36052a051ba21502121303210b3a7b1a521a5ba21
private theorem box19025_9_gram9_checked : box19025_9_gram9.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box19025_9_gram9_run (by decide +kernel)

private def box19025_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram8_right.bind (run row19025Orientation.signs 30 0x50b2508280528532b03182a032a082b686b5a2b5b1a5b265ba73a8736532b31063b8b352b052b03132a08670b3a7b0a7b1a5b2a370a3ba71a051a031))).map Grid.toRows)
private def box19025_9_gram10_run0 : Option (Grid 12) := box19025_9_gram10_run0Rows.map Grid.ofRows
private theorem box19025_9_gram10_run0_eq : (box19025_9_gram8_right.bind (run row19025Orientation.signs 30 0x50b2508280528532b03182a032a082b686b5a2b5b1a5b265ba73a8736532b31063b8b352b052b03132a08670b3a7b0a7b1a5b2a370a3ba71a051a031)) = box19025_9_gram10_run0 := by decide +kernel

private theorem box19025_9_gram10_run : box19025_9_gram8_right.bind (run row19025Orientation.signs 30 0x50b2508280528532b03182a032a082b686b5a2b5b1a5b265ba73a8736532b31063b8b352b052b03132a08670b3a7b0a7b1a5b2a370a3ba71a051a031) = box19025_9_gram10_run0 :=
  box19025_9_gram10_run0_eq

def box19025_9_gram10 : Tree 12 := .close 30 0x50b2508280528532b03182a032a082b686b5a2b5b1a5b265ba73a8736532b31063b8b352b052b03132a08670b3a7b0a7b1a5b2a370a3ba71a051a031
private theorem box19025_9_gram10_checked : box19025_9_gram10.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box19025_9_gram10_run (by decide +kernel)

def box19025_9_gram8 : Tree 12 := .split 2 0x87b3b3a7 1 10 (148343757044653) box19025_9_gram9 box19025_9_gram10
private theorem box19025_9_gram8_checked : box19025_9_gram8.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box19025_9_gram8_run box19025_9_gram8_left_eq box19025_9_gram8_right_eq box19025_9_gram9_checked box19025_9_gram10_checked

private def box19025_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253))).map Grid.toRows)
private def box19025_9_gram11_run0 : Option (Grid 12) := box19025_9_gram11_run0Rows.map Grid.ofRows
private theorem box19025_9_gram11_run0_eq : (box19025_9_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253)) = box19025_9_gram11_run0 := by decide +kernel

private theorem box19025_9_gram11_run : box19025_9_gram7_right.bind (run row19025Orientation.signs 3 0xa853a873a253) = box19025_9_gram11_run0 :=
  box19025_9_gram11_run0_eq

private def box19025_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram11_run0 0 0 1 10 (148343757044653) false).map Grid.toRows)
private def box19025_9_gram11_left : Option (Grid 12) := box19025_9_gram11_leftRows.map Grid.ofRows
private theorem box19025_9_gram11_left_eq : splitChild? row19025Orientation.signs box19025_9_gram11_run0 0 0 1 10 (148343757044653) false = box19025_9_gram11_left := by decide +kernel

private def box19025_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19025Orientation.signs box19025_9_gram11_run0 0 0 1 10 (148343757044653) true).map Grid.toRows)
private def box19025_9_gram11_right : Option (Grid 12) := box19025_9_gram11_rightRows.map Grid.ofRows
private theorem box19025_9_gram11_right_eq : splitChild? row19025Orientation.signs box19025_9_gram11_run0 0 0 1 10 (148343757044653) true = box19025_9_gram11_right := by decide +kernel

private def box19025_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram11_left.bind (run row19025Orientation.signs 30 0x852082b686a382a36372a832502186a02130321063b8a6b7b3a782b672a321a3b35272b1b2a1ba2186a0723021303210a6b7b1a521a570a3a031ba21))).map Grid.toRows)
private def box19025_9_gram12_run0 : Option (Grid 12) := box19025_9_gram12_run0Rows.map Grid.ofRows
private theorem box19025_9_gram12_run0_eq : (box19025_9_gram11_left.bind (run row19025Orientation.signs 30 0x852082b686a382a36372a832502186a02130321063b8a6b7b3a782b672a321a3b35272b1b2a1ba2186a0723021303210a6b7b1a521a570a3a031ba21)) = box19025_9_gram12_run0 := by decide +kernel

private theorem box19025_9_gram12_run : box19025_9_gram11_left.bind (run row19025Orientation.signs 30 0x852082b686a382a36372a832502186a02130321063b8a6b7b3a782b672a321a3b35272b1b2a1ba2186a0723021303210a6b7b1a521a570a3a031ba21) = box19025_9_gram12_run0 :=
  box19025_9_gram12_run0_eq

def box19025_9_gram12 : Tree 12 := .close 30 0x852082b686a382a36372a832502186a02130321063b8a6b7b3a782b672a321a3b35272b1b2a1ba2186a0723021303210a6b7b1a521a570a3a031ba21
private theorem box19025_9_gram12_checked : box19025_9_gram12.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box19025_9_gram12_run (by decide +kernel)

private def box19025_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram11_right.bind (run row19025Orientation.signs 32 0x8053538250828052853282b686a36372a83272b132a063b882b682a372a3a2538253b35286a032a0a8406052b251a0515021213032a0a6b7b3a7b1a5ba71a051))).map Grid.toRows)
private def box19025_9_gram13_run0 : Option (Grid 12) := box19025_9_gram13_run0Rows.map Grid.ofRows
private theorem box19025_9_gram13_run0_eq : (box19025_9_gram11_right.bind (run row19025Orientation.signs 32 0x8053538250828052853282b686a36372a83272b132a063b882b682a372a3a2538253b35286a032a0a8406052b251a0515021213032a0a6b7b3a7b1a5ba71a051)) = box19025_9_gram13_run0 := by decide +kernel

private theorem box19025_9_gram13_run : box19025_9_gram11_right.bind (run row19025Orientation.signs 32 0x8053538250828052853282b686a36372a83272b132a063b882b682a372a3a2538253b35286a032a0a8406052b251a0515021213032a0a6b7b3a7b1a5ba71a051) = box19025_9_gram13_run0 :=
  box19025_9_gram13_run0_eq

def box19025_9_gram13 : Tree 12 := .close 32 0x8053538250828052853282b686a36372a83272b132a063b882b682a372a3a2538253b35286a032a0a8406052b251a0515021213032a0a6b7b3a7b1a5ba71a051
private theorem box19025_9_gram13_checked : box19025_9_gram13.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box19025_9_gram13_run (by decide +kernel)

def box19025_9_gram11 : Tree 12 := .split 3 0xa853a873a253 1 10 (148343757044653) box19025_9_gram12 box19025_9_gram13
private theorem box19025_9_gram11_checked : box19025_9_gram11.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box19025_9_gram11_run box19025_9_gram11_left_eq box19025_9_gram11_right_eq box19025_9_gram12_checked box19025_9_gram13_checked

def box19025_9_gram7 : Tree 12 := .split 1 0xa051 3 10 (-44354011863488) box19025_9_gram8 box19025_9_gram11
private theorem box19025_9_gram7_checked : box19025_9_gram7.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box19025_9_gram7_run box19025_9_gram7_left_eq box19025_9_gram7_right_eq box19025_9_gram8_checked box19025_9_gram11_checked

private def box19025_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram6_right.bind (run row19025Orientation.signs 32 0x312032a8a8b7a3b782b6217672b571a561a5ba658765b26565a375637263865363a2a632653276b1613063b8a6b786a3a873867363a260a276b1a84075ba63b8a6b761b7b3a761a7b3a5ba71a351a051a031))).map Grid.toRows)
private def box19025_9_gram14_run0 : Option (Grid 12) := box19025_9_gram14_run0Rows.map Grid.ofRows
private theorem box19025_9_gram14_run0_eq : (box19025_9_gram6_right.bind (run row19025Orientation.signs 32 0x312032a8a8b7a3b782b6217672b571a561a5ba658765b26565a375637263865363a2a632653276b1613063b8a6b786a3a873867363a260a276b1a84075ba63b8a6b761b7b3a761a7b3a5ba71a351a051a031)) = box19025_9_gram14_run0 := by decide +kernel

private def box19025_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19025_9_gram14_run0.bind (run row19025Orientation.signs 9 0x312032a8a8b7a3b782b6217672b571a561a5))).map Grid.toRows)
private def box19025_9_gram14_run32 : Option (Grid 12) := box19025_9_gram14_run32Rows.map Grid.ofRows
private theorem box19025_9_gram14_run32_eq : (box19025_9_gram14_run0.bind (run row19025Orientation.signs 9 0x312032a8a8b7a3b782b6217672b571a561a5)) = box19025_9_gram14_run32 := by decide +kernel

private theorem box19025_9_gram14_run : box19025_9_gram6_right.bind (run row19025Orientation.signs 41 0x312032a8a8b7a3b782b6217672b571a561a5ba658765b26565a375637263865363a2a632653276b1613063b8a6b786a3a873867363a260a276b1a84075ba63b8a6b761b7b3a761a7b3a5ba71a351a051a031) = box19025_9_gram14_run32 :=
  run_from_eq row19025Orientation.signs 32 9 0x312032a8a8b7a3b782b6217672b571a561a5ba658765b26565a375637263865363a2a632653276b1613063b8a6b786a3a873867363a260a276b1a84075ba63b8a6b761b7b3a761a7b3a5ba71a351a051a031 box19025_9_gram14_run0_eq (box19025_9_gram14_run32_eq)

def box19025_9_gram14 : Tree 12 := .close 41 0x312032a8a8b7a3b782b6217672b571a561a5ba658765b26565a375637263865363a2a632653276b1613063b8a6b786a3a873867363a260a276b1a84075ba63b8a6b761b7b3a761a7b3a5ba71a351a051a031
private theorem box19025_9_gram14_checked : box19025_9_gram14.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box19025_9_gram14_run (by decide +kernel)

def box19025_9_gram6 : Tree 12 := .split 1 0x63a7 1 10 (168056585432382) box19025_9_gram7 box19025_9_gram14
private theorem box19025_9_gram6_checked : box19025_9_gram6.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box19025_9_gram6_run box19025_9_gram6_left_eq box19025_9_gram6_right_eq box19025_9_gram7_checked box19025_9_gram14_checked

def box19025_9_gram4 : Tree 12 := .split 2 0xba71a051 3 10 (-65390616865061) box19025_9_gram5 box19025_9_gram6
private theorem box19025_9_gram4_checked : box19025_9_gram4.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box19025_9_gram4_run box19025_9_gram4_left_eq box19025_9_gram4_right_eq box19025_9_gram5_checked box19025_9_gram6_checked

def box19025_9_gram2 : Tree 12 := .split 17 0x3210213032102153a152605232102153502121303210215321303210215321303210 1 10 (128630928656924) box19025_9_gram3 box19025_9_gram4
private theorem box19025_9_gram2_checked : box19025_9_gram2.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box19025_9_gram2_run box19025_9_gram2_left_eq box19025_9_gram2_right_eq box19025_9_gram3_checked box19025_9_gram4_checked

def box19025_9_gram0 : Tree 12 := .split 21 0x215321303210215321303210215321303210215321303210215321303210a853215387b1814021303210 3 10 (-107463826868208) box19025_9_gram1 box19025_9_gram2
private theorem box19025_9_gram0_checked : box19025_9_gram0.checkToFrom row19025Orientation.signs (fun _ => false) box19025_9_start = true :=
  Tree.checkToFrom_split_eq box19025_9_gram0_run box19025_9_gram0_left_eq box19025_9_gram0_right_eq box19025_9_gram1_checked box19025_9_gram2_checked

def box19025_9 : CoherenceTree 12 := .box box19025_9_gram0

theorem box19025_9_checked : box19025_9.withAngles row19025Pattern row19025Orientation.signs row19025Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19025Pattern) (s := row19025Orientation.signs) (cuts := row19025Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19025_9_gram0)
    box19025_9_start_eq box19025_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
