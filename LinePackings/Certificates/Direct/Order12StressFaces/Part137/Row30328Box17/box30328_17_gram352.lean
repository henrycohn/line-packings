module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram351_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_17_gram352_run0 : Option (Grid 12) := box30328_17_gram352_run0Rows.map Grid.ofRows
private theorem box30328_17_gram352_run0_eq : (box30328_17_gram351_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_17_gram352_run0 := by decide +kernel

private theorem box30328_17_gram352_run : box30328_17_gram351_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_17_gram352_run0 :=
  box30328_17_gram352_run0_eq

private def box30328_17_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram352_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram352_left : Option (Grid 12) := box30328_17_gram352_leftRows.map Grid.ofRows
private theorem box30328_17_gram352_left_eq : splitChild? row30328Orientation.signs box30328_17_gram352_run0 0 0 0 5 (137985745758451) false = box30328_17_gram352_left := by decide +kernel

private def box30328_17_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram352_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram352_right : Option (Grid 12) := box30328_17_gram352_rightRows.map Grid.ofRows
private theorem box30328_17_gram352_right_eq : splitChild? row30328Orientation.signs box30328_17_gram352_run0 0 0 0 5 (137985745758451) true = box30328_17_gram352_right := by decide +kernel

private def box30328_17_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram352_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram353_run0 : Option (Grid 12) := box30328_17_gram353_run0Rows.map Grid.ofRows
private theorem box30328_17_gram353_run0_eq : (box30328_17_gram352_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram353_run0 := by decide +kernel

private theorem box30328_17_gram353_run : box30328_17_gram352_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram353_run0 :=
  box30328_17_gram353_run0_eq

private def box30328_17_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram353_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram353_left : Option (Grid 12) := box30328_17_gram353_leftRows.map Grid.ofRows
private theorem box30328_17_gram353_left_eq : splitChild? row30328Orientation.signs box30328_17_gram353_run0 0 0 0 7 (137985745758451) false = box30328_17_gram353_left := by decide +kernel

private def box30328_17_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram353_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram353_right : Option (Grid 12) := box30328_17_gram353_rightRows.map Grid.ofRows
private theorem box30328_17_gram353_right_eq : splitChild? row30328Orientation.signs box30328_17_gram353_run0 0 0 0 7 (137985745758451) true = box30328_17_gram353_right := by decide +kernel

private theorem box30328_17_gram354_run : box30328_17_gram353_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram353_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram353_left

private def box30328_17_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram353_left 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram354_left : Option (Grid 12) := box30328_17_gram354_leftRows.map Grid.ofRows
private theorem box30328_17_gram354_left_eq : splitChild? row30328Orientation.signs box30328_17_gram353_left 0 0 5 7 (-185622415560506) false = box30328_17_gram354_left := by decide +kernel

private def box30328_17_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram353_left 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram354_right : Option (Grid 12) := box30328_17_gram354_rightRows.map Grid.ofRows
private theorem box30328_17_gram354_right_eq : splitChild? row30328Orientation.signs box30328_17_gram353_left 0 0 5 7 (-185622415560506) true = box30328_17_gram354_right := by decide +kernel

private def box30328_17_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram354_left.bind (run row30328Orientation.signs 32 0x8520821080b68276807360738763637087508730763063b882b680b68653865065b063b865a2a6b08650b07365a2b052a6b0b3a0b2a06370b073b0526052b271a051b3a071a5b0a5ba756572a3726372a172a072b052b2715370327072507150))).map Grid.toRows)
private def box30328_17_gram355_run0 : Option (Grid 12) := box30328_17_gram355_run0Rows.map Grid.ofRows
private theorem box30328_17_gram355_run0_eq : (box30328_17_gram354_left.bind (run row30328Orientation.signs 32 0x8520821080b68276807360738763637087508730763063b882b680b68653865065b063b865a2a6b08650b07365a2b052a6b0b3a0b2a06370b073b0526052b271a051b3a071a5b0a5ba756572a3726372a172a072b052b2715370327072507150)) = box30328_17_gram355_run0 := by decide +kernel

private def box30328_17_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram355_run0.bind (run row30328Orientation.signs 16 0x8520821080b68276807360738763637087508730763063b882b680b686538650))).map Grid.toRows)
private def box30328_17_gram355_run32 : Option (Grid 12) := box30328_17_gram355_run32Rows.map Grid.ofRows
private theorem box30328_17_gram355_run32_eq : (box30328_17_gram355_run0.bind (run row30328Orientation.signs 16 0x8520821080b68276807360738763637087508730763063b882b680b686538650)) = box30328_17_gram355_run32 := by decide +kernel

private theorem box30328_17_gram355_run : box30328_17_gram354_left.bind (run row30328Orientation.signs 48 0x8520821080b68276807360738763637087508730763063b882b680b68653865065b063b865a2a6b08650b07365a2b052a6b0b3a0b2a06370b073b0526052b271a051b3a071a5b0a5ba756572a3726372a172a072b052b2715370327072507150) = box30328_17_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x8520821080b68276807360738763637087508730763063b882b680b68653865065b063b865a2a6b08650b07365a2b052a6b0b3a0b2a06370b073b0526052b271a051b3a071a5b0a5ba756572a3726372a172a072b052b2715370327072507150 box30328_17_gram355_run0_eq (box30328_17_gram355_run32_eq)

def box30328_17_gram355 : Tree 12 := .close 48 0x8520821080b68276807360738763637087508730763063b882b680b68653865065b063b865a2a6b08650b07365a2b052a6b0b3a0b2a06370b073b0526052b271a051b3a071a5b0a5ba756572a3726372a172a072b052b2715370327072507150
private theorem box30328_17_gram355_checked : box30328_17_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram355_run (by decide +kernel)

private def box30328_17_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram354_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram356_run0 : Option (Grid 12) := box30328_17_gram356_run0Rows.map Grid.ofRows
private theorem box30328_17_gram356_run0_eq : (box30328_17_gram354_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_17_gram356_run0 := by decide +kernel

private theorem box30328_17_gram356_run : box30328_17_gram354_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_17_gram356_run0 :=
  box30328_17_gram356_run0_eq

private def box30328_17_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram356_run0 0 0 0 5 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram356_left : Option (Grid 12) := box30328_17_gram356_leftRows.map Grid.ofRows
private theorem box30328_17_gram356_left_eq : splitChild? row30328Orientation.signs box30328_17_gram356_run0 0 0 0 5 (126464569001375) false = box30328_17_gram356_left := by decide +kernel

private def box30328_17_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram356_run0 0 0 0 5 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram356_right : Option (Grid 12) := box30328_17_gram356_rightRows.map Grid.ofRows
private theorem box30328_17_gram356_right_eq : splitChild? row30328Orientation.signs box30328_17_gram356_run0 0 0 0 5 (126464569001375) true = box30328_17_gram356_right := by decide +kernel

private def box30328_17_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram356_left.bind (run row30328Orientation.signs 32 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0b250b210a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_17_gram357_run0 : Option (Grid 12) := box30328_17_gram357_run0Rows.map Grid.ofRows
private theorem box30328_17_gram357_run0_eq : (box30328_17_gram356_left.bind (run row30328Orientation.signs 32 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0b250b210a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_17_gram357_run0 := by decide +kernel

private def box30328_17_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram357_run0.bind (run row30328Orientation.signs 32 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0))).map Grid.toRows)
private def box30328_17_gram357_run32 : Option (Grid 12) := box30328_17_gram357_run32Rows.map Grid.ofRows
private theorem box30328_17_gram357_run32_eq : (box30328_17_gram357_run0.bind (run row30328Orientation.signs 32 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0)) = box30328_17_gram357_run32 := by decide +kernel

private def box30328_17_gram357_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram357_run32.bind (run row30328Orientation.signs 24 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b25082307130))).map Grid.toRows)
private def box30328_17_gram357_run64 : Option (Grid 12) := box30328_17_gram357_run64Rows.map Grid.ofRows
private theorem box30328_17_gram357_run64_eq : (box30328_17_gram357_run32.bind (run row30328Orientation.signs 24 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b25082307130)) = box30328_17_gram357_run64 := by decide +kernel

private theorem box30328_17_gram357_run : box30328_17_gram356_left.bind (run row30328Orientation.signs 88 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0b250b210a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_17_gram357_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0b250b210a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_17_gram357_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0 box30328_17_gram357_run32_eq (box30328_17_gram357_run64_eq))

private def box30328_17_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram357_run64 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram357_left : Option (Grid 12) := box30328_17_gram357_leftRows.map Grid.ofRows
private theorem box30328_17_gram357_left_eq : splitChild? row30328Orientation.signs box30328_17_gram357_run64 0 0 0 7 (126464569001375) false = box30328_17_gram357_left := by decide +kernel

private def box30328_17_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram357_run64 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram357_right : Option (Grid 12) := box30328_17_gram357_rightRows.map Grid.ofRows
private theorem box30328_17_gram357_right_eq : splitChild? row30328Orientation.signs box30328_17_gram357_run64 0 0 0 7 (126464569001375) true = box30328_17_gram357_right := by decide +kernel

private def box30328_17_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram357_left.bind (run row30328Orientation.signs 12 0x8562652082b660b56583b073865382536372865053203210))).map Grid.toRows)
private def box30328_17_gram358_run0 : Option (Grid 12) := box30328_17_gram358_run0Rows.map Grid.ofRows
private theorem box30328_17_gram358_run0_eq : (box30328_17_gram357_left.bind (run row30328Orientation.signs 12 0x8562652082b660b56583b073865382536372865053203210)) = box30328_17_gram358_run0 := by decide +kernel

private theorem box30328_17_gram358_run : box30328_17_gram357_left.bind (run row30328Orientation.signs 12 0x8562652082b660b56583b073865382536372865053203210) = box30328_17_gram358_run0 :=
  box30328_17_gram358_run0_eq

def box30328_17_gram358 : Tree 12 := .close 12 0x8562652082b660b56583b073865382536372865053203210
private theorem box30328_17_gram358_checked : box30328_17_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram357_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram358_run (by decide +kernel)

private def box30328_17_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram357_right.bind (run row30328Orientation.signs 14 0x652060b565a36583b0738653a37263726052b3708650723053203210))).map Grid.toRows)
private def box30328_17_gram359_run0 : Option (Grid 12) := box30328_17_gram359_run0Rows.map Grid.ofRows
private theorem box30328_17_gram359_run0_eq : (box30328_17_gram357_right.bind (run row30328Orientation.signs 14 0x652060b565a36583b0738653a37263726052b3708650723053203210)) = box30328_17_gram359_run0 := by decide +kernel

private theorem box30328_17_gram359_run : box30328_17_gram357_right.bind (run row30328Orientation.signs 14 0x652060b565a36583b0738653a37263726052b3708650723053203210) = box30328_17_gram359_run0 :=
  box30328_17_gram359_run0_eq

def box30328_17_gram359 : Tree 12 := .close 14 0x652060b565a36583b0738653a37263726052b3708650723053203210
private theorem box30328_17_gram359_checked : box30328_17_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram357_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram359_run (by decide +kernel)

def box30328_17_gram357 : Tree 12 := .split 88 0x658380536372865031505310321063b880738753317286505310321072b571a580738753a17231726052b250823071305310321053b772b571a5b0733172a1b0b3a0b250321071a5b0736572a372a1723172a072a051b3a032a072b571a5a372a1723270b25072b571a5b073a1b0b3a0b250b210a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 0 7 (126464569001375) box30328_17_gram358 box30328_17_gram359
private theorem box30328_17_gram357_checked : box30328_17_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram356_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram357_run box30328_17_gram357_left_eq box30328_17_gram357_right_eq box30328_17_gram358_checked box30328_17_gram359_checked

private def box30328_17_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram356_right.bind (run row30328Orientation.signs 32 0x8073875365a0531053b7a0b571a53172a051a1b0b3a032a071a5b073a372b052a051a1b0b3a0b2a0a0b5b073b0526052b3a0b2a032a03120a0b5b0a56572a372b052327072502150))).map Grid.toRows)
private def box30328_17_gram360_run0 : Option (Grid 12) := box30328_17_gram360_run0Rows.map Grid.ofRows
private theorem box30328_17_gram360_run0_eq : (box30328_17_gram356_right.bind (run row30328Orientation.signs 32 0x8073875365a0531053b7a0b571a53172a051a1b0b3a032a071a5b073a372b052a051a1b0b3a0b2a0a0b5b073b0526052b3a0b2a032a03120a0b5b0a56572a372b052327072502150)) = box30328_17_gram360_run0 := by decide +kernel

private def box30328_17_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram360_run0.bind (run row30328Orientation.signs 4 0x8073875365a05310))).map Grid.toRows)
private def box30328_17_gram360_run32 : Option (Grid 12) := box30328_17_gram360_run32Rows.map Grid.ofRows
private theorem box30328_17_gram360_run32_eq : (box30328_17_gram360_run0.bind (run row30328Orientation.signs 4 0x8073875365a05310)) = box30328_17_gram360_run32 := by decide +kernel

private theorem box30328_17_gram360_run : box30328_17_gram356_right.bind (run row30328Orientation.signs 36 0x8073875365a0531053b7a0b571a53172a051a1b0b3a032a071a5b073a372b052a051a1b0b3a0b2a0a0b5b073b0526052b3a0b2a032a03120a0b5b0a56572a372b052327072502150) = box30328_17_gram360_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x8073875365a0531053b7a0b571a53172a051a1b0b3a032a071a5b073a372b052a051a1b0b3a0b2a0a0b5b073b0526052b3a0b2a032a03120a0b5b0a56572a372b052327072502150 box30328_17_gram360_run0_eq (box30328_17_gram360_run32_eq)

private def box30328_17_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram360_run32 0 0 0 7 (126464569001375) false).map Grid.toRows)
private def box30328_17_gram360_left : Option (Grid 12) := box30328_17_gram360_leftRows.map Grid.ofRows
private theorem box30328_17_gram360_left_eq : splitChild? row30328Orientation.signs box30328_17_gram360_run32 0 0 0 7 (126464569001375) false = box30328_17_gram360_left := by decide +kernel

private def box30328_17_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram360_run32 0 0 0 7 (126464569001375) true).map Grid.toRows)
private def box30328_17_gram360_right : Option (Grid 12) := box30328_17_gram360_rightRows.map Grid.ofRows
private theorem box30328_17_gram360_right_eq : splitChild? row30328Orientation.signs box30328_17_gram360_run32 0 0 0 7 (126464569001375) true = box30328_17_gram360_right := by decide +kernel

private def box30328_17_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram360_left.bind (run row30328Orientation.signs 27 0x7063605263b86583865363728650531065b065a032a03170713063b8a3723172a0726052a6b072a032a08650b0736572a372a07272a0))).map Grid.toRows)
private def box30328_17_gram361_run0 : Option (Grid 12) := box30328_17_gram361_run0Rows.map Grid.ofRows
private theorem box30328_17_gram361_run0_eq : (box30328_17_gram360_left.bind (run row30328Orientation.signs 27 0x7063605263b86583865363728650531065b065a032a03170713063b8a3723172a0726052a6b072a032a08650b0736572a372a07272a0)) = box30328_17_gram361_run0 := by decide +kernel

private theorem box30328_17_gram361_run : box30328_17_gram360_left.bind (run row30328Orientation.signs 27 0x7063605263b86583865363728650531065b065a032a03170713063b8a3723172a0726052a6b072a032a08650b0736572a372a07272a0) = box30328_17_gram361_run0 :=
  box30328_17_gram361_run0_eq

def box30328_17_gram361 : Tree 12 := .close 27 0x7063605263b86583865363728650531065b065a032a03170713063b8a3723172a0726052a6b072a032a08650b0736572a372a07272a0
private theorem box30328_17_gram361_checked : box30328_17_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram360_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram361_run (by decide +kernel)

private def box30328_17_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram360_right.bind (run row30328Orientation.signs 20 0x763063b8865363725372605265b065a08650321063b8b073a0738073657231726072865072507230))).map Grid.toRows)
private def box30328_17_gram362_run0 : Option (Grid 12) := box30328_17_gram362_run0Rows.map Grid.ofRows
private theorem box30328_17_gram362_run0_eq : (box30328_17_gram360_right.bind (run row30328Orientation.signs 20 0x763063b8865363725372605265b065a08650321063b8b073a0738073657231726072865072507230)) = box30328_17_gram362_run0 := by decide +kernel

private theorem box30328_17_gram362_run : box30328_17_gram360_right.bind (run row30328Orientation.signs 20 0x763063b8865363725372605265b065a08650321063b8b073a0738073657231726072865072507230) = box30328_17_gram362_run0 :=
  box30328_17_gram362_run0_eq

def box30328_17_gram362 : Tree 12 := .close 20 0x763063b8865363725372605265b065a08650321063b8b073a0738073657231726072865072507230
private theorem box30328_17_gram362_checked : box30328_17_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram360_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram362_run (by decide +kernel)

def box30328_17_gram360 : Tree 12 := .split 36 0x8073875365a0531053b7a0b571a53172a051a1b0b3a032a071a5b073a372b052a051a1b0b3a0b2a0a0b5b073b0526052b3a0b2a032a03120a0b5b0a56572a372b052327072502150 0 7 (126464569001375) box30328_17_gram361 box30328_17_gram362
private theorem box30328_17_gram360_checked : box30328_17_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram356_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram360_run box30328_17_gram360_left_eq box30328_17_gram360_right_eq box30328_17_gram361_checked box30328_17_gram362_checked

def box30328_17_gram356 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (126464569001375) box30328_17_gram357 box30328_17_gram360
private theorem box30328_17_gram356_checked : box30328_17_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram354_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram356_run box30328_17_gram356_left_eq box30328_17_gram356_right_eq box30328_17_gram357_checked box30328_17_gram360_checked

def box30328_17_gram354 : Tree 12 := .split 0 0x0 5 7 (-185622415560506) box30328_17_gram355 box30328_17_gram356
private theorem box30328_17_gram354_checked : box30328_17_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram353_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram354_run box30328_17_gram354_left_eq box30328_17_gram354_right_eq box30328_17_gram355_checked box30328_17_gram356_checked

private def box30328_17_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram353_right.bind (run row30328Orientation.signs 31 0x763063b8865365a0b3a053a08670873063b880b6b0526052b271b3a086507120b2a7b0a7b0a5a07380736572a37263725372a07260727152327072507230))).map Grid.toRows)
private def box30328_17_gram363_run0 : Option (Grid 12) := box30328_17_gram363_run0Rows.map Grid.ofRows
private theorem box30328_17_gram363_run0_eq : (box30328_17_gram353_right.bind (run row30328Orientation.signs 31 0x763063b8865365a0b3a053a08670873063b880b6b0526052b271b3a086507120b2a7b0a7b0a5a07380736572a37263725372a07260727152327072507230)) = box30328_17_gram363_run0 := by decide +kernel

private theorem box30328_17_gram363_run : box30328_17_gram353_right.bind (run row30328Orientation.signs 31 0x763063b8865365a0b3a053a08670873063b880b6b0526052b271b3a086507120b2a7b0a7b0a5a07380736572a37263725372a07260727152327072507230) = box30328_17_gram363_run0 :=
  box30328_17_gram363_run0_eq

def box30328_17_gram363 : Tree 12 := .close 31 0x763063b8865365a0b3a053a08670873063b880b6b0526052b271b3a086507120b2a7b0a7b0a5a07380736572a37263725372a07260727152327072507230
private theorem box30328_17_gram363_checked : box30328_17_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram353_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram363_run (by decide +kernel)

def box30328_17_gram353 : Tree 12 := .split 1 0x2150 0 7 (137985745758451) box30328_17_gram354 box30328_17_gram363
private theorem box30328_17_gram353_checked : box30328_17_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram353_run box30328_17_gram353_left_eq box30328_17_gram353_right_eq box30328_17_gram354_checked box30328_17_gram363_checked

private def box30328_17_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram352_right.bind (run row30328Orientation.signs 7 0x637232a0a0b5a372b05232707250))).map Grid.toRows)
private def box30328_17_gram364_run0 : Option (Grid 12) := box30328_17_gram364_run0Rows.map Grid.ofRows
private theorem box30328_17_gram364_run0_eq : (box30328_17_gram352_right.bind (run row30328Orientation.signs 7 0x637232a0a0b5a372b05232707250)) = box30328_17_gram364_run0 := by decide +kernel

private theorem box30328_17_gram364_run : box30328_17_gram352_right.bind (run row30328Orientation.signs 7 0x637232a0a0b5a372b05232707250) = box30328_17_gram364_run0 :=
  box30328_17_gram364_run0_eq

private def box30328_17_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram364_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram364_left : Option (Grid 12) := box30328_17_gram364_leftRows.map Grid.ofRows
private theorem box30328_17_gram364_left_eq : splitChild? row30328Orientation.signs box30328_17_gram364_run0 0 0 0 7 (137985745758451) false = box30328_17_gram364_left := by decide +kernel

private def box30328_17_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram364_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram364_right : Option (Grid 12) := box30328_17_gram364_rightRows.map Grid.ofRows
private theorem box30328_17_gram364_right_eq : splitChild? row30328Orientation.signs box30328_17_gram364_run0 0 0 0 7 (137985745758451) true = box30328_17_gram364_right := by decide +kernel

private def box30328_17_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram364_left.bind (run row30328Orientation.signs 2 0xa3727250))).map Grid.toRows)
private def box30328_17_gram365_run0 : Option (Grid 12) := box30328_17_gram365_run0Rows.map Grid.ofRows
private theorem box30328_17_gram365_run0_eq : (box30328_17_gram364_left.bind (run row30328Orientation.signs 2 0xa3727250)) = box30328_17_gram365_run0 := by decide +kernel

private theorem box30328_17_gram365_run : box30328_17_gram364_left.bind (run row30328Orientation.signs 2 0xa3727250) = box30328_17_gram365_run0 :=
  box30328_17_gram365_run0_eq

private def box30328_17_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram365_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram365_left : Option (Grid 12) := box30328_17_gram365_leftRows.map Grid.ofRows
private theorem box30328_17_gram365_left_eq : splitChild? row30328Orientation.signs box30328_17_gram365_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram365_left := by decide +kernel

private def box30328_17_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram365_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram365_right : Option (Grid 12) := box30328_17_gram365_rightRows.map Grid.ofRows
private theorem box30328_17_gram365_right_eq : splitChild? row30328Orientation.signs box30328_17_gram365_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram365_right := by decide +kernel

private def box30328_17_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram365_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram366_run0 : Option (Grid 12) := box30328_17_gram366_run0Rows.map Grid.ofRows
private theorem box30328_17_gram366_run0_eq : (box30328_17_gram365_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram366_run0 := by decide +kernel

private theorem box30328_17_gram366_run : box30328_17_gram365_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram366_run0 :=
  box30328_17_gram366_run0_eq

def box30328_17_gram366 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram366_checked : box30328_17_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram366_run (by decide +kernel)

private def box30328_17_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram365_right.bind (run row30328Orientation.signs 22 0xa6b0a1b086a0b2a032a0a853a672a37232a053b7b3a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572))).map Grid.toRows)
private def box30328_17_gram367_run0 : Option (Grid 12) := box30328_17_gram367_run0Rows.map Grid.ofRows
private theorem box30328_17_gram367_run0_eq : (box30328_17_gram365_right.bind (run row30328Orientation.signs 22 0xa6b0a1b086a0b2a032a0a853a672a37232a053b7b3a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572)) = box30328_17_gram367_run0 := by decide +kernel

private theorem box30328_17_gram367_run : box30328_17_gram365_right.bind (run row30328Orientation.signs 22 0xa6b0a1b086a0b2a032a0a853a672a37232a053b7b3a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572) = box30328_17_gram367_run0 :=
  box30328_17_gram367_run0_eq

private def box30328_17_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram367_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram367_left : Option (Grid 12) := box30328_17_gram367_leftRows.map Grid.ofRows
private theorem box30328_17_gram367_left_eq : splitChild? row30328Orientation.signs box30328_17_gram367_run0 0 0 0 5 (149506922515527) false = box30328_17_gram367_left := by decide +kernel

private def box30328_17_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram367_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram367_right : Option (Grid 12) := box30328_17_gram367_rightRows.map Grid.ofRows
private theorem box30328_17_gram367_right_eq : splitChild? row30328Orientation.signs box30328_17_gram367_run0 0 0 0 5 (149506922515527) true = box30328_17_gram367_right := by decide +kernel

private def box30328_17_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram367_left.bind (run row30328Orientation.signs 32 0x763063b860738653605263b86583865063b853b78073875365b065a0b3a06370865053b7a3726052a6b065a0b3a032a0a0b5b0a5807387536572a372b052a05153707250))).map Grid.toRows)
private def box30328_17_gram368_run0 : Option (Grid 12) := box30328_17_gram368_run0Rows.map Grid.ofRows
private theorem box30328_17_gram368_run0_eq : (box30328_17_gram367_left.bind (run row30328Orientation.signs 32 0x763063b860738653605263b86583865063b853b78073875365b065a0b3a06370865053b7a3726052a6b065a0b3a032a0a0b5b0a5807387536572a372b052a05153707250)) = box30328_17_gram368_run0 := by decide +kernel

private def box30328_17_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram368_run0.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_17_gram368_run32 : Option (Grid 12) := box30328_17_gram368_run32Rows.map Grid.ofRows
private theorem box30328_17_gram368_run32_eq : (box30328_17_gram368_run0.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_17_gram368_run32 := by decide +kernel

private theorem box30328_17_gram368_run : box30328_17_gram367_left.bind (run row30328Orientation.signs 34 0x763063b860738653605263b86583865063b853b78073875365b065a0b3a06370865053b7a3726052a6b065a0b3a032a0a0b5b0a5807387536572a372b052a05153707250) = box30328_17_gram368_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x763063b860738653605263b86583865063b853b78073875365b065a0b3a06370865053b7a3726052a6b065a0b3a032a0a0b5b0a5807387536572a372b052a05153707250 box30328_17_gram368_run0_eq (box30328_17_gram368_run32_eq)

def box30328_17_gram368 : Tree 12 := .close 34 0x763063b860738653605263b86583865063b853b78073875365b065a0b3a06370865053b7a3726052a6b065a0b3a032a0a0b5b0a5807387536572a372b052a05153707250
private theorem box30328_17_gram368_checked : box30328_17_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram367_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram368_run (by decide +kernel)

private def box30328_17_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram367_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram369_run0 : Option (Grid 12) := box30328_17_gram369_run0Rows.map Grid.ofRows
private theorem box30328_17_gram369_run0_eq : (box30328_17_gram367_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram369_run0 := by decide +kernel

private theorem box30328_17_gram369_run : box30328_17_gram367_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram369_run0 :=
  box30328_17_gram369_run0_eq

def box30328_17_gram369 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram369_checked : box30328_17_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram367_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram369_run (by decide +kernel)

def box30328_17_gram367 : Tree 12 := .split 22 0xa6b0a1b086a0b2a032a0a853a672a37232a053b7b3a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572 0 5 (149506922515527) box30328_17_gram368 box30328_17_gram369
private theorem box30328_17_gram367_checked : box30328_17_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram365_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram367_run box30328_17_gram367_left_eq box30328_17_gram367_right_eq box30328_17_gram368_checked box30328_17_gram369_checked

def box30328_17_gram365 : Tree 12 := .split 2 0xa3727250 5 7 (-185622415560506) box30328_17_gram366 box30328_17_gram367
private theorem box30328_17_gram365_checked : box30328_17_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram364_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram365_run box30328_17_gram365_left_eq box30328_17_gram365_right_eq box30328_17_gram366_checked box30328_17_gram367_checked

private def box30328_17_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram364_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram370_run0 : Option (Grid 12) := box30328_17_gram370_run0Rows.map Grid.ofRows
private theorem box30328_17_gram370_run0_eq : (box30328_17_gram364_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram370_run0 := by decide +kernel

private theorem box30328_17_gram370_run : box30328_17_gram364_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram370_run0 :=
  box30328_17_gram370_run0_eq

def box30328_17_gram370 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram370_checked : box30328_17_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram364_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram370_run (by decide +kernel)

def box30328_17_gram364 : Tree 12 := .split 7 0x637232a0a0b5a372b05232707250 0 7 (137985745758451) box30328_17_gram365 box30328_17_gram370
private theorem box30328_17_gram364_checked : box30328_17_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram352_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram364_run box30328_17_gram364_left_eq box30328_17_gram364_right_eq box30328_17_gram365_checked box30328_17_gram370_checked

def box30328_17_gram352 : Tree 12 := .split 2 0xb2a5ba75 0 5 (137985745758451) box30328_17_gram353 box30328_17_gram364
theorem box30328_17_gram352_checked : box30328_17_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram351_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram352_run box30328_17_gram352_left_eq box30328_17_gram352_right_eq box30328_17_gram353_checked box30328_17_gram364_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
