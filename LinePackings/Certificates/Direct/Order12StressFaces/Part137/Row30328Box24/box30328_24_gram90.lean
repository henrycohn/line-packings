module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram89_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_24_gram90_run0 : Option (Grid 12) := box30328_24_gram90_run0Rows.map Grid.ofRows
private theorem box30328_24_gram90_run0_eq : (box30328_24_gram89_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_24_gram90_run0 := by decide +kernel

private theorem box30328_24_gram90_run : box30328_24_gram89_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_24_gram90_run0 :=
  box30328_24_gram90_run0_eq

private def box30328_24_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram90_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram90_left : Option (Grid 12) := box30328_24_gram90_leftRows.map Grid.ofRows
private theorem box30328_24_gram90_left_eq : splitChild? row30328Orientation.signs box30328_24_gram90_run0 0 0 0 5 (94769787918475) false = box30328_24_gram90_left := by decide +kernel

private def box30328_24_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram90_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram90_right : Option (Grid 12) := box30328_24_gram90_rightRows.map Grid.ofRows
private theorem box30328_24_gram90_right_eq : splitChild? row30328Orientation.signs box30328_24_gram90_run0 0 0 0 5 (94769787918475) true = box30328_24_gram90_right := by decide +kernel

private def box30328_24_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram90_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_24_gram91_run0 : Option (Grid 12) := box30328_24_gram91_run0Rows.map Grid.ofRows
private theorem box30328_24_gram91_run0_eq : (box30328_24_gram90_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram91_run0 := by decide +kernel

private theorem box30328_24_gram91_run : box30328_24_gram90_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram91_run0 :=
  box30328_24_gram91_run0_eq

private def box30328_24_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram91_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram91_left : Option (Grid 12) := box30328_24_gram91_leftRows.map Grid.ofRows
private theorem box30328_24_gram91_left_eq : splitChild? row30328Orientation.signs box30328_24_gram91_run0 0 0 0 7 (140224205541154) false = box30328_24_gram91_left := by decide +kernel

private def box30328_24_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram91_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram91_right : Option (Grid 12) := box30328_24_gram91_rightRows.map Grid.ofRows
private theorem box30328_24_gram91_right_eq : splitChild? row30328Orientation.signs box30328_24_gram91_run0 0 0 0 7 (140224205541154) true = box30328_24_gram91_right := by decide +kernel

private def box30328_24_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram91_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_24_gram92_run0 : Option (Grid 12) := box30328_24_gram92_run0Rows.map Grid.ofRows
private theorem box30328_24_gram92_run0_eq : (box30328_24_gram91_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_24_gram92_run0 := by decide +kernel

private theorem box30328_24_gram92_run : box30328_24_gram91_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_24_gram92_run0 :=
  box30328_24_gram92_run0_eq

private def box30328_24_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram92_run0 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram92_left : Option (Grid 12) := box30328_24_gram92_leftRows.map Grid.ofRows
private theorem box30328_24_gram92_left_eq : splitChild? row30328Orientation.signs box30328_24_gram92_run0 0 0 5 7 (-187768606334403) false = box30328_24_gram92_left := by decide +kernel

private def box30328_24_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram92_run0 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram92_right : Option (Grid 12) := box30328_24_gram92_rightRows.map Grid.ofRows
private theorem box30328_24_gram92_right_eq : splitChild? row30328Orientation.signs box30328_24_gram92_run0 0 0 5 7 (-187768606334403) true = box30328_24_gram92_right := by decide +kernel

private def box30328_24_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram92_left.bind (run row30328Orientation.signs 32 0x706360727062637072607630632060736372321063b872b531a586b0a1b0b3a086508053b052605265b053203120b21053b7b073b3a032a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram93_run0 : Option (Grid 12) := box30328_24_gram93_run0Rows.map Grid.ofRows
private theorem box30328_24_gram93_run0_eq : (box30328_24_gram92_left.bind (run row30328Orientation.signs 32 0x706360727062637072607630632060736372321063b872b531a586b0a1b0b3a086508053b052605265b053203120b21053b7b073b3a032a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75)) = box30328_24_gram93_run0 := by decide +kernel

private def box30328_24_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram93_run0.bind (run row30328Orientation.signs 7 0x7063607270626370726076306320))).map Grid.toRows)
private def box30328_24_gram93_run32 : Option (Grid 12) := box30328_24_gram93_run32Rows.map Grid.ofRows
private theorem box30328_24_gram93_run32_eq : (box30328_24_gram93_run0.bind (run row30328Orientation.signs 7 0x7063607270626370726076306320)) = box30328_24_gram93_run32 := by decide +kernel

private theorem box30328_24_gram93_run : box30328_24_gram92_left.bind (run row30328Orientation.signs 39 0x706360727062637072607630632060736372321063b872b531a586b0a1b0b3a086508053b052605265b053203120b21053b7b073b3a032a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75) = box30328_24_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x706360727062637072607630632060736372321063b872b531a586b0a1b0b3a086508053b052605265b053203120b21053b7b073b3a032a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75 box30328_24_gram93_run0_eq (box30328_24_gram93_run32_eq)

def box30328_24_gram93 : Tree 12 := .close 39 0x706360727062637072607630632060736372321063b872b531a586b0a1b0b3a086508053b052605265b053203120b21053b7b073b3a032a0b073b3a2a372a0726072b0523270b2a772b5b2a5ba75
private theorem box30328_24_gram93_checked : box30328_24_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram93_run (by decide +kernel)

private def box30328_24_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram92_right.bind (run row30328Orientation.signs 9 0xb3a76572a372a0726072327072b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram94_run0 : Option (Grid 12) := box30328_24_gram94_run0Rows.map Grid.ofRows
private theorem box30328_24_gram94_run0_eq : (box30328_24_gram92_right.bind (run row30328Orientation.signs 9 0xb3a76572a372a0726072327072b5b2a5ba75)) = box30328_24_gram94_run0 := by decide +kernel

private theorem box30328_24_gram94_run : box30328_24_gram92_right.bind (run row30328Orientation.signs 9 0xb3a76572a372a0726072327072b5b2a5ba75) = box30328_24_gram94_run0 :=
  box30328_24_gram94_run0_eq

private def box30328_24_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram94_run0 0 0 0 5 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram94_left : Option (Grid 12) := box30328_24_gram94_leftRows.map Grid.ofRows
private theorem box30328_24_gram94_left_eq : splitChild? row30328Orientation.signs box30328_24_gram94_run0 0 0 0 5 (83406183512805) false = box30328_24_gram94_left := by decide +kernel

private def box30328_24_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram94_run0 0 0 0 5 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram94_right : Option (Grid 12) := box30328_24_gram94_rightRows.map Grid.ofRows
private theorem box30328_24_gram94_right_eq : splitChild? row30328Orientation.signs box30328_24_gram94_run0 0 0 0 5 (83406183512805) true = box30328_24_gram94_right := by decide +kernel

private def box30328_24_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram94_left.bind (run row30328Orientation.signs 8 0x805353b7b3a0b073b3a0b073b0525320))).map Grid.toRows)
private def box30328_24_gram95_run0 : Option (Grid 12) := box30328_24_gram95_run0Rows.map Grid.ofRows
private theorem box30328_24_gram95_run0_eq : (box30328_24_gram94_left.bind (run row30328Orientation.signs 8 0x805353b7b3a0b073b3a0b073b0525320)) = box30328_24_gram95_run0 := by decide +kernel

private theorem box30328_24_gram95_run : box30328_24_gram94_left.bind (run row30328Orientation.signs 8 0x805353b7b3a0b073b3a0b073b0525320) = box30328_24_gram95_run0 :=
  box30328_24_gram95_run0_eq

private def box30328_24_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram95_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram95_left : Option (Grid 12) := box30328_24_gram95_leftRows.map Grid.ofRows
private theorem box30328_24_gram95_left_eq : splitChild? row30328Orientation.signs box30328_24_gram95_run0 0 0 0 7 (128860601135484) false = box30328_24_gram95_left := by decide +kernel

private def box30328_24_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram95_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram95_right : Option (Grid 12) := box30328_24_gram95_rightRows.map Grid.ofRows
private theorem box30328_24_gram95_right_eq : splitChild? row30328Orientation.signs box30328_24_gram95_run0 0 0 0 7 (128860601135484) true = box30328_24_gram95_right := by decide +kernel

private def box30328_24_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram95_left.bind (run row30328Orientation.signs 6 0xb750b0a570a5a075a0727250))).map Grid.toRows)
private def box30328_24_gram96_run0 : Option (Grid 12) := box30328_24_gram96_run0Rows.map Grid.ofRows
private theorem box30328_24_gram96_run0_eq : (box30328_24_gram95_left.bind (run row30328Orientation.signs 6 0xb750b0a570a5a075a0727250)) = box30328_24_gram96_run0 := by decide +kernel

private theorem box30328_24_gram96_run : box30328_24_gram95_left.bind (run row30328Orientation.signs 6 0xb750b0a570a5a075a0727250) = box30328_24_gram96_run0 :=
  box30328_24_gram96_run0_eq

def box30328_24_gram96 : Tree 12 := .close 6 0xb750b0a570a5a075a0727250
private theorem box30328_24_gram96_checked : box30328_24_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram95_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram96_run (by decide +kernel)

private def box30328_24_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram95_right.bind (run row30328Orientation.signs 32 0x856086508530653063b860b853b780b6b073865380536072b052605265b0b3a0b2a072a06370532063b853b7b3a7b2a7b0a5b073a073b3a2a372a07260723270865072507230))).map Grid.toRows)
private def box30328_24_gram97_run0 : Option (Grid 12) := box30328_24_gram97_run0Rows.map Grid.ofRows
private theorem box30328_24_gram97_run0_eq : (box30328_24_gram95_right.bind (run row30328Orientation.signs 32 0x856086508530653063b860b853b780b6b073865380536072b052605265b0b3a0b2a072a06370532063b853b7b3a7b2a7b0a5b073a073b3a2a372a07260723270865072507230)) = box30328_24_gram97_run0 := by decide +kernel

private def box30328_24_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram97_run0.bind (run row30328Orientation.signs 3 0x856086508530))).map Grid.toRows)
private def box30328_24_gram97_run32 : Option (Grid 12) := box30328_24_gram97_run32Rows.map Grid.ofRows
private theorem box30328_24_gram97_run32_eq : (box30328_24_gram97_run0.bind (run row30328Orientation.signs 3 0x856086508530)) = box30328_24_gram97_run32 := by decide +kernel

private theorem box30328_24_gram97_run : box30328_24_gram95_right.bind (run row30328Orientation.signs 35 0x856086508530653063b860b853b780b6b073865380536072b052605265b0b3a0b2a072a06370532063b853b7b3a7b2a7b0a5b073a073b3a2a372a07260723270865072507230) = box30328_24_gram97_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x856086508530653063b860b853b780b6b073865380536072b052605265b0b3a0b2a072a06370532063b853b7b3a7b2a7b0a5b073a073b3a2a372a07260723270865072507230 box30328_24_gram97_run0_eq (box30328_24_gram97_run32_eq)

def box30328_24_gram97 : Tree 12 := .close 35 0x856086508530653063b860b853b780b6b073865380536072b052605265b0b3a0b2a072a06370532063b853b7b3a7b2a7b0a5b073a073b3a2a372a07260723270865072507230
private theorem box30328_24_gram97_checked : box30328_24_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram95_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram97_run (by decide +kernel)

def box30328_24_gram95 : Tree 12 := .split 8 0x805353b7b3a0b073b3a0b073b0525320 0 7 (128860601135484) box30328_24_gram96 box30328_24_gram97
private theorem box30328_24_gram95_checked : box30328_24_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram95_run box30328_24_gram95_left_eq box30328_24_gram95_right_eq box30328_24_gram96_checked box30328_24_gram97_checked

private def box30328_24_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram94_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_24_gram98_run0 : Option (Grid 12) := box30328_24_gram98_run0Rows.map Grid.ofRows
private theorem box30328_24_gram98_run0_eq : (box30328_24_gram94_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_24_gram98_run0 := by decide +kernel

private theorem box30328_24_gram98_run : box30328_24_gram94_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_24_gram98_run0 :=
  box30328_24_gram98_run0_eq

private def box30328_24_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram98_run0 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram98_left : Option (Grid 12) := box30328_24_gram98_leftRows.map Grid.ofRows
private theorem box30328_24_gram98_left_eq : splitChild? row30328Orientation.signs box30328_24_gram98_run0 0 0 0 7 (128860601135484) false = box30328_24_gram98_left := by decide +kernel

private def box30328_24_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram98_run0 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram98_right : Option (Grid 12) := box30328_24_gram98_rightRows.map Grid.ofRows
private theorem box30328_24_gram98_right_eq : splitChild? row30328Orientation.signs box30328_24_gram98_run0 0 0 0 7 (128860601135484) true = box30328_24_gram98_right := by decide +kernel

private def box30328_24_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram98_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b772b58653b35265b0b250315053203120b210321063b853b731b771a5b073b3a063708650a12071203120b073b3a2a372a072607232707250))).map Grid.toRows)
private def box30328_24_gram99_run0 : Option (Grid 12) := box30328_24_gram99_run0Rows.map Grid.ofRows
private theorem box30328_24_gram99_run0_eq : (box30328_24_gram98_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b772b58653b35265b0b250315053203120b210321063b853b731b771a5b073b3a063708650a12071203120b073b3a2a372a072607232707250)) = box30328_24_gram99_run0 := by decide +kernel

private def box30328_24_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram99_run0.bind (run row30328Orientation.signs 4 0x8653637276326532))).map Grid.toRows)
private def box30328_24_gram99_run32 : Option (Grid 12) := box30328_24_gram99_run32Rows.map Grid.ofRows
private theorem box30328_24_gram99_run32_eq : (box30328_24_gram99_run0.bind (run row30328Orientation.signs 4 0x8653637276326532)) = box30328_24_gram99_run32 := by decide +kernel

private theorem box30328_24_gram99_run : box30328_24_gram98_left.bind (run row30328Orientation.signs 36 0x86536372763265325320321063b853b772b58653b35265b0b250315053203120b210321063b853b731b771a5b073b3a063708650a12071203120b073b3a2a372a072607232707250) = box30328_24_gram99_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x86536372763265325320321063b853b772b58653b35265b0b250315053203120b210321063b853b731b771a5b073b3a063708650a12071203120b073b3a2a372a072607232707250 box30328_24_gram99_run0_eq (box30328_24_gram99_run32_eq)

def box30328_24_gram99 : Tree 12 := .close 36 0x86536372763265325320321063b853b772b58653b35265b0b250315053203120b210321063b853b731b771a5b073b3a063708650a12071203120b073b3a2a372a072607232707250
private theorem box30328_24_gram99_checked : box30328_24_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram98_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram99_run (by decide +kernel)

private def box30328_24_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram98_right.bind (run row30328Orientation.signs 32 0x508660856583865380536372607265b05310321063b853b731b771a5b073b052b3a072a08650a12071203120b210b275b073a0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_24_gram100_run0 : Option (Grid 12) := box30328_24_gram100_run0Rows.map Grid.ofRows
private theorem box30328_24_gram100_run0_eq : (box30328_24_gram98_right.bind (run row30328Orientation.signs 32 0x508660856583865380536372607265b05310321063b853b731b771a5b073b052b3a072a08650a12071203120b210b275b073a0738073b3a26572a372a0726072327072507230)) = box30328_24_gram100_run0 := by decide +kernel

private def box30328_24_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram100_run0.bind (run row30328Orientation.signs 3 0x508660856583))).map Grid.toRows)
private def box30328_24_gram100_run32 : Option (Grid 12) := box30328_24_gram100_run32Rows.map Grid.ofRows
private theorem box30328_24_gram100_run32_eq : (box30328_24_gram100_run0.bind (run row30328Orientation.signs 3 0x508660856583)) = box30328_24_gram100_run32 := by decide +kernel

private theorem box30328_24_gram100_run : box30328_24_gram98_right.bind (run row30328Orientation.signs 35 0x508660856583865380536372607265b05310321063b853b731b771a5b073b052b3a072a08650a12071203120b210b275b073a0738073b3a26572a372a0726072327072507230) = box30328_24_gram100_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x508660856583865380536372607265b05310321063b853b731b771a5b073b052b3a072a08650a12071203120b210b275b073a0738073b3a26572a372a0726072327072507230 box30328_24_gram100_run0_eq (box30328_24_gram100_run32_eq)

def box30328_24_gram100 : Tree 12 := .close 35 0x508660856583865380536372607265b05310321063b853b731b771a5b073b052b3a072a08650a12071203120b210b275b073a0738073b3a26572a372a0726072327072507230
private theorem box30328_24_gram100_checked : box30328_24_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram98_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram100_run (by decide +kernel)

def box30328_24_gram98 : Tree 12 := .split 2 0xb0522150 0 7 (128860601135484) box30328_24_gram99 box30328_24_gram100
private theorem box30328_24_gram98_checked : box30328_24_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram98_run box30328_24_gram98_left_eq box30328_24_gram98_right_eq box30328_24_gram99_checked box30328_24_gram100_checked

def box30328_24_gram94 : Tree 12 := .split 9 0xb3a76572a372a0726072327072b5b2a5ba75 0 5 (83406183512805) box30328_24_gram95 box30328_24_gram98
private theorem box30328_24_gram94_checked : box30328_24_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram94_run box30328_24_gram94_left_eq box30328_24_gram94_right_eq box30328_24_gram95_checked box30328_24_gram98_checked

def box30328_24_gram92 : Tree 12 := .split 2 0x63723270 5 7 (-187768606334403) box30328_24_gram93 box30328_24_gram94
private theorem box30328_24_gram92_checked : box30328_24_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram92_run box30328_24_gram92_left_eq box30328_24_gram92_right_eq box30328_24_gram93_checked box30328_24_gram94_checked

private def box30328_24_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram91_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_24_gram101_run0 : Option (Grid 12) := box30328_24_gram101_run0Rows.map Grid.ofRows
private theorem box30328_24_gram101_run0_eq : (box30328_24_gram91_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230)) = box30328_24_gram101_run0 := by decide +kernel

private theorem box30328_24_gram101_run : box30328_24_gram91_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230) = box30328_24_gram101_run0 :=
  box30328_24_gram101_run0_eq

def box30328_24_gram101 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230
private theorem box30328_24_gram101_checked : box30328_24_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram91_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram101_run (by decide +kernel)

def box30328_24_gram91 : Tree 12 := .split 1 0x2150 0 7 (140224205541154) box30328_24_gram92 box30328_24_gram101
private theorem box30328_24_gram91_checked : box30328_24_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram90_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram91_run box30328_24_gram91_left_eq box30328_24_gram91_right_eq box30328_24_gram92_checked box30328_24_gram101_checked

private def box30328_24_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram90_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_24_gram102_run0 : Option (Grid 12) := box30328_24_gram102_run0Rows.map Grid.ofRows
private theorem box30328_24_gram102_run0_eq : (box30328_24_gram90_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram102_run0 := by decide +kernel

private theorem box30328_24_gram102_run : box30328_24_gram90_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram102_run0 :=
  box30328_24_gram102_run0_eq

private def box30328_24_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram102_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram102_left : Option (Grid 12) := box30328_24_gram102_leftRows.map Grid.ofRows
private theorem box30328_24_gram102_left_eq : splitChild? row30328Orientation.signs box30328_24_gram102_run0 0 0 0 7 (140224205541154) false = box30328_24_gram102_left := by decide +kernel

private def box30328_24_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram102_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram102_right : Option (Grid 12) := box30328_24_gram102_rightRows.map Grid.ofRows
private theorem box30328_24_gram102_right_eq : splitChild? row30328Orientation.signs box30328_24_gram102_run0 0 0 0 7 (140224205541154) true = box30328_24_gram102_right := by decide +kernel

private def box30328_24_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram102_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_24_gram103_run0 : Option (Grid 12) := box30328_24_gram103_run0Rows.map Grid.ofRows
private theorem box30328_24_gram103_run0_eq : (box30328_24_gram102_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_24_gram103_run0 := by decide +kernel

private theorem box30328_24_gram103_run : box30328_24_gram102_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_24_gram103_run0 :=
  box30328_24_gram103_run0_eq

private def box30328_24_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram103_run0 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram103_left : Option (Grid 12) := box30328_24_gram103_leftRows.map Grid.ofRows
private theorem box30328_24_gram103_left_eq : splitChild? row30328Orientation.signs box30328_24_gram103_run0 0 0 5 7 (-187768606334403) false = box30328_24_gram103_left := by decide +kernel

private def box30328_24_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram103_run0 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram103_right : Option (Grid 12) := box30328_24_gram103_rightRows.map Grid.ofRows
private theorem box30328_24_gram103_right_eq : splitChild? row30328Orientation.signs box30328_24_gram103_run0 0 0 5 7 (-187768606334403) true = box30328_24_gram103_right := by decide +kernel

private def box30328_24_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram103_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372a072605265b0327063b853b772b5b073b3a063708650b250b210b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_24_gram104_run0 : Option (Grid 12) := box30328_24_gram104_run0Rows.map Grid.ofRows
private theorem box30328_24_gram104_run0_eq : (box30328_24_gram103_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372a072605265b0327063b853b772b5b073b3a063708650b250b210b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250)) = box30328_24_gram104_run0 := by decide +kernel

private def box30328_24_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram104_run0.bind (run row30328Orientation.signs 22 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372))).map Grid.toRows)
private def box30328_24_gram104_run32 : Option (Grid 12) := box30328_24_gram104_run32Rows.map Grid.ofRows
private theorem box30328_24_gram104_run32_eq : (box30328_24_gram104_run0.bind (run row30328Orientation.signs 22 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372)) = box30328_24_gram104_run32 := by decide +kernel

private theorem box30328_24_gram104_run : box30328_24_gram103_left.bind (run row30328Orientation.signs 54 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372a072605265b0327063b853b772b5b073b3a063708650b250b210b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250) = box30328_24_gram104_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372a072605265b0327063b853b772b5b073b3a063708650b250b210b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250 box30328_24_gram104_run0_eq (box30328_24_gram104_run32_eq)

def box30328_24_gram104 : Tree 12 := .close 54 0x7063706263707260763063b860737063865363707630652063b860738653537232a0637063b88653a3725372a072605265b0327063b853b772b5b073b3a063708650b250b210b073b0526052b3a0b210b0736572a372a072b0523270b3a7b2a772b5b2a5ba75a37232707250
private theorem box30328_24_gram104_checked : box30328_24_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram104_run (by decide +kernel)

private def box30328_24_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram103_right.bind (run row30328Orientation.signs 9 0xb073b3a7a372a072327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram105_run0 : Option (Grid 12) := box30328_24_gram105_run0Rows.map Grid.ofRows
private theorem box30328_24_gram105_run0_eq : (box30328_24_gram103_right.bind (run row30328Orientation.signs 9 0xb073b3a7a372a072327072b5a1b5b2a5ba75)) = box30328_24_gram105_run0 := by decide +kernel

private theorem box30328_24_gram105_run : box30328_24_gram103_right.bind (run row30328Orientation.signs 9 0xb073b3a7a372a072327072b5a1b5b2a5ba75) = box30328_24_gram105_run0 :=
  box30328_24_gram105_run0_eq

private def box30328_24_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram105_run0 0 0 0 5 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram105_left : Option (Grid 12) := box30328_24_gram105_leftRows.map Grid.ofRows
private theorem box30328_24_gram105_left_eq : splitChild? row30328Orientation.signs box30328_24_gram105_run0 0 0 0 5 (106133392324145) false = box30328_24_gram105_left := by decide +kernel

private def box30328_24_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram105_run0 0 0 0 5 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram105_right : Option (Grid 12) := box30328_24_gram105_rightRows.map Grid.ofRows
private theorem box30328_24_gram105_right_eq : splitChild? row30328Orientation.signs box30328_24_gram105_run0 0 0 0 5 (106133392324145) true = box30328_24_gram105_right := by decide +kernel

private def box30328_24_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram105_left.bind (run row30328Orientation.signs 32 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a0b0522150))).map Grid.toRows)
private def box30328_24_gram106_run0 : Option (Grid 12) := box30328_24_gram106_run0Rows.map Grid.ofRows
private theorem box30328_24_gram106_run0_eq : (box30328_24_gram105_left.bind (run row30328Orientation.signs 32 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a0b0522150)) = box30328_24_gram106_run0 := by decide +kernel

private def box30328_24_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram106_run0.bind (run row30328Orientation.signs 30 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073))).map Grid.toRows)
private def box30328_24_gram106_run32 : Option (Grid 12) := box30328_24_gram106_run32Rows.map Grid.ofRows
private theorem box30328_24_gram106_run32_eq : (box30328_24_gram106_run0.bind (run row30328Orientation.signs 30 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073)) = box30328_24_gram106_run32 := by decide +kernel

private theorem box30328_24_gram106_run : box30328_24_gram105_left.bind (run row30328Orientation.signs 62 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a0b0522150) = box30328_24_gram106_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a0b0522150 box30328_24_gram106_run0_eq (box30328_24_gram106_run32_eq)

private def box30328_24_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram106_run32 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram106_left : Option (Grid 12) := box30328_24_gram106_leftRows.map Grid.ofRows
private theorem box30328_24_gram106_left_eq : splitChild? row30328Orientation.signs box30328_24_gram106_run32 0 0 0 7 (128860601135484) false = box30328_24_gram106_left := by decide +kernel

private def box30328_24_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram106_run32 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram106_right : Option (Grid 12) := box30328_24_gram106_rightRows.map Grid.ofRows
private theorem box30328_24_gram106_right_eq : splitChild? row30328Orientation.signs box30328_24_gram106_run32 0 0 0 7 (128860601135484) true = box30328_24_gram106_right := by decide +kernel

private def box30328_24_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram106_left.bind (run row30328Orientation.signs 32 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b250315053203120b310b210321063b853b731b771a5b073a0726072b052a051b3a072a08650a12071203120b210b0736572a372a0726072b052b3a072a032707250b210))).map Grid.toRows)
private def box30328_24_gram107_run0 : Option (Grid 12) := box30328_24_gram107_run0Rows.map Grid.ofRows
private theorem box30328_24_gram107_run0_eq : (box30328_24_gram106_left.bind (run row30328Orientation.signs 32 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b250315053203120b310b210321063b853b731b771a5b073a0726072b052a051b3a072a08650a12071203120b210b0736572a372a0726072b052b3a072a032707250b210)) = box30328_24_gram107_run0 := by decide +kernel

private def box30328_24_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram107_run0.bind (run row30328Orientation.signs 18 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b2503150))).map Grid.toRows)
private def box30328_24_gram107_run32 : Option (Grid 12) := box30328_24_gram107_run32Rows.map Grid.ofRows
private theorem box30328_24_gram107_run32_eq : (box30328_24_gram107_run0.bind (run row30328Orientation.signs 18 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b2503150)) = box30328_24_gram107_run32 := by decide +kernel

private theorem box30328_24_gram107_run : box30328_24_gram106_left.bind (run row30328Orientation.signs 50 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b250315053203120b310b210321063b853b731b771a5b073a0726072b052a051b3a072a08650a12071203120b210b0736572a372a0726072b052b3a072a032707250b210) = box30328_24_gram107_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b250315053203120b310b210321063b853b731b771a5b073a0726072b052a051b3a072a08650a12071203120b210b0736572a372a0726072b052b3a072a032707250b210 box30328_24_gram107_run0_eq (box30328_24_gram107_run32_eq)

def box30328_24_gram107 : Tree 12 := .close 50 0x865363727632853265325320321063b853b782b672b58653637265b072a0b370b250315053203120b310b210321063b853b731b771a5b073a0726072b052a051b3a072a08650a12071203120b210b0736572a372a0726072b052b3a072a032707250b210
private theorem box30328_24_gram107_checked : box30328_24_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram107_run (by decide +kernel)

private def box30328_24_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram106_right.bind (run row30328Orientation.signs 32 0x31203210327676b572b5638565838653637265b08650b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b210b073a073a372a072b3a072507230))).map Grid.toRows)
private def box30328_24_gram108_run0 : Option (Grid 12) := box30328_24_gram108_run0Rows.map Grid.ofRows
private theorem box30328_24_gram108_run0_eq : (box30328_24_gram106_right.bind (run row30328Orientation.signs 32 0x31203210327676b572b5638565838653637265b08650b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b210b073a073a372a072b3a072507230)) = box30328_24_gram108_run0 := by decide +kernel

private def box30328_24_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram108_run0.bind (run row30328Orientation.signs 3 0x312032103276))).map Grid.toRows)
private def box30328_24_gram108_run32 : Option (Grid 12) := box30328_24_gram108_run32Rows.map Grid.ofRows
private theorem box30328_24_gram108_run32_eq : (box30328_24_gram108_run0.bind (run row30328Orientation.signs 3 0x312032103276)) = box30328_24_gram108_run32 := by decide +kernel

private theorem box30328_24_gram108_run : box30328_24_gram106_right.bind (run row30328Orientation.signs 35 0x31203210327676b572b5638565838653637265b08650b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b210b073a073a372a072b3a072507230) = box30328_24_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x31203210327676b572b5638565838653637265b08650b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b210b073a073a372a072b3a072507230 box30328_24_gram108_run0_eq (box30328_24_gram108_run32_eq)

def box30328_24_gram108 : Tree 12 := .close 35 0x31203210327676b572b5638565838653637265b08650b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b210b073a073a372a072b3a072507230
private theorem box30328_24_gram108_checked : box30328_24_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram108_run (by decide +kernel)

def box30328_24_gram106 : Tree 12 := .split 62 0xb073a372a072b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372a072b052b3a0b21072b5b073a372b052b3a0b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b3a0b0522150 0 7 (128860601135484) box30328_24_gram107 box30328_24_gram108
private theorem box30328_24_gram106_checked : box30328_24_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram106_run box30328_24_gram106_left_eq box30328_24_gram106_right_eq box30328_24_gram107_checked box30328_24_gram108_checked

private def box30328_24_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram105_right.bind (run row30328Orientation.signs 32 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073b3a0a372a072b052b21072b5b073b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120a372a072b052327072502150))).map Grid.toRows)
private def box30328_24_gram109_run0 : Option (Grid 12) := box30328_24_gram109_run0Rows.map Grid.ofRows
private theorem box30328_24_gram109_run0_eq : (box30328_24_gram105_right.bind (run row30328Orientation.signs 32 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073b3a0a372a072b052b21072b5b073b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120a372a072b052327072502150)) = box30328_24_gram109_run0 := by decide +kernel

private def box30328_24_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram109_run0.bind (run row30328Orientation.signs 16 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073))).map Grid.toRows)
private def box30328_24_gram109_run32 : Option (Grid 12) := box30328_24_gram109_run32Rows.map Grid.ofRows
private theorem box30328_24_gram109_run32_eq : (box30328_24_gram109_run0.bind (run row30328Orientation.signs 16 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073)) = box30328_24_gram109_run32 := by decide +kernel

private theorem box30328_24_gram109_run : box30328_24_gram105_right.bind (run row30328Orientation.signs 48 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073b3a0a372a072b052b21072b5b073b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120a372a072b052327072502150) = box30328_24_gram109_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073b3a0a372a072b052b21072b5b073b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120a372a072b052327072502150 box30328_24_gram109_run0_eq (box30328_24_gram109_run32_eq)

private def box30328_24_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram109_run32 0 0 0 7 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram109_left : Option (Grid 12) := box30328_24_gram109_leftRows.map Grid.ofRows
private theorem box30328_24_gram109_left_eq : splitChild? row30328Orientation.signs box30328_24_gram109_run32 0 0 0 7 (128860601135484) false = box30328_24_gram109_left := by decide +kernel

private def box30328_24_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram109_run32 0 0 0 7 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram109_right : Option (Grid 12) := box30328_24_gram109_rightRows.map Grid.ofRows
private theorem box30328_24_gram109_right_eq : splitChild? row30328Orientation.signs box30328_24_gram109_run32 0 0 0 7 (128860601135484) true = box30328_24_gram109_right := by decide +kernel

private def box30328_24_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram109_left.bind (run row30328Orientation.signs 32 0x7063637260527632321063b865838653637265b031505320321063b853b772b531a5b073a372607272a0b3708650b2505320321053b731b7b0736572a0726072b052a051b3a072a0b21071a5b073a372a172a072b052b3a0327072507120b210))).map Grid.toRows)
private def box30328_24_gram110_run0 : Option (Grid 12) := box30328_24_gram110_run0Rows.map Grid.ofRows
private theorem box30328_24_gram110_run0_eq : (box30328_24_gram109_left.bind (run row30328Orientation.signs 32 0x7063637260527632321063b865838653637265b031505320321063b853b772b531a5b073a372607272a0b3708650b2505320321053b731b7b0736572a0726072b052a051b3a072a0b21071a5b073a372a172a072b052b3a0327072507120b210)) = box30328_24_gram110_run0 := by decide +kernel

private def box30328_24_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram110_run0.bind (run row30328Orientation.signs 16 0x7063637260527632321063b865838653637265b031505320321063b853b772b5))).map Grid.toRows)
private def box30328_24_gram110_run32 : Option (Grid 12) := box30328_24_gram110_run32Rows.map Grid.ofRows
private theorem box30328_24_gram110_run32_eq : (box30328_24_gram110_run0.bind (run row30328Orientation.signs 16 0x7063637260527632321063b865838653637265b031505320321063b853b772b5)) = box30328_24_gram110_run32 := by decide +kernel

private theorem box30328_24_gram110_run : box30328_24_gram109_left.bind (run row30328Orientation.signs 48 0x7063637260527632321063b865838653637265b031505320321063b853b772b531a5b073a372607272a0b3708650b2505320321053b731b7b0736572a0726072b052a051b3a072a0b21071a5b073a372a172a072b052b3a0327072507120b210) = box30328_24_gram110_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x7063637260527632321063b865838653637265b031505320321063b853b772b531a5b073a372607272a0b3708650b2505320321053b731b7b0736572a0726072b052a051b3a072a0b21071a5b073a372a172a072b052b3a0327072507120b210 box30328_24_gram110_run0_eq (box30328_24_gram110_run32_eq)

def box30328_24_gram110 : Tree 12 := .close 48 0x7063637260527632321063b865838653637265b031505320321063b853b772b531a5b073a372607272a0b3708650b2505320321053b731b7b0736572a0726072b052a051b3a072a0b21071a5b073a372a172a072b052b3a0327072507120b210
private theorem box30328_24_gram110_checked : box30328_24_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram110_run (by decide +kernel)

private def box30328_24_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram109_right.bind (run row30328Orientation.signs 32 0x852080b6827672b5807360738653873287b0b2508250873082305320321063b853b731b782b680b671a5b073b0526052b3a063708650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_24_gram111_run0 : Option (Grid 12) := box30328_24_gram111_run0Rows.map Grid.ofRows
private theorem box30328_24_gram111_run0_eq : (box30328_24_gram109_right.bind (run row30328Orientation.signs 32 0x852080b6827672b5807360738653873287b0b2508250873082305320321063b853b731b782b680b671a5b073b0526052b3a063708650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230)) = box30328_24_gram111_run0 := by decide +kernel

private def box30328_24_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram111_run0.bind (run row30328Orientation.signs 9 0x852080b6827672b5807360738653873287b0))).map Grid.toRows)
private def box30328_24_gram111_run32 : Option (Grid 12) := box30328_24_gram111_run32Rows.map Grid.ofRows
private theorem box30328_24_gram111_run32_eq : (box30328_24_gram111_run0.bind (run row30328Orientation.signs 9 0x852080b6827672b5807360738653873287b0)) = box30328_24_gram111_run32 := by decide +kernel

private theorem box30328_24_gram111_run : box30328_24_gram109_right.bind (run row30328Orientation.signs 41 0x852080b6827672b5807360738653873287b0b2508250873082305320321063b853b731b782b680b671a5b073b0526052b3a063708650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230) = box30328_24_gram111_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x852080b6827672b5807360738653873287b0b2508250873082305320321063b853b731b782b680b671a5b073b0526052b3a063708650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230 box30328_24_gram111_run0_eq (box30328_24_gram111_run32_eq)

def box30328_24_gram111 : Tree 12 := .close 41 0x852080b6827672b5807360738653873287b0b2508250873082305320321063b853b731b782b680b671a5b073b0526052b3a063708650a1207120b210b2a7b0738073b3a26572a372a0726072327072507230
private theorem box30328_24_gram111_checked : box30328_24_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram111_run (by decide +kernel)

def box30328_24_gram109 : Tree 12 := .split 48 0x71a5b073b052b3a0b210b073a372a072b3a0327072b5a372b052b21072b5b073b3a0a372a072b052b21072b5b073b3a0b210b073b052b3a0b210b073b052b3a0b210b073b052b3a0b210b073b3a0b073b3a03120a372a072b052327072502150 0 7 (128860601135484) box30328_24_gram110 box30328_24_gram111
private theorem box30328_24_gram109_checked : box30328_24_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram109_run box30328_24_gram109_left_eq box30328_24_gram109_right_eq box30328_24_gram110_checked box30328_24_gram111_checked

def box30328_24_gram105 : Tree 12 := .split 9 0xb073b3a7a372a072327072b5a1b5b2a5ba75 0 5 (106133392324145) box30328_24_gram106 box30328_24_gram109
private theorem box30328_24_gram105_checked : box30328_24_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram105_run box30328_24_gram105_left_eq box30328_24_gram105_right_eq box30328_24_gram106_checked box30328_24_gram109_checked

def box30328_24_gram103 : Tree 12 := .split 2 0x63723270 5 7 (-187768606334403) box30328_24_gram104 box30328_24_gram105
private theorem box30328_24_gram103_checked : box30328_24_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram103_run box30328_24_gram103_left_eq box30328_24_gram103_right_eq box30328_24_gram104_checked box30328_24_gram105_checked

private def box30328_24_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram102_right.bind (run row30328Orientation.signs 32 0x508685767685867580737562506287b08730652080b660737063b052b21063b8b073605265a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_24_gram112_run0 : Option (Grid 12) := box30328_24_gram112_run0Rows.map Grid.ofRows
private theorem box30328_24_gram112_run0_eq : (box30328_24_gram102_right.bind (run row30328Orientation.signs 32 0x508685767685867580737562506287b08730652080b660737063b052b21063b8b073605265a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230)) = box30328_24_gram112_run0 := by decide +kernel

private def box30328_24_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram112_run0.bind (run row30328Orientation.signs 4 0x5086857676858675))).map Grid.toRows)
private def box30328_24_gram112_run32 : Option (Grid 12) := box30328_24_gram112_run32Rows.map Grid.ofRows
private theorem box30328_24_gram112_run32_eq : (box30328_24_gram112_run0.bind (run row30328Orientation.signs 4 0x5086857676858675)) = box30328_24_gram112_run32 := by decide +kernel

private theorem box30328_24_gram112_run : box30328_24_gram102_right.bind (run row30328Orientation.signs 36 0x508685767685867580737562506287b08730652080b660737063b052b21063b8b073605265a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230) = box30328_24_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x508685767685867580737562506287b08730652080b660737063b052b21063b8b073605265a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230 box30328_24_gram112_run0_eq (box30328_24_gram112_run32_eq)

def box30328_24_gram112 : Tree 12 := .close 36 0x508685767685867580737562506287b08730652080b660737063b052b21063b8b073605265a0b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230
private theorem box30328_24_gram112_checked : box30328_24_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram102_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram112_run (by decide +kernel)

def box30328_24_gram102 : Tree 12 := .split 1 0x2150 0 7 (140224205541154) box30328_24_gram103 box30328_24_gram112
private theorem box30328_24_gram102_checked : box30328_24_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram102_run box30328_24_gram102_left_eq box30328_24_gram102_right_eq box30328_24_gram103_checked box30328_24_gram112_checked

def box30328_24_gram90 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (94769787918475) box30328_24_gram91 box30328_24_gram102
theorem box30328_24_gram90_checked : box30328_24_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram90_run box30328_24_gram90_left_eq box30328_24_gram90_right_eq box30328_24_gram91_checked box30328_24_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
