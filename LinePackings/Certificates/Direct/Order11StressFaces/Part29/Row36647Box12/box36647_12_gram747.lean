module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram746_left.bind (run row36647Orientation.signs 7 0x81a921a9a964a496927698648654))).map Grid.toRows)
private def box36647_12_gram747_run0 : Option (Grid 11) := box36647_12_gram747_run0Rows.map Grid.ofRows
private theorem box36647_12_gram747_run0_eq : (box36647_12_gram746_left.bind (run row36647Orientation.signs 7 0x81a921a9a964a496927698648654)) = box36647_12_gram747_run0 := by decide +kernel

private theorem box36647_12_gram747_run : box36647_12_gram746_left.bind (run row36647Orientation.signs 7 0x81a921a9a964a496927698648654) = box36647_12_gram747_run0 :=
  box36647_12_gram747_run0_eq

private def box36647_12_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram747_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram747_left : Option (Grid 11) := box36647_12_gram747_leftRows.map Grid.ofRows
private theorem box36647_12_gram747_left_eq : splitChild? row36647Orientation.signs box36647_12_gram747_run0 0 0 5 6 (75534551577465) false = box36647_12_gram747_left := by decide +kernel

private def box36647_12_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram747_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram747_right : Option (Grid 11) := box36647_12_gram747_rightRows.map Grid.ofRows
private theorem box36647_12_gram747_right_eq : splitChild? row36647Orientation.signs box36647_12_gram747_run0 0 0 5 6 (75534551577465) true = box36647_12_gram747_right := by decide +kernel

private def box36647_12_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram747_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram748_run0 : Option (Grid 11) := box36647_12_gram748_run0Rows.map Grid.ofRows
private theorem box36647_12_gram748_run0_eq : (box36647_12_gram747_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram748_run0 := by decide +kernel

private theorem box36647_12_gram748_run : box36647_12_gram747_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram748_run0 :=
  box36647_12_gram748_run0_eq

private def box36647_12_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram748_run0 0 0 4 5 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram748_left : Option (Grid 11) := box36647_12_gram748_leftRows.map Grid.ofRows
private theorem box36647_12_gram748_left_eq : splitChild? row36647Orientation.signs box36647_12_gram748_run0 0 0 4 5 (137670265682877) false = box36647_12_gram748_left := by decide +kernel

private def box36647_12_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram748_run0 0 0 4 5 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram748_right : Option (Grid 11) := box36647_12_gram748_rightRows.map Grid.ofRows
private theorem box36647_12_gram748_right_eq : splitChild? row36647Orientation.signs box36647_12_gram748_run0 0 0 4 5 (137670265682877) true = box36647_12_gram748_right := by decide +kernel

private def box36647_12_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram748_left.bind (run row36647Orientation.signs 8 0x6152904121a66152405121a6618486549154))).map Grid.toRows)
private def box36647_12_gram749_run0 : Option (Grid 11) := box36647_12_gram749_run0Rows.map Grid.ofRows
private theorem box36647_12_gram749_run0_eq : (box36647_12_gram748_left.bind (run row36647Orientation.signs 8 0x6152904121a66152405121a6618486549154)) = box36647_12_gram749_run0 := by decide +kernel

private def box36647_12_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram749_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_12_gram749_run8 : Option (Grid 11) := box36647_12_gram749_run8Rows.map Grid.ofRows
private theorem box36647_12_gram749_run8_eq : (box36647_12_gram749_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_12_gram749_run8 := by decide +kernel

private theorem box36647_12_gram749_run : box36647_12_gram748_left.bind (run row36647Orientation.signs 9 0x6152904121a66152405121a6618486549154) = box36647_12_gram749_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6152904121a66152405121a6618486549154 box36647_12_gram749_run0_eq (box36647_12_gram749_run8_eq)

private def box36647_12_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram749_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram749_left : Option (Grid 11) := box36647_12_gram749_leftRows.map Grid.ofRows
private theorem box36647_12_gram749_left_eq : splitChild? row36647Orientation.signs box36647_12_gram749_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram749_left := by decide +kernel

private def box36647_12_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram749_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram749_right : Option (Grid 11) := box36647_12_gram749_rightRows.map Grid.ofRows
private theorem box36647_12_gram749_right_eq : splitChild? row36647Orientation.signs box36647_12_gram749_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram749_right := by decide +kernel

private def box36647_12_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram749_left.bind (run row36647Orientation.signs 8 0x95a6a9616184915481a995a68254915421546152a0525042425142a621a6a4966184a96495648654))).map Grid.toRows)
private def box36647_12_gram750_run0 : Option (Grid 11) := box36647_12_gram750_run0Rows.map Grid.ofRows
private theorem box36647_12_gram750_run0_eq : (box36647_12_gram749_left.bind (run row36647Orientation.signs 8 0x95a6a9616184915481a995a68254915421546152a0525042425142a621a6a4966184a96495648654)) = box36647_12_gram750_run0 := by decide +kernel

private def box36647_12_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram750_run0.bind (run row36647Orientation.signs 8 0x95a6a9616184915481a995a68254915421546152a0525042))).map Grid.toRows)
private def box36647_12_gram750_run8 : Option (Grid 11) := box36647_12_gram750_run8Rows.map Grid.ofRows
private theorem box36647_12_gram750_run8_eq : (box36647_12_gram750_run0.bind (run row36647Orientation.signs 8 0x95a6a9616184915481a995a68254915421546152a0525042)) = box36647_12_gram750_run8 := by decide +kernel

private def box36647_12_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram750_run8.bind (run row36647Orientation.signs 4 0x95a6a96161849154))).map Grid.toRows)
private def box36647_12_gram750_run16 : Option (Grid 11) := box36647_12_gram750_run16Rows.map Grid.ofRows
private theorem box36647_12_gram750_run16_eq : (box36647_12_gram750_run8.bind (run row36647Orientation.signs 4 0x95a6a96161849154)) = box36647_12_gram750_run16 := by decide +kernel

private theorem box36647_12_gram750_run : box36647_12_gram749_left.bind (run row36647Orientation.signs 20 0x95a6a9616184915481a995a68254915421546152a0525042425142a621a6a4966184a96495648654) = box36647_12_gram750_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x95a6a9616184915481a995a68254915421546152a0525042425142a621a6a4966184a96495648654 box36647_12_gram750_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x95a6a9616184915481a995a68254915421546152a0525042 box36647_12_gram750_run8_eq (box36647_12_gram750_run16_eq))

private def box36647_12_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram750_run16 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram750_left : Option (Grid 11) := box36647_12_gram750_leftRows.map Grid.ofRows
private theorem box36647_12_gram750_left_eq : splitChild? row36647Orientation.signs box36647_12_gram750_run16 0 0 5 6 (63107408756382) false = box36647_12_gram750_left := by decide +kernel

private def box36647_12_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram750_run16 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram750_right : Option (Grid 11) := box36647_12_gram750_rightRows.map Grid.ofRows
private theorem box36647_12_gram750_right_eq : splitChild? row36647Orientation.signs box36647_12_gram750_run16 0 0 5 6 (63107408756382) true = box36647_12_gram750_right := by decide +kernel

private def box36647_12_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram750_left.bind (run row36647Orientation.signs 4 0x92a6a961a2656154))).map Grid.toRows)
private def box36647_12_gram751_run0 : Option (Grid 11) := box36647_12_gram751_run0Rows.map Grid.ofRows
private theorem box36647_12_gram751_run0_eq : (box36647_12_gram750_left.bind (run row36647Orientation.signs 4 0x92a6a961a2656154)) = box36647_12_gram751_run0 := by decide +kernel

private theorem box36647_12_gram751_run : box36647_12_gram750_left.bind (run row36647Orientation.signs 4 0x92a6a961a2656154) = box36647_12_gram751_run0 :=
  box36647_12_gram751_run0_eq

private def box36647_12_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram751_run0 0 0 4 5 (131456694272336) false).map Grid.toRows)
private def box36647_12_gram751_left : Option (Grid 11) := box36647_12_gram751_leftRows.map Grid.ofRows
private theorem box36647_12_gram751_left_eq : splitChild? row36647Orientation.signs box36647_12_gram751_run0 0 0 4 5 (131456694272336) false = box36647_12_gram751_left := by decide +kernel

private def box36647_12_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram751_run0 0 0 4 5 (131456694272336) true).map Grid.toRows)
private def box36647_12_gram751_right : Option (Grid 11) := box36647_12_gram751_rightRows.map Grid.ofRows
private theorem box36647_12_gram751_right_eq : splitChild? row36647Orientation.signs box36647_12_gram751_run0 0 0 4 5 (131456694272336) true = box36647_12_gram751_right := by decide +kernel

private def box36647_12_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram751_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a974925042405150217495a46542652165986495644251))).map Grid.toRows)
private def box36647_12_gram752_run0 : Option (Grid 11) := box36647_12_gram752_run0Rows.map Grid.ofRows
private theorem box36647_12_gram752_run0_eq : (box36647_12_gram751_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a974925042405150217495a46542652165986495644251)) = box36647_12_gram752_run0 := by decide +kernel

private def box36647_12_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram752_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a9749250424051))).map Grid.toRows)
private def box36647_12_gram752_run8 : Option (Grid 11) := box36647_12_gram752_run8Rows.map Grid.ofRows
private theorem box36647_12_gram752_run8_eq : (box36647_12_gram752_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a9749250424051)) = box36647_12_gram752_run8 := by decide +kernel

private def box36647_12_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram752_run8.bind (run row36647Orientation.signs 2 0x40a88073))).map Grid.toRows)
private def box36647_12_gram752_run16 : Option (Grid 11) := box36647_12_gram752_run16Rows.map Grid.ofRows
private theorem box36647_12_gram752_run16_eq : (box36647_12_gram752_run8.bind (run row36647Orientation.signs 2 0x40a88073)) = box36647_12_gram752_run16 := by decide +kernel

private theorem box36647_12_gram752_run : box36647_12_gram751_left.bind (run row36647Orientation.signs 18 0x40a880738742a0427042405182a974925042405150217495a46542652165986495644251) = box36647_12_gram752_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x40a880738742a0427042405182a974925042405150217495a46542652165986495644251 box36647_12_gram752_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x40a880738742a0427042405182a9749250424051 box36647_12_gram752_run8_eq (box36647_12_gram752_run16_eq))

def box36647_12_gram752 : Tree 11 := .close 18 0x40a880738742a0427042405182a974925042405150217495a46542652165986495644251
private theorem box36647_12_gram752_checked : box36647_12_gram752.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram751_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram752_run (by decide +kernel)

private def box36647_12_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram751_right.bind (run row36647Orientation.signs 8 0x40a880738742a042704274924051502182a97495a46542652165986495648254615450424251))).map Grid.toRows)
private def box36647_12_gram753_run0 : Option (Grid 11) := box36647_12_gram753_run0Rows.map Grid.ofRows
private theorem box36647_12_gram753_run0_eq : (box36647_12_gram751_right.bind (run row36647Orientation.signs 8 0x40a880738742a042704274924051502182a97495a46542652165986495648254615450424251)) = box36647_12_gram753_run0 := by decide +kernel

private def box36647_12_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram753_run0.bind (run row36647Orientation.signs 8 0x40a880738742a042704274924051502182a97495a465))).map Grid.toRows)
private def box36647_12_gram753_run8 : Option (Grid 11) := box36647_12_gram753_run8Rows.map Grid.ofRows
private theorem box36647_12_gram753_run8_eq : (box36647_12_gram753_run0.bind (run row36647Orientation.signs 8 0x40a880738742a042704274924051502182a97495a465)) = box36647_12_gram753_run8 := by decide +kernel

private def box36647_12_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram753_run8.bind (run row36647Orientation.signs 3 0x40a880738742))).map Grid.toRows)
private def box36647_12_gram753_run16 : Option (Grid 11) := box36647_12_gram753_run16Rows.map Grid.ofRows
private theorem box36647_12_gram753_run16_eq : (box36647_12_gram753_run8.bind (run row36647Orientation.signs 3 0x40a880738742)) = box36647_12_gram753_run16 := by decide +kernel

private theorem box36647_12_gram753_run : box36647_12_gram751_right.bind (run row36647Orientation.signs 19 0x40a880738742a042704274924051502182a97495a46542652165986495648254615450424251) = box36647_12_gram753_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a880738742a042704274924051502182a97495a46542652165986495648254615450424251 box36647_12_gram753_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a880738742a042704274924051502182a97495a465 box36647_12_gram753_run8_eq (box36647_12_gram753_run16_eq))

def box36647_12_gram753 : Tree 11 := .close 19 0x40a880738742a042704274924051502182a97495a46542652165986495648254615450424251
private theorem box36647_12_gram753_checked : box36647_12_gram753.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram751_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram753_run (by decide +kernel)

def box36647_12_gram751 : Tree 11 := .split 4 0x92a6a961a2656154 4 5 (131456694272336) box36647_12_gram752 box36647_12_gram753
private theorem box36647_12_gram751_checked : box36647_12_gram751.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram750_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram751_run box36647_12_gram751_left_eq box36647_12_gram751_right_eq box36647_12_gram752_checked box36647_12_gram753_checked

private def box36647_12_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram750_right.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154504242a6a4657465a265956486546152))).map Grid.toRows)
private def box36647_12_gram754_run0 : Option (Grid 11) := box36647_12_gram754_run0Rows.map Grid.ofRows
private theorem box36647_12_gram754_run0_eq : (box36647_12_gram750_right.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154504242a6a4657465a265956486546152)) = box36647_12_gram754_run0 := by decide +kernel

private def box36647_12_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram754_run0.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154))).map Grid.toRows)
private def box36647_12_gram754_run8 : Option (Grid 11) := box36647_12_gram754_run8Rows.map Grid.ofRows
private theorem box36647_12_gram754_run8_eq : (box36647_12_gram754_run0.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154)) = box36647_12_gram754_run8 := by decide +kernel

private def box36647_12_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram754_run8.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961))).map Grid.toRows)
private def box36647_12_gram754_run16 : Option (Grid 11) := box36647_12_gram754_run16Rows.map Grid.ofRows
private theorem box36647_12_gram754_run16_eq : (box36647_12_gram754_run8.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961)) = box36647_12_gram754_run16 := by decide +kernel

private def box36647_12_gram754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram754_run16.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a67496))).map Grid.toRows)
private def box36647_12_gram754_run24 : Option (Grid 11) := box36647_12_gram754_run24Rows.map Grid.ofRows
private theorem box36647_12_gram754_run24_eq : (box36647_12_gram754_run16.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a67496)) = box36647_12_gram754_run24 := by decide +kernel

private def box36647_12_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram754_run24.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a76576949864))).map Grid.toRows)
private def box36647_12_gram754_run32 : Option (Grid 11) := box36647_12_gram754_run32Rows.map Grid.ofRows
private theorem box36647_12_gram754_run32_eq : (box36647_12_gram754_run24.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a76576949864)) = box36647_12_gram754_run32 := by decide +kernel

private def box36647_12_gram754_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram754_run32.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a6986470837492))).map Grid.toRows)
private def box36647_12_gram754_run40 : Option (Grid 11) := box36647_12_gram754_run40Rows.map Grid.ofRows
private theorem box36647_12_gram754_run40_eq : (box36647_12_gram754_run32.bind (run row36647Orientation.signs 8 0x8732324040a882a680734382437287427042327086a982a6986470837492)) = box36647_12_gram754_run40 := by decide +kernel

private def box36647_12_gram754_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram754_run40.bind (run row36647Orientation.signs 7 0x8732324040a882a6807343824372))).map Grid.toRows)
private def box36647_12_gram754_run48 : Option (Grid 11) := box36647_12_gram754_run48Rows.map Grid.ofRows
private theorem box36647_12_gram754_run48_eq : (box36647_12_gram754_run40.bind (run row36647Orientation.signs 7 0x8732324040a882a6807343824372)) = box36647_12_gram754_run48 := by decide +kernel

private theorem box36647_12_gram754_run : box36647_12_gram750_right.bind (run row36647Orientation.signs 55 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154504242a6a4657465a265956486546152) = box36647_12_gram754_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154504242a6a4657465a265956486546152 box36647_12_gram754_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154 box36647_12_gram754_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961 box36647_12_gram754_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a67496 box36647_12_gram754_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a76576949864 box36647_12_gram754_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x8732324040a882a680734382437287427042327086a982a6986470837492 box36647_12_gram754_run40_eq (box36647_12_gram754_run48_eq))))))

def box36647_12_gram754 : Tree 11 := .close 55 0x8732324040a882a680734382437287427042327086a982a698647083749287428042704286a972a5a765769498647492a791a96186a980a992a682a6749690a46184986491547154a0427691a961405181a995a674967694a96491547154504242a6a4657465a265956486546152
private theorem box36647_12_gram754_checked : box36647_12_gram754.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram750_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram754_run (by decide +kernel)

def box36647_12_gram750 : Tree 11 := .split 20 0x95a6a9616184915481a995a68254915421546152a0525042425142a621a6a4966184a96495648654 5 6 (63107408756382) box36647_12_gram751 box36647_12_gram754
private theorem box36647_12_gram750_checked : box36647_12_gram750.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram749_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram750_run box36647_12_gram750_left_eq box36647_12_gram750_right_eq box36647_12_gram751_checked box36647_12_gram754_checked

private def box36647_12_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram749_right.bind (run row36647Orientation.signs 8 0xa96131202165825491546154425142a621a6618498649564))).map Grid.toRows)
private def box36647_12_gram755_run0 : Option (Grid 11) := box36647_12_gram755_run0Rows.map Grid.ofRows
private theorem box36647_12_gram755_run0_eq : (box36647_12_gram749_right.bind (run row36647Orientation.signs 8 0xa96131202165825491546154425142a621a6618498649564)) = box36647_12_gram755_run0 := by decide +kernel

private def box36647_12_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram755_run0.bind (run row36647Orientation.signs 4 0xa961312021658254))).map Grid.toRows)
private def box36647_12_gram755_run8 : Option (Grid 11) := box36647_12_gram755_run8Rows.map Grid.ofRows
private theorem box36647_12_gram755_run8_eq : (box36647_12_gram755_run0.bind (run row36647Orientation.signs 4 0xa961312021658254)) = box36647_12_gram755_run8 := by decide +kernel

private theorem box36647_12_gram755_run : box36647_12_gram749_right.bind (run row36647Orientation.signs 12 0xa96131202165825491546154425142a621a6618498649564) = box36647_12_gram755_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa96131202165825491546154425142a621a6618498649564 box36647_12_gram755_run0_eq (box36647_12_gram755_run8_eq)

private def box36647_12_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram755_run8 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram755_left : Option (Grid 11) := box36647_12_gram755_leftRows.map Grid.ofRows
private theorem box36647_12_gram755_left_eq : splitChild? row36647Orientation.signs box36647_12_gram755_run8 0 0 5 6 (63107408756382) false = box36647_12_gram755_left := by decide +kernel

private def box36647_12_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram755_run8 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram755_right : Option (Grid 11) := box36647_12_gram755_rightRows.map Grid.ofRows
private theorem box36647_12_gram755_right_eq : splitChild? row36647Orientation.signs box36647_12_gram755_run8 0 0 5 6 (63107408756382) true = box36647_12_gram755_right := by decide +kernel

private def box36647_12_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram755_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a67495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_12_gram756_run0 : Option (Grid 11) := box36647_12_gram756_run0Rows.map Grid.ofRows
private theorem box36647_12_gram756_run0_eq : (box36647_12_gram755_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a67495a465a26542652165956461546152)) = box36647_12_gram756_run0 := by decide +kernel

private def box36647_12_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram756_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a6))).map Grid.toRows)
private def box36647_12_gram756_run8 : Option (Grid 11) := box36647_12_gram756_run8Rows.map Grid.ofRows
private theorem box36647_12_gram756_run8_eq : (box36647_12_gram756_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a6)) = box36647_12_gram756_run8 := by decide +kernel

private def box36647_12_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram756_run8.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051))).map Grid.toRows)
private def box36647_12_gram756_run16 : Option (Grid 11) := box36647_12_gram756_run16Rows.map Grid.ofRows
private theorem box36647_12_gram756_run16_eq : (box36647_12_gram756_run8.bind (run row36647Orientation.signs 7 0x40a8a08480738742a04270424051)) = box36647_12_gram756_run16 := by decide +kernel

private theorem box36647_12_gram756_run : box36647_12_gram755_left.bind (run row36647Orientation.signs 23 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a67495a465a26542652165956461546152) = box36647_12_gram756_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a67495a465a26542652165956461546152 box36647_12_gram756_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a6 box36647_12_gram756_run8_eq (box36647_12_gram756_run16_eq))

def box36647_12_gram756 : Tree 11 := .close 23 0x40a8a08480738742a0427042405182a97492a0625042a9614051502192a67495a465a26542652165956461546152
private theorem box36647_12_gram756_checked : box36647_12_gram756.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram755_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram756_run (by decide +kernel)

private def box36647_12_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram755_right.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195a465a265426521659564916461546152))).map Grid.toRows)
private def box36647_12_gram757_run0 : Option (Grid 11) := box36647_12_gram757_run0Rows.map Grid.ofRows
private theorem box36647_12_gram757_run0_eq : (box36647_12_gram755_right.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195a465a265426521659564916461546152)) = box36647_12_gram757_run0 := by decide +kernel

private def box36647_12_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram757_run0.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195))).map Grid.toRows)
private def box36647_12_gram757_run8 : Option (Grid 11) := box36647_12_gram757_run8Rows.map Grid.ofRows
private theorem box36647_12_gram757_run8_eq : (box36647_12_gram757_run0.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195)) = box36647_12_gram757_run8 := by decide +kernel

private def box36647_12_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram757_run8.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a46052))).map Grid.toRows)
private def box36647_12_gram757_run16 : Option (Grid 11) := box36647_12_gram757_run16Rows.map Grid.ofRows
private theorem box36647_12_gram757_run16_eq : (box36647_12_gram757_run8.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a46052)) = box36647_12_gram757_run16 := by decide +kernel

private def box36647_12_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram757_run16.bind (run row36647Orientation.signs 8 0x705470834083407387437482438243728072874270425042873282403210317671657083807374926372874280427042769140513270))).map Grid.toRows)
private def box36647_12_gram757_run24 : Option (Grid 11) := box36647_12_gram757_run24Rows.map Grid.ofRows
private theorem box36647_12_gram757_run24_eq : (box36647_12_gram757_run16.bind (run row36647Orientation.signs 8 0x705470834083407387437482438243728072874270425042873282403210317671657083807374926372874280427042769140513270)) = box36647_12_gram757_run24 := by decide +kernel

private def box36647_12_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram757_run24.bind (run row36647Orientation.signs 8 0x7054708340834073874374824382437280728742704250428732824032103176716570838073))).map Grid.toRows)
private def box36647_12_gram757_run32 : Option (Grid 11) := box36647_12_gram757_run32Rows.map Grid.ofRows
private theorem box36647_12_gram757_run32_eq : (box36647_12_gram757_run24.bind (run row36647Orientation.signs 8 0x7054708340834073874374824382437280728742704250428732824032103176716570838073)) = box36647_12_gram757_run32 := by decide +kernel

private def box36647_12_gram757_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram757_run32.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042))).map Grid.toRows)
private def box36647_12_gram757_run40 : Option (Grid 11) := box36647_12_gram757_run40Rows.map Grid.ofRows
private theorem box36647_12_gram757_run40_eq : (box36647_12_gram757_run32.bind (run row36647Orientation.signs 8 0x70547083408340738743748243824372807287427042)) = box36647_12_gram757_run40 := by decide +kernel

private def box36647_12_gram757_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram757_run40.bind (run row36647Orientation.signs 3 0x705470834083))).map Grid.toRows)
private def box36647_12_gram757_run48 : Option (Grid 11) := box36647_12_gram757_run48Rows.map Grid.ofRows
private theorem box36647_12_gram757_run48_eq : (box36647_12_gram757_run40.bind (run row36647Orientation.signs 3 0x705470834083)) = box36647_12_gram757_run48 := by decide +kernel

private theorem box36647_12_gram757_run : box36647_12_gram755_right.bind (run row36647Orientation.signs 51 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195a465a265426521659564916461546152) = box36647_12_gram757_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195a465a265426521659564916461546152 box36647_12_gram757_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195 box36647_12_gram757_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a46052 box36647_12_gram757_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x705470834083407387437482438243728072874270425042873282403210317671657083807374926372874280427042769140513270 box36647_12_gram757_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x7054708340834073874374824382437280728742704250428732824032103176716570838073 box36647_12_gram757_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083408340738743748243824372807287427042 box36647_12_gram757_run40_eq (box36647_12_gram757_run48_eq))))))

def box36647_12_gram757 : Tree 11 := .close 51 0x70547083408340738743748243824372807287427042504287328240321031767165708380737492637287428042704276914051327082a992a6749672a57165706592a460525042a7917691a9617651405150217195a465a265426521659564916461546152
private theorem box36647_12_gram757_checked : box36647_12_gram757.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram755_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram757_run (by decide +kernel)

def box36647_12_gram755 : Tree 11 := .split 12 0xa96131202165825491546154425142a621a6618498649564 5 6 (63107408756382) box36647_12_gram756 box36647_12_gram757
private theorem box36647_12_gram755_checked : box36647_12_gram755.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram749_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram755_run box36647_12_gram755_left_eq box36647_12_gram755_right_eq box36647_12_gram756_checked box36647_12_gram757_checked

def box36647_12_gram749 : Tree 11 := .split 9 0x6152904121a66152405121a6618486549154 4 6 (-187378836967209) box36647_12_gram750 box36647_12_gram755
private theorem box36647_12_gram749_checked : box36647_12_gram749.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram748_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram749_run box36647_12_gram749_left_eq box36647_12_gram749_right_eq box36647_12_gram750_checked box36647_12_gram755_checked

private def box36647_12_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram748_right.bind (run row36647Orientation.signs 8 0x95a66152a052a96181a921a661849154615281a921a66184a9649564865491547154a4517451))).map Grid.toRows)
private def box36647_12_gram758_run0 : Option (Grid 11) := box36647_12_gram758_run0Rows.map Grid.ofRows
private theorem box36647_12_gram758_run0_eq : (box36647_12_gram748_right.bind (run row36647Orientation.signs 8 0x95a66152a052a96181a921a661849154615281a921a66184a9649564865491547154a4517451)) = box36647_12_gram758_run0 := by decide +kernel

private def box36647_12_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram758_run0.bind (run row36647Orientation.signs 8 0x95a66152a052a96181a921a661849154615281a921a6))).map Grid.toRows)
private def box36647_12_gram758_run8 : Option (Grid 11) := box36647_12_gram758_run8Rows.map Grid.ofRows
private theorem box36647_12_gram758_run8_eq : (box36647_12_gram758_run0.bind (run row36647Orientation.signs 8 0x95a66152a052a96181a921a661849154615281a921a6)) = box36647_12_gram758_run8 := by decide +kernel

private def box36647_12_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram758_run8.bind (run row36647Orientation.signs 3 0x95a66152a052))).map Grid.toRows)
private def box36647_12_gram758_run16 : Option (Grid 11) := box36647_12_gram758_run16Rows.map Grid.ofRows
private theorem box36647_12_gram758_run16_eq : (box36647_12_gram758_run8.bind (run row36647Orientation.signs 3 0x95a66152a052)) = box36647_12_gram758_run16 := by decide +kernel

private theorem box36647_12_gram758_run : box36647_12_gram748_right.bind (run row36647Orientation.signs 19 0x95a66152a052a96181a921a661849154615281a921a66184a9649564865491547154a4517451) = box36647_12_gram758_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x95a66152a052a96181a921a661849154615281a921a66184a9649564865491547154a4517451 box36647_12_gram758_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x95a66152a052a96181a921a661849154615281a921a6 box36647_12_gram758_run8_eq (box36647_12_gram758_run16_eq))

private def box36647_12_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram758_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram758_left : Option (Grid 11) := box36647_12_gram758_leftRows.map Grid.ofRows
private theorem box36647_12_gram758_left_eq : splitChild? row36647Orientation.signs box36647_12_gram758_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram758_left := by decide +kernel

private def box36647_12_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram758_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram758_right : Option (Grid 11) := box36647_12_gram758_rightRows.map Grid.ofRows
private theorem box36647_12_gram758_right_eq : splitChild? row36647Orientation.signs box36647_12_gram758_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram758_right := by decide +kernel

private def box36647_12_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram758_left.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a4967496a46574657694618495649154a961))).map Grid.toRows)
private def box36647_12_gram759_run0 : Option (Grid 11) := box36647_12_gram759_run0Rows.map Grid.ofRows
private theorem box36647_12_gram759_run0_eq : (box36647_12_gram758_left.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a4967496a46574657694618495649154a961)) = box36647_12_gram759_run0 := by decide +kernel

private def box36647_12_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run0.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a496))).map Grid.toRows)
private def box36647_12_gram759_run8 : Option (Grid 11) := box36647_12_gram759_run8Rows.map Grid.ofRows
private theorem box36647_12_gram759_run8_eq : (box36647_12_gram759_run0.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a496)) = box36647_12_gram759_run8 := by decide +kernel

private def box36647_12_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run8.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a791769174969154715476917496))).map Grid.toRows)
private def box36647_12_gram759_run16 : Option (Grid 11) := box36647_12_gram759_run16Rows.map Grid.ofRows
private theorem box36647_12_gram759_run16_eq : (box36647_12_gram759_run8.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a791769174969154715476917496)) = box36647_12_gram759_run16 := by decide +kernel

private def box36647_12_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run16.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a7656184))).map Grid.toRows)
private def box36647_12_gram759_run24 : Option (Grid 11) := box36647_12_gram759_run24Rows.map Grid.ofRows
private theorem box36647_12_gram759_run24_eq : (box36647_12_gram759_run16.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a7656184)) = box36647_12_gram759_run24 := by decide +kernel

private def box36647_12_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run24.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a97496769161849864915471547496))).map Grid.toRows)
private def box36647_12_gram759_run32 : Option (Grid 11) := box36647_12_gram759_run32Rows.map Grid.ofRows
private theorem box36647_12_gram759_run32_eq : (box36647_12_gram759_run24.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a97496769161849864915471547496)) = box36647_12_gram759_run32 := by decide +kernel

private def box36647_12_gram759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run32.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a9618498647154))).map Grid.toRows)
private def box36647_12_gram759_run40 : Option (Grid 11) := box36647_12_gram759_run40Rows.map Grid.ofRows
private theorem box36647_12_gram759_run40_eq : (box36647_12_gram759_run32.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154749621656184769186a9618498647154)) = box36647_12_gram759_run40 := by decide +kernel

private def box36647_12_gram759_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run40.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154))).map Grid.toRows)
private def box36647_12_gram759_run48 : Option (Grid 11) := box36647_12_gram759_run48Rows.map Grid.ofRows
private theorem box36647_12_gram759_run48_eq : (box36647_12_gram759_run40.bind (run row36647Orientation.signs 8 0x86a97154749661849864769186a998647154)) = box36647_12_gram759_run48 := by decide +kernel

private def box36647_12_gram759_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_run48.bind (run row36647Orientation.signs 1 0x86a9))).map Grid.toRows)
private def box36647_12_gram759_run56 : Option (Grid 11) := box36647_12_gram759_run56Rows.map Grid.ofRows
private theorem box36647_12_gram759_run56_eq : (box36647_12_gram759_run48.bind (run row36647Orientation.signs 1 0x86a9)) = box36647_12_gram759_run56 := by decide +kernel

private theorem box36647_12_gram759_run : box36647_12_gram758_left.bind (run row36647Orientation.signs 57 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a4967496a46574657694618495649154a961) = box36647_12_gram759_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a4967496a46574657694618495649154a961 box36647_12_gram759_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a496 box36647_12_gram759_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a791769174969154715476917496 box36647_12_gram759_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a7656184 box36647_12_gram759_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a97496769161849864915471547496 box36647_12_gram759_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x86a97154749661849864769186a998647154749621656184769186a9618498647154 box36647_12_gram759_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x86a97154749661849864769186a998647154 box36647_12_gram759_run48_eq (box36647_12_gram759_run56_eq)))))))

private def box36647_12_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram759_run56 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram759_left : Option (Grid 11) := box36647_12_gram759_leftRows.map Grid.ofRows
private theorem box36647_12_gram759_left_eq : splitChild? row36647Orientation.signs box36647_12_gram759_run56 0 0 5 6 (63107408756382) false = box36647_12_gram759_left := by decide +kernel

private def box36647_12_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram759_run56 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram759_right : Option (Grid 11) := box36647_12_gram759_rightRows.map Grid.ofRows
private theorem box36647_12_gram759_right_eq : splitChild? row36647Orientation.signs box36647_12_gram759_run56 0 0 5 6 (63107408756382) true = box36647_12_gram759_right := by decide +kernel

private def box36647_12_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_left.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a642a68765a465a2652165504242518541))).map Grid.toRows)
private def box36647_12_gram760_run0 : Option (Grid 11) := box36647_12_gram760_run0Rows.map Grid.ofRows
private theorem box36647_12_gram760_run0_eq : (box36647_12_gram759_left.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a642a68765a465a2652165504242518541)) = box36647_12_gram760_run0 := by decide +kernel

private def box36647_12_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram760_run0.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a6))).map Grid.toRows)
private def box36647_12_gram760_run8 : Option (Grid 11) := box36647_12_gram760_run8Rows.map Grid.ofRows
private theorem box36647_12_gram760_run8_eq : (box36647_12_gram760_run0.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a6)) = box36647_12_gram760_run8 := by decide +kernel

private def box36647_12_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram760_run8.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a964))).map Grid.toRows)
private def box36647_12_gram760_run16 : Option (Grid 11) := box36647_12_gram760_run16Rows.map Grid.ofRows
private theorem box36647_12_gram760_run16_eq : (box36647_12_gram760_run8.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a964)) = box36647_12_gram760_run16 := by decide +kernel

private def box36647_12_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram760_run16.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a0427042))).map Grid.toRows)
private def box36647_12_gram760_run24 : Option (Grid 11) := box36647_12_gram760_run24Rows.map Grid.ofRows
private theorem box36647_12_gram760_run24_eq : (box36647_12_gram760_run16.bind (run row36647Orientation.signs 8 0x874287324270824072403240431040a87083807374928742a0427042)) = box36647_12_gram760_run24 := by decide +kernel

private def box36647_12_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram760_run24.bind (run row36647Orientation.signs 6 0x874287324270824072403240))).map Grid.toRows)
private def box36647_12_gram760_run32 : Option (Grid 11) := box36647_12_gram760_run32Rows.map Grid.ofRows
private theorem box36647_12_gram760_run32_eq : (box36647_12_gram760_run24.bind (run row36647Orientation.signs 6 0x874287324270824072403240)) = box36647_12_gram760_run32 := by decide +kernel

private theorem box36647_12_gram760_run : box36647_12_gram759_left.bind (run row36647Orientation.signs 38 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a642a68765a465a2652165504242518541) = box36647_12_gram760_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a642a68765a465a2652165504242518541 box36647_12_gram760_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a6 box36647_12_gram760_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a964 box36647_12_gram760_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x874287324270824072403240431040a87083807374928742a0427042 box36647_12_gram760_run24_eq (box36647_12_gram760_run32_eq))))

def box36647_12_gram760 : Tree 11 := .close 38 0x874287324270824072403240431040a87083807374928742a042704240518240312092a682a686a480a4a96480737492a042704250424251405192a642a68765a465a2652165504242518541
private theorem box36647_12_gram760_checked : box36647_12_gram760.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram759_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram760_run (by decide +kernel)

private def box36647_12_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram759_right.bind (run row36647Orientation.signs 8 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5a465a265216561848654504276914251))).map Grid.toRows)
private def box36647_12_gram761_run0 : Option (Grid 11) := box36647_12_gram761_run0Rows.map Grid.ofRows
private theorem box36647_12_gram761_run0_eq : (box36647_12_gram759_right.bind (run row36647Orientation.signs 8 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5a465a265216561848654504276914251)) = box36647_12_gram761_run0 := by decide +kernel

private def box36647_12_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram761_run0.bind (run row36647Orientation.signs 8 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5))).map Grid.toRows)
private def box36647_12_gram761_run8 : Option (Grid 11) := box36647_12_gram761_run8Rows.map Grid.ofRows
private theorem box36647_12_gram761_run8_eq : (box36647_12_gram761_run0.bind (run row36647Orientation.signs 8 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5)) = box36647_12_gram761_run8 := by decide +kernel

private def box36647_12_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram761_run8.bind (run row36647Orientation.signs 7 0xa41040a8a08480738742a0428042))).map Grid.toRows)
private def box36647_12_gram761_run16 : Option (Grid 11) := box36647_12_gram761_run16Rows.map Grid.ofRows
private theorem box36647_12_gram761_run16_eq : (box36647_12_gram761_run8.bind (run row36647Orientation.signs 7 0xa41040a8a08480738742a0428042)) = box36647_12_gram761_run16 := by decide +kernel

private theorem box36647_12_gram761_run : box36647_12_gram759_right.bind (run row36647Orientation.signs 23 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5a465a265216561848654504276914251) = box36647_12_gram761_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5a465a265216561848654504276914251 box36647_12_gram761_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5 box36647_12_gram761_run8_eq (box36647_12_gram761_run16_eq))

def box36647_12_gram761 : Tree 11 := .close 23 0xa41040a8a08480738742a0428042704242514051502182a6749672a542a5a465a265216561848654504276914251
private theorem box36647_12_gram761_checked : box36647_12_gram761.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram759_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram761_run (by decide +kernel)

def box36647_12_gram759 : Tree 11 := .split 57 0x86a97154749661849864769186a998647154749621656184769186a961849864715486a9749676916184986491547154749686a495a4a964769142a6a475a76561847154a79176917496915471547691749695a481a4a96491547154769195a6a4967496a46574657694618495649154a961 5 6 (63107408756382) box36647_12_gram760 box36647_12_gram761
private theorem box36647_12_gram759_checked : box36647_12_gram759.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram758_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram759_run box36647_12_gram759_left_eq box36647_12_gram759_right_eq box36647_12_gram760_checked box36647_12_gram761_checked

private def box36647_12_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram758_right.bind (run row36647Orientation.signs 8 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a961425142a621657694618498649564915495a1))).map Grid.toRows)
private def box36647_12_gram762_run0 : Option (Grid 11) := box36647_12_gram762_run0Rows.map Grid.ofRows
private theorem box36647_12_gram762_run0_eq : (box36647_12_gram758_right.bind (run row36647Orientation.signs 8 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a961425142a621657694618498649564915495a1)) = box36647_12_gram762_run0 := by decide +kernel

private def box36647_12_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram762_run0.bind (run row36647Orientation.signs 8 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a9614251))).map Grid.toRows)
private def box36647_12_gram762_run8 : Option (Grid 11) := box36647_12_gram762_run8Rows.map Grid.ofRows
private theorem box36647_12_gram762_run8_eq : (box36647_12_gram762_run0.bind (run row36647Orientation.signs 8 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a9614251)) = box36647_12_gram762_run8 := by decide +kernel

private def box36647_12_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram762_run8.bind (run row36647Orientation.signs 8 0x715474967042769171547496769140517154749292a67496a7917691a961))).map Grid.toRows)
private def box36647_12_gram762_run16 : Option (Grid 11) := box36647_12_gram762_run16Rows.map Grid.ofRows
private theorem box36647_12_gram762_run16_eq : (box36647_12_gram762_run8.bind (run row36647Orientation.signs 8 0x715474967042769171547496769140517154749292a67496a7917691a961)) = box36647_12_gram762_run16 := by decide +kernel

private def box36647_12_gram762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram762_run16.bind (run row36647Orientation.signs 7 0x7154749670427691715474967691))).map Grid.toRows)
private def box36647_12_gram762_run24 : Option (Grid 11) := box36647_12_gram762_run24Rows.map Grid.ofRows
private theorem box36647_12_gram762_run24_eq : (box36647_12_gram762_run16.bind (run row36647Orientation.signs 7 0x7154749670427691715474967691)) = box36647_12_gram762_run24 := by decide +kernel

private theorem box36647_12_gram762_run : box36647_12_gram758_right.bind (run row36647Orientation.signs 31 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a961425142a621657694618498649564915495a1) = box36647_12_gram762_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a961425142a621657694618498649564915495a1 box36647_12_gram762_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a9614251 box36647_12_gram762_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x715474967042769171547496769140517154749292a67496a7917691a961 box36647_12_gram762_run16_eq (box36647_12_gram762_run24_eq)))

private def box36647_12_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram762_run24 0 0 5 6 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram762_left : Option (Grid 11) := box36647_12_gram762_leftRows.map Grid.ofRows
private theorem box36647_12_gram762_left_eq : splitChild? row36647Orientation.signs box36647_12_gram762_run24 0 0 5 6 (63107408756382) false = box36647_12_gram762_left := by decide +kernel

private def box36647_12_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram762_run24 0 0 5 6 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram762_right : Option (Grid 11) := box36647_12_gram762_rightRows.map Grid.ofRows
private theorem box36647_12_gram762_right_eq : splitChild? row36647Orientation.signs box36647_12_gram762_run24 0 0 5 6 (63107408756382) true = box36647_12_gram762_right := by decide +kernel

private def box36647_12_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram762_left.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465a2654265716521656154615276913270))).map Grid.toRows)
private def box36647_12_gram763_run0 : Option (Grid 11) := box36647_12_gram763_run0Rows.map Grid.ofRows
private theorem box36647_12_gram763_run0_eq : (box36647_12_gram762_left.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465a2654265716521656154615276913270)) = box36647_12_gram763_run0 := by decide +kernel

private def box36647_12_gram763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram763_run0.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465))).map Grid.toRows)
private def box36647_12_gram763_run8 : Option (Grid 11) := box36647_12_gram763_run8Rows.map Grid.ofRows
private theorem box36647_12_gram763_run8_eq : (box36647_12_gram763_run0.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465)) = box36647_12_gram763_run8 := by decide +kernel

private def box36647_12_gram763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram763_run8.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a491547492))).map Grid.toRows)
private def box36647_12_gram763_run16 : Option (Grid 11) := box36647_12_gram763_run16Rows.map Grid.ofRows
private theorem box36647_12_gram763_run16_eq : (box36647_12_gram763_run8.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a491547492)) = box36647_12_gram763_run16 := by decide +kernel

private def box36647_12_gram763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram763_run16.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a7658765716563844382637243728732769185413210))).map Grid.toRows)
private def box36647_12_gram763_run24 : Option (Grid 11) := box36647_12_gram763_run24Rows.map Grid.ofRows
private theorem box36647_12_gram763_run24_eq : (box36647_12_gram763_run16.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a7658765716563844382637243728732769185413210)) = box36647_12_gram763_run24 := by decide +kernel

private def box36647_12_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram763_run24.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a76587657165))).map Grid.toRows)
private def box36647_12_gram763_run32 : Option (Grid 11) := box36647_12_gram763_run32Rows.map Grid.ofRows
private theorem box36647_12_gram763_run32_eq : (box36647_12_gram763_run24.bind (run row36647Orientation.signs 8 0x31203210328782a6317672a58675a76587657165)) = box36647_12_gram763_run32 := by decide +kernel

private def box36647_12_gram763_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram763_run32.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_12_gram763_run40 : Option (Grid 11) := box36647_12_gram763_run40Rows.map Grid.ofRows
private theorem box36647_12_gram763_run40_eq : (box36647_12_gram763_run32.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_12_gram763_run40 := by decide +kernel

private theorem box36647_12_gram763_run : box36647_12_gram762_left.bind (run row36647Orientation.signs 42 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465a2654265716521656154615276913270) = box36647_12_gram763_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465a2654265716521656154615276913270 box36647_12_gram763_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465 box36647_12_gram763_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a491547492 box36647_12_gram763_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x31203210328782a6317672a58675a7658765716563844382637243728732769185413210 box36647_12_gram763_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x31203210328782a6317672a58675a76587657165 box36647_12_gram763_run32_eq (box36647_12_gram763_run40_eq)))))

def box36647_12_gram763 : Tree 11 := .close 42 0x31203210328782a6317672a58675a765876571656384438263724372873276918541321082a981a992a63176716592a49154749263727691a96195614251312092a6a465a2654265716521656154615276913270
private theorem box36647_12_gram763_checked : box36647_12_gram763.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram762_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram763_run (by decide +kernel)

private def box36647_12_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram762_right.bind (run row36647Orientation.signs 8 0x742040a8708380738742a042804270424051825474925042425192a682a642a672a5a765a465a26521658654))).map Grid.toRows)
private def box36647_12_gram764_run0 : Option (Grid 11) := box36647_12_gram764_run0Rows.map Grid.ofRows
private theorem box36647_12_gram764_run0_eq : (box36647_12_gram762_right.bind (run row36647Orientation.signs 8 0x742040a8708380738742a042804270424051825474925042425192a682a642a672a5a765a465a26521658654)) = box36647_12_gram764_run0 := by decide +kernel

private def box36647_12_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram764_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742a042804270424051825474925042425192a6))).map Grid.toRows)
private def box36647_12_gram764_run8 : Option (Grid 11) := box36647_12_gram764_run8Rows.map Grid.ofRows
private theorem box36647_12_gram764_run8_eq : (box36647_12_gram764_run0.bind (run row36647Orientation.signs 8 0x742040a8708380738742a042804270424051825474925042425192a6)) = box36647_12_gram764_run8 := by decide +kernel

private def box36647_12_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram764_run8.bind (run row36647Orientation.signs 6 0x742040a8708380738742a042))).map Grid.toRows)
private def box36647_12_gram764_run16 : Option (Grid 11) := box36647_12_gram764_run16Rows.map Grid.ofRows
private theorem box36647_12_gram764_run16_eq : (box36647_12_gram764_run8.bind (run row36647Orientation.signs 6 0x742040a8708380738742a042)) = box36647_12_gram764_run16 := by decide +kernel

private theorem box36647_12_gram764_run : box36647_12_gram762_right.bind (run row36647Orientation.signs 22 0x742040a8708380738742a042804270424051825474925042425192a682a642a672a5a765a465a26521658654) = box36647_12_gram764_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x742040a8708380738742a042804270424051825474925042425192a682a642a672a5a765a465a26521658654 box36647_12_gram764_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x742040a8708380738742a042804270424051825474925042425192a6 box36647_12_gram764_run8_eq (box36647_12_gram764_run16_eq))

def box36647_12_gram764 : Tree 11 := .close 22 0x742040a8708380738742a042804270424051825474925042425192a682a642a672a5a765a465a26521658654
private theorem box36647_12_gram764_checked : box36647_12_gram764.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram762_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram764_run (by decide +kernel)

def box36647_12_gram762 : Tree 11 := .split 31 0x715474967042769171547496769140517154749292a67496a7917691a9619154715495a6749650427691a961425142a621657694618498649564915495a1 5 6 (63107408756382) box36647_12_gram763 box36647_12_gram764
private theorem box36647_12_gram762_checked : box36647_12_gram762.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram758_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram762_run box36647_12_gram762_left_eq box36647_12_gram762_right_eq box36647_12_gram763_checked box36647_12_gram764_checked

def box36647_12_gram758 : Tree 11 := .split 19 0x95a66152a052a96181a921a661849154615281a921a66184a9649564865491547154a4517451 4 6 (-187378836967209) box36647_12_gram759 box36647_12_gram762
private theorem box36647_12_gram758_checked : box36647_12_gram758.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram748_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram758_run box36647_12_gram758_left_eq box36647_12_gram758_right_eq box36647_12_gram759_checked box36647_12_gram762_checked

def box36647_12_gram748 : Tree 11 := .split 1 0xa265 4 5 (137670265682877) box36647_12_gram749 box36647_12_gram758
private theorem box36647_12_gram748_checked : box36647_12_gram748.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram747_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram748_run box36647_12_gram748_left_eq box36647_12_gram748_right_eq box36647_12_gram749_checked box36647_12_gram758_checked

private def box36647_12_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram747_right.bind (run row36647Orientation.signs 8 0x618481a92165a961618481a96152a961216576949154615221a67465a2656184956486546152))).map Grid.toRows)
private def box36647_12_gram765_run0 : Option (Grid 11) := box36647_12_gram765_run0Rows.map Grid.ofRows
private theorem box36647_12_gram765_run0_eq : (box36647_12_gram747_right.bind (run row36647Orientation.signs 8 0x618481a92165a961618481a96152a961216576949154615221a67465a2656184956486546152)) = box36647_12_gram765_run0 := by decide +kernel

private def box36647_12_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram765_run0.bind (run row36647Orientation.signs 8 0x618481a92165a961618481a96152a961216576949154))).map Grid.toRows)
private def box36647_12_gram765_run8 : Option (Grid 11) := box36647_12_gram765_run8Rows.map Grid.ofRows
private theorem box36647_12_gram765_run8_eq : (box36647_12_gram765_run0.bind (run row36647Orientation.signs 8 0x618481a92165a961618481a96152a961216576949154)) = box36647_12_gram765_run8 := by decide +kernel

private def box36647_12_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram765_run8.bind (run row36647Orientation.signs 3 0x618481a92165))).map Grid.toRows)
private def box36647_12_gram765_run16 : Option (Grid 11) := box36647_12_gram765_run16Rows.map Grid.ofRows
private theorem box36647_12_gram765_run16_eq : (box36647_12_gram765_run8.bind (run row36647Orientation.signs 3 0x618481a92165)) = box36647_12_gram765_run16 := by decide +kernel

private theorem box36647_12_gram765_run : box36647_12_gram747_right.bind (run row36647Orientation.signs 19 0x618481a92165a961618481a96152a961216576949154615221a67465a2656184956486546152) = box36647_12_gram765_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x618481a92165a961618481a96152a961216576949154615221a67465a2656184956486546152 box36647_12_gram765_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x618481a92165a961618481a96152a961216576949154 box36647_12_gram765_run8_eq (box36647_12_gram765_run16_eq))

private def box36647_12_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram765_run16 0 0 4 5 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram765_left : Option (Grid 11) := box36647_12_gram765_leftRows.map Grid.ofRows
private theorem box36647_12_gram765_left_eq : splitChild? row36647Orientation.signs box36647_12_gram765_run16 0 0 4 5 (137670265682877) false = box36647_12_gram765_left := by decide +kernel

private def box36647_12_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram765_run16 0 0 4 5 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram765_right : Option (Grid 11) := box36647_12_gram765_rightRows.map Grid.ofRows
private theorem box36647_12_gram765_right_eq : splitChild? row36647Orientation.signs box36647_12_gram765_run16 0 0 4 5 (137670265682877) true = box36647_12_gram765_right := by decide +kernel

private def box36647_12_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram765_left.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474967691715490419154405182a695648254a05250424251))).map Grid.toRows)
private def box36647_12_gram766_run0 : Option (Grid 11) := box36647_12_gram766_run0Rows.map Grid.ofRows
private theorem box36647_12_gram766_run0_eq : (box36647_12_gram765_left.bind (run row36647Orientation.signs 8 0x715474967691715474967691715474967691715490419154405182a695648254a05250424251)) = box36647_12_gram766_run0 := by decide +kernel

private def box36647_12_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram766_run0.bind (run row36647Orientation.signs 8 0x71547496769171547496769171547496769171549041))).map Grid.toRows)
private def box36647_12_gram766_run8 : Option (Grid 11) := box36647_12_gram766_run8Rows.map Grid.ofRows
private theorem box36647_12_gram766_run8_eq : (box36647_12_gram766_run0.bind (run row36647Orientation.signs 8 0x71547496769171547496769171547496769171549041)) = box36647_12_gram766_run8 := by decide +kernel

private def box36647_12_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram766_run8.bind (run row36647Orientation.signs 3 0x715474967691))).map Grid.toRows)
private def box36647_12_gram766_run16 : Option (Grid 11) := box36647_12_gram766_run16Rows.map Grid.ofRows
private theorem box36647_12_gram766_run16_eq : (box36647_12_gram766_run8.bind (run row36647Orientation.signs 3 0x715474967691)) = box36647_12_gram766_run16 := by decide +kernel

private theorem box36647_12_gram766_run : box36647_12_gram765_left.bind (run row36647Orientation.signs 19 0x715474967691715474967691715474967691715490419154405182a695648254a05250424251) = box36647_12_gram766_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x715474967691715474967691715474967691715490419154405182a695648254a05250424251 box36647_12_gram766_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x71547496769171547496769171547496769171549041 box36647_12_gram766_run8_eq (box36647_12_gram766_run16_eq))

private def box36647_12_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram766_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram766_left : Option (Grid 11) := box36647_12_gram766_leftRows.map Grid.ofRows
private theorem box36647_12_gram766_left_eq : splitChild? row36647Orientation.signs box36647_12_gram766_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram766_left := by decide +kernel

private def box36647_12_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram766_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram766_right : Option (Grid 11) := box36647_12_gram766_rightRows.map Grid.ofRows
private theorem box36647_12_gram766_right_eq : splitChild? row36647Orientation.signs box36647_12_gram766_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram766_right := by decide +kernel

private def box36647_12_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram766_left.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6a4967496a46574656184986495648654))).map Grid.toRows)
private def box36647_12_gram767_run0 : Option (Grid 11) := box36647_12_gram767_run0Rows.map Grid.ofRows
private theorem box36647_12_gram767_run0_eq : (box36647_12_gram766_left.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6a4967496a46574656184986495648654)) = box36647_12_gram767_run0 := by decide +kernel

private def box36647_12_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram767_run0.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6))).map Grid.toRows)
private def box36647_12_gram767_run8 : Option (Grid 11) := box36647_12_gram767_run8Rows.map Grid.ofRows
private theorem box36647_12_gram767_run8_eq : (box36647_12_gram767_run0.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6)) = box36647_12_gram767_run8 := by decide +kernel

private def box36647_12_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram767_run8.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a961))).map Grid.toRows)
private def box36647_12_gram767_run16 : Option (Grid 11) := box36647_12_gram767_run16Rows.map Grid.ofRows
private theorem box36647_12_gram767_run16_eq : (box36647_12_gram767_run8.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a961)) = box36647_12_gram767_run16 := by decide +kernel

private def box36647_12_gram767_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram767_run16.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a6915471547492))).map Grid.toRows)
private def box36647_12_gram767_run24 : Option (Grid 11) := box36647_12_gram767_run24Rows.map Grid.ofRows
private theorem box36647_12_gram767_run24_eq : (box36647_12_gram767_run16.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a6915471547492)) = box36647_12_gram767_run24 := by decide +kernel

private def box36647_12_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram767_run24.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a67496))).map Grid.toRows)
private def box36647_12_gram767_run32 : Option (Grid 11) := box36647_12_gram767_run32Rows.map Grid.ofRows
private theorem box36647_12_gram767_run32_eq : (box36647_12_gram767_run24.bind (run row36647Orientation.signs 8 0x4287749642969276769492748273748287428732324082a67496)) = box36647_12_gram767_run32 := by decide +kernel

private def box36647_12_gram767_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram767_run32.bind (run row36647Orientation.signs 5 0x42877496429692767694))).map Grid.toRows)
private def box36647_12_gram767_run40 : Option (Grid 11) := box36647_12_gram767_run40Rows.map Grid.ofRows
private theorem box36647_12_gram767_run40_eq : (box36647_12_gram767_run32.bind (run row36647Orientation.signs 5 0x42877496429692767694)) = box36647_12_gram767_run40 := by decide +kernel

private theorem box36647_12_gram767_run : box36647_12_gram766_left.bind (run row36647Orientation.signs 45 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6a4967496a46574656184986495648654) = box36647_12_gram767_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6a4967496a46574656184986495648654 box36647_12_gram767_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6 box36647_12_gram767_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a961 box36647_12_gram767_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a6915471547492 box36647_12_gram767_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x4287749642969276769492748273748287428732324082a67496 box36647_12_gram767_run32_eq (box36647_12_gram767_run40_eq)))))

def box36647_12_gram767 : Tree 11 := .close 45 0x4287749642969276769492748273748287428732324082a6749643827691327086a982a691547154749243729562704272a5a765a7917691a9614051749692a4769491547154504242a6a4967496a46574656184986495648654
private theorem box36647_12_gram767_checked : box36647_12_gram767.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram766_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram767_run (by decide +kernel)

private def box36647_12_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram766_right.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a67496915471547691a96142a67496618498649564))).map Grid.toRows)
private def box36647_12_gram768_run0 : Option (Grid 11) := box36647_12_gram768_run0Rows.map Grid.ofRows
private theorem box36647_12_gram768_run0_eq : (box36647_12_gram766_right.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a67496915471547691a96142a67496618498649564)) = box36647_12_gram768_run0 := by decide +kernel

private def box36647_12_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run0.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a674969154))).map Grid.toRows)
private def box36647_12_gram768_run8 : Option (Grid 11) := box36647_12_gram768_run8Rows.map Grid.ofRows
private theorem box36647_12_gram768_run8_eq : (box36647_12_gram768_run0.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a674969154)) = box36647_12_gram768_run8 := by decide +kernel

private def box36647_12_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run8.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a961))).map Grid.toRows)
private def box36647_12_gram768_run16 : Option (Grid 11) := box36647_12_gram768_run16Rows.map Grid.ofRows
private theorem box36647_12_gram768_run16_eq : (box36647_12_gram768_run8.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a961)) = box36647_12_gram768_run16 := by decide +kernel

private def box36647_12_gram768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run16.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691))).map Grid.toRows)
private def box36647_12_gram768_run24 : Option (Grid 11) := box36647_12_gram768_run24Rows.map Grid.ofRows
private theorem box36647_12_gram768_run24_eq : (box36647_12_gram768_run16.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691)) = box36647_12_gram768_run24 := by decide +kernel

private def box36647_12_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run24.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042))).map Grid.toRows)
private def box36647_12_gram768_run32 : Option (Grid 11) := box36647_12_gram768_run32Rows.map Grid.ofRows
private theorem box36647_12_gram768_run32_eq : (box36647_12_gram768_run24.bind (run row36647Orientation.signs 8 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042)) = box36647_12_gram768_run32 := by decide +kernel

private def box36647_12_gram768_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run32.bind (run row36647Orientation.signs 8 0x872082a67083807370828672807287428732827032708730708380737492874280427042))).map Grid.toRows)
private def box36647_12_gram768_run40 : Option (Grid 11) := box36647_12_gram768_run40Rows.map Grid.ofRows
private theorem box36647_12_gram768_run40_eq : (box36647_12_gram768_run32.bind (run row36647Orientation.signs 8 0x872082a67083807370828672807287428732827032708730708380737492874280427042)) = box36647_12_gram768_run40 := by decide +kernel

private def box36647_12_gram768_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run40.bind (run row36647Orientation.signs 8 0x872082a670838073708286728072874287328270))).map Grid.toRows)
private def box36647_12_gram768_run48 : Option (Grid 11) := box36647_12_gram768_run48Rows.map Grid.ofRows
private theorem box36647_12_gram768_run48_eq : (box36647_12_gram768_run40.bind (run row36647Orientation.signs 8 0x872082a670838073708286728072874287328270)) = box36647_12_gram768_run48 := by decide +kernel

private def box36647_12_gram768_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram768_run48.bind (run row36647Orientation.signs 2 0x872082a6))).map Grid.toRows)
private def box36647_12_gram768_run56 : Option (Grid 11) := box36647_12_gram768_run56Rows.map Grid.ofRows
private theorem box36647_12_gram768_run56_eq : (box36647_12_gram768_run48.bind (run row36647Orientation.signs 2 0x872082a6)) = box36647_12_gram768_run56 := by decide +kernel

private theorem box36647_12_gram768_run : box36647_12_gram766_right.bind (run row36647Orientation.signs 58 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a67496915471547691a96142a67496618498649564) = box36647_12_gram768_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a67496915471547691a96142a67496618498649564 box36647_12_gram768_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a674969154 box36647_12_gram768_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a961 box36647_12_gram768_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691 box36647_12_gram768_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042 box36647_12_gram768_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x872082a67083807370828672807287428732827032708730708380737492874280427042 box36647_12_gram768_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x872082a670838073708286728072874287328270 box36647_12_gram768_run48_eq (box36647_12_gram768_run56_eq)))))))

def box36647_12_gram768 : Tree 11 := .close 58 0x872082a6708380737082867280728742873282703270873070838073749287428042704280a9927690a4a084807374928742a042704276919276a47571547492a7917691405172a5a76571545042a7917691a9617496927691547154769195a67496915471547691a96142a67496618498649564
private theorem box36647_12_gram768_checked : box36647_12_gram768.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram766_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram768_run (by decide +kernel)

def box36647_12_gram766 : Tree 11 := .split 19 0x715474967691715474967691715474967691715490419154405182a695648254a05250424251 4 6 (-187378836967209) box36647_12_gram767 box36647_12_gram768
private theorem box36647_12_gram766_checked : box36647_12_gram766.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram765_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram766_run box36647_12_gram766_left_eq box36647_12_gram766_right_eq box36647_12_gram767_checked box36647_12_gram768_checked

private def box36647_12_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram765_right.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a69276746592a4956486548254a4514251))).map Grid.toRows)
private def box36647_12_gram769_run0 : Option (Grid 11) := box36647_12_gram769_run0Rows.map Grid.ofRows
private theorem box36647_12_gram769_run0_eq : (box36647_12_gram765_right.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a69276746592a4956486548254a4514251)) = box36647_12_gram769_run0 := by decide +kernel

private def box36647_12_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run0.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a6))).map Grid.toRows)
private def box36647_12_gram769_run8 : Option (Grid 11) := box36647_12_gram769_run8Rows.map Grid.ofRows
private theorem box36647_12_gram769_run8_eq : (box36647_12_gram769_run0.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a6)) = box36647_12_gram769_run8 := by decide +kernel

private def box36647_12_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run8.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496))).map Grid.toRows)
private def box36647_12_gram769_run16 : Option (Grid 11) := box36647_12_gram769_run16Rows.map Grid.ofRows
private theorem box36647_12_gram769_run16_eq : (box36647_12_gram769_run8.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496)) = box36647_12_gram769_run16 := by decide +kernel

private def box36647_12_gram769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run16.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a7657154))).map Grid.toRows)
private def box36647_12_gram769_run24 : Option (Grid 11) := box36647_12_gram769_run24Rows.map Grid.ofRows
private theorem box36647_12_gram769_run24_eq : (box36647_12_gram769_run16.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a7657154)) = box36647_12_gram769_run24 := by decide +kernel

private def box36647_12_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run24.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a47154))).map Grid.toRows)
private def box36647_12_gram769_run32 : Option (Grid 11) := box36647_12_gram769_run32Rows.map Grid.ofRows
private theorem box36647_12_gram769_run32_eq : (box36647_12_gram769_run24.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a47154)) = box36647_12_gram769_run32 := by decide +kernel

private def box36647_12_gram769_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run32.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a4704250427691))).map Grid.toRows)
private def box36647_12_gram769_run40 : Option (Grid 11) := box36647_12_gram769_run40Rows.map Grid.ofRows
private theorem box36647_12_gram769_run40_eq : (box36647_12_gram769_run32.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a4704250427691)) = box36647_12_gram769_run40 := by decide +kernel

private def box36647_12_gram769_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run40.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a49154749243824372956250424051))).map Grid.toRows)
private def box36647_12_gram769_run48 : Option (Grid 11) := box36647_12_gram769_run48Rows.map Grid.ofRows
private theorem box36647_12_gram769_run48_eq : (box36647_12_gram769_run40.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a49154749243824372956250424051)) = box36647_12_gram769_run48 := by decide +kernel

private def box36647_12_gram769_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run48.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a9614051324042969276))).map Grid.toRows)
private def box36647_12_gram769_run56 : Option (Grid 11) := box36647_12_gram769_run56Rows.map Grid.ofRows
private theorem box36647_12_gram769_run56_eq : (box36647_12_gram769_run48.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a9614051324042969276)) = box36647_12_gram769_run56 := by decide +kernel

private def box36647_12_gram769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run56.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382))).map Grid.toRows)
private def box36647_12_gram769_run64 : Option (Grid 11) := box36647_12_gram769_run64Rows.map Grid.ofRows
private theorem box36647_12_gram769_run64_eq : (box36647_12_gram769_run56.bind (run row36647Orientation.signs 8 0x87434382437287428732324043974297749672a5a78593a4769474824382)) = box36647_12_gram769_run64 := by decide +kernel

private def box36647_12_gram769_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram769_run64.bind (run row36647Orientation.signs 7 0x8743438243728742873232404397))).map Grid.toRows)
private def box36647_12_gram769_run72 : Option (Grid 11) := box36647_12_gram769_run72Rows.map Grid.ofRows
private theorem box36647_12_gram769_run72_eq : (box36647_12_gram769_run64.bind (run row36647Orientation.signs 7 0x8743438243728742873232404397)) = box36647_12_gram769_run72 := by decide +kernel

private theorem box36647_12_gram769_run : box36647_12_gram765_right.bind (run row36647Orientation.signs 79 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a69276746592a4956486548254a4514251) = box36647_12_gram769_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a69276746592a4956486548254a4514251 box36647_12_gram769_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a6 box36647_12_gram769_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496 box36647_12_gram769_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a7657154 box36647_12_gram769_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a47154 box36647_12_gram769_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a4704250427691 box36647_12_gram769_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a49154749243824372956250424051 box36647_12_gram769_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a9614051324042969276 box36647_12_gram769_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x87434382437287428732324043974297749672a5a78593a4769474824382 box36647_12_gram769_run64_eq (box36647_12_gram769_run72_eq)))))))))

def box36647_12_gram769 : Tree 11 := .close 79 0x87434382437287428732324043974297749672a5a78593a4769474824382937285428732a961405132404296927692a4915474924382437295625042405132704296a475a76592a47042504276914051749642969276a475a76592a4715450427691749672a54285a475a76571548542a7917691a9617496715476917496715476917496769491547154956282a69276746592a4956486548254a4514251
private theorem box36647_12_gram769_checked : box36647_12_gram769.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram765_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram769_run (by decide +kernel)

def box36647_12_gram765 : Tree 11 := .split 19 0x618481a92165a961618481a96152a961216576949154615221a67465a2656184956486546152 4 5 (137670265682877) box36647_12_gram766 box36647_12_gram769
private theorem box36647_12_gram765_checked : box36647_12_gram765.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram747_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram765_run box36647_12_gram765_left_eq box36647_12_gram765_right_eq box36647_12_gram766_checked box36647_12_gram769_checked

def box36647_12_gram747 : Tree 11 := .split 7 0x81a921a9a964a496927698648654 5 6 (75534551577465) box36647_12_gram748 box36647_12_gram765
theorem box36647_12_gram747_checked : box36647_12_gram747.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram746_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram747_run box36647_12_gram747_left_eq box36647_12_gram747_right_eq box36647_12_gram748_checked box36647_12_gram765_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
