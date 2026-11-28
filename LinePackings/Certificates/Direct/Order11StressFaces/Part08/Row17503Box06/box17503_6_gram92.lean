module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram92_run : box17503_6_gram91_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram91_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram91_left

private def box17503_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram91_left 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram92_left : Option (Grid 11) := box17503_6_gram92_leftRows.map Grid.ofRows
private theorem box17503_6_gram92_left_eq : splitChild? row17503Orientation.signs box17503_6_gram91_left 0 0 1 10 (70029626330934) false = box17503_6_gram92_left := by decide +kernel

private def box17503_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram91_left 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram92_right : Option (Grid 11) := box17503_6_gram92_rightRows.map Grid.ofRows
private theorem box17503_6_gram92_right_eq : splitChild? row17503Orientation.signs box17503_6_gram91_left 0 0 1 10 (70029626330934) true = box17503_6_gram92_right := by decide +kernel

private theorem box17503_6_gram93_run : box17503_6_gram92_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram92_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram92_left

private def box17503_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram92_left 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram93_left : Option (Grid 11) := box17503_6_gram93_leftRows.map Grid.ofRows
private theorem box17503_6_gram93_left_eq : splitChild? row17503Orientation.signs box17503_6_gram92_left 0 0 8 10 (-171787356780043) false = box17503_6_gram93_left := by decide +kernel

private def box17503_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram92_left 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram93_right : Option (Grid 11) := box17503_6_gram93_rightRows.map Grid.ofRows
private theorem box17503_6_gram93_right_eq : splitChild? row17503Orientation.signs box17503_6_gram92_left 0 0 8 10 (-171787356780043) true = box17503_6_gram93_right := by decide +kernel

private theorem box17503_6_gram94_run : box17503_6_gram93_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram93_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram93_left

private def box17503_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram93_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram94_left : Option (Grid 11) := box17503_6_gram94_leftRows.map Grid.ofRows
private theorem box17503_6_gram94_left_eq : splitChild? row17503Orientation.signs box17503_6_gram93_left 0 0 1 8 (123295766157314) false = box17503_6_gram94_left := by decide +kernel

private def box17503_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram93_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram94_right : Option (Grid 11) := box17503_6_gram94_rightRows.map Grid.ofRows
private theorem box17503_6_gram94_right_eq : splitChild? row17503Orientation.signs box17503_6_gram93_left 0 0 1 8 (123295766157314) true = box17503_6_gram94_right := by decide +kernel

private def box17503_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram94_left.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1a081a0412180a984918484a140818031))).map Grid.toRows)
private def box17503_6_gram95_run0 : Option (Grid 11) := box17503_6_gram95_run0Rows.map Grid.ofRows
private theorem box17503_6_gram95_run0_eq : (box17503_6_gram94_left.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1a081a0412180a984918484a140818031)) = box17503_6_gram95_run0 := by decide +kernel

private def box17503_6_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram95_run0.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1))).map Grid.toRows)
private def box17503_6_gram95_run8 : Option (Grid 11) := box17503_6_gram95_run8Rows.map Grid.ofRows
private theorem box17503_6_gram95_run8_eq : (box17503_6_gram95_run0.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1)) = box17503_6_gram95_run8 := by decide +kernel

private theorem box17503_6_gram95_run : box17503_6_gram94_left.bind (run row17503Orientation.signs 16 0xa08550a2a052a27150a8729697a192a1a081a0412180a984918484a140818031) = box17503_6_gram95_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa08550a2a052a27150a8729697a192a1a081a0412180a984918484a140818031 box17503_6_gram95_run0_eq (box17503_6_gram95_run8_eq)

def box17503_6_gram95 : Tree 11 := .close 16 0xa08550a2a052a27150a8729697a192a1a081a0412180a984918484a140818031
private theorem box17503_6_gram95_checked : box17503_6_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram94_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram95_run (by decide +kernel)

private def box17503_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram94_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a0414031908393814381918484a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram96_run0 : Option (Grid 11) := box17503_6_gram96_run0Rows.map Grid.ofRows
private theorem box17503_6_gram96_run0_eq : (box17503_6_gram94_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a0414031908393814381918484a1a981a0818031)) = box17503_6_gram96_run0 := by decide +kernel

private def box17503_6_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram96_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98090a1a0414031))).map Grid.toRows)
private def box17503_6_gram96_run8 : Option (Grid 11) := box17503_6_gram96_run8Rows.map Grid.ofRows
private theorem box17503_6_gram96_run8_eq : (box17503_6_gram96_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98090a1a0414031)) = box17503_6_gram96_run8 := by decide +kernel

private theorem box17503_6_gram96_run : box17503_6_gram94_right.bind (run row17503Orientation.signs 15 0x90a1a98090a1a98090a1a0414031908393814381918484a1a981a0818031) = box17503_6_gram96_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a98090a1a98090a1a0414031908393814381918484a1a981a0818031 box17503_6_gram96_run0_eq (box17503_6_gram96_run8_eq)

private def box17503_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram96_run8 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram96_left : Option (Grid 11) := box17503_6_gram96_leftRows.map Grid.ofRows
private theorem box17503_6_gram96_left_eq : splitChild? row17503Orientation.signs box17503_6_gram96_run8 0 0 1 10 (57309910024795) false = box17503_6_gram96_left := by decide +kernel

private def box17503_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram96_run8 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram96_right : Option (Grid 11) := box17503_6_gram96_rightRows.map Grid.ofRows
private theorem box17503_6_gram96_right_eq : splitChild? row17503Orientation.signs box17503_6_gram96_run8 0 0 1 10 (57309910024795) true = box17503_6_gram96_right := by decide +kernel

private def box17503_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram96_left.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927697a192a172a1a9802130321021a9927697a172a190a1a041a980))).map Grid.toRows)
private def box17503_6_gram97_run0 : Option (Grid 11) := box17503_6_gram97_run0Rows.map Grid.ofRows
private theorem box17503_6_gram97_run0_eq : (box17503_6_gram96_left.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927697a192a172a1a9802130321021a9927697a172a190a1a041a980)) = box17503_6_gram97_run0 := by decide +kernel

private def box17503_6_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram97_run0.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927697a192a172a1a9802130))).map Grid.toRows)
private def box17503_6_gram97_run8 : Option (Grid 11) := box17503_6_gram97_run8Rows.map Grid.ofRows
private theorem box17503_6_gram97_run8_eq : (box17503_6_gram97_run0.bind (run row17503Orientation.signs 8 0xa852a271823121802130321021a97296927697a192a172a1a9802130)) = box17503_6_gram97_run8 := by decide +kernel

private def box17503_6_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram97_run8.bind (run row17503Orientation.signs 6 0xa852a2718231218021303210))).map Grid.toRows)
private def box17503_6_gram97_run16 : Option (Grid 11) := box17503_6_gram97_run16Rows.map Grid.ofRows
private theorem box17503_6_gram97_run16_eq : (box17503_6_gram97_run8.bind (run row17503Orientation.signs 6 0xa852a2718231218021303210)) = box17503_6_gram97_run16 := by decide +kernel

private theorem box17503_6_gram97_run : box17503_6_gram96_left.bind (run row17503Orientation.signs 22 0xa852a271823121802130321021a97296927697a192a172a1a9802130321021a9927697a172a190a1a041a980) = box17503_6_gram97_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a271823121802130321021a97296927697a192a172a1a9802130321021a9927697a172a190a1a041a980 box17503_6_gram97_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a271823121802130321021a97296927697a192a172a1a9802130 box17503_6_gram97_run8_eq (box17503_6_gram97_run16_eq))

def box17503_6_gram97 : Tree 11 := .close 22 0xa852a271823121802130321021a97296927697a192a172a1a9802130321021a9927697a172a190a1a041a980
private theorem box17503_6_gram97_checked : box17503_6_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram97_run (by decide +kernel)

private def box17503_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram96_right.bind (run row17503Orientation.signs 6 0x918497a184a190a1a081a980))).map Grid.toRows)
private def box17503_6_gram98_run0 : Option (Grid 11) := box17503_6_gram98_run0Rows.map Grid.ofRows
private theorem box17503_6_gram98_run0_eq : (box17503_6_gram96_right.bind (run row17503Orientation.signs 6 0x918497a184a190a1a081a980)) = box17503_6_gram98_run0 := by decide +kernel

private theorem box17503_6_gram98_run : box17503_6_gram96_right.bind (run row17503Orientation.signs 6 0x918497a184a190a1a081a980) = box17503_6_gram98_run0 :=
  box17503_6_gram98_run0_eq

private def box17503_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram98_run0 0 0 8 10 (-184507073086181) false).map Grid.toRows)
private def box17503_6_gram98_left : Option (Grid 11) := box17503_6_gram98_leftRows.map Grid.ofRows
private theorem box17503_6_gram98_left_eq : splitChild? row17503Orientation.signs box17503_6_gram98_run0 0 0 8 10 (-184507073086181) false = box17503_6_gram98_left := by decide +kernel

private def box17503_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram98_run0 0 0 8 10 (-184507073086181) true).map Grid.toRows)
private def box17503_6_gram98_right : Option (Grid 11) := box17503_6_gram98_rightRows.map Grid.ofRows
private theorem box17503_6_gram98_right_eq : splitChild? row17503Orientation.signs box17503_6_gram98_run0 0 0 8 10 (-184507073086181) true = box17503_6_gram98_right := by decide +kernel

private def box17503_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram98_left.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a47483718387a184a192a190a1a081a980))).map Grid.toRows)
private def box17503_6_gram99_run0 : Option (Grid 11) := box17503_6_gram99_run0Rows.map Grid.ofRows
private theorem box17503_6_gram99_run0_eq : (box17503_6_gram98_left.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a47483718387a184a192a190a1a081a980)) = box17503_6_gram99_run0 := by decide +kernel

private def box17503_6_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram99_run0.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a4))).map Grid.toRows)
private def box17503_6_gram99_run8 : Option (Grid 11) := box17503_6_gram99_run8Rows.map Grid.ofRows
private theorem box17503_6_gram99_run8_eq : (box17503_6_gram99_run0.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a4)) = box17503_6_gram99_run8 := by decide +kernel

private def box17503_6_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram99_run8.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a1))).map Grid.toRows)
private def box17503_6_gram99_run16 : Option (Grid 11) := box17503_6_gram99_run16Rows.map Grid.ofRows
private theorem box17503_6_gram99_run16_eq : (box17503_6_gram99_run8.bind (run row17503Orientation.signs 8 0x312021a93298927682a5938497a192a1)) = box17503_6_gram99_run16 := by decide +kernel

private theorem box17503_6_gram99_run : box17503_6_gram98_left.bind (run row17503Orientation.signs 24 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a47483718387a184a192a190a1a081a980) = box17503_6_gram99_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a47483718387a184a192a190a1a081a980 box17503_6_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a4 box17503_6_gram99_run8_eq (box17503_6_gram99_run16_eq))

def box17503_6_gram99 : Tree 11 := .close 24 0x312021a93298927682a5938497a192a172a14381a27121a0a98091a8729671a47483718387a184a192a190a1a081a980
private theorem box17503_6_gram99_checked : box17503_6_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram98_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram99_run (by decide +kernel)

private def box17503_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram98_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_6_gram100_run0 : Option (Grid 11) := box17503_6_gram100_run0Rows.map Grid.ofRows
private theorem box17503_6_gram100_run0_eq : (box17503_6_gram98_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_6_gram100_run0 := by decide +kernel

private theorem box17503_6_gram100_run : box17503_6_gram98_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_6_gram100_run0 :=
  box17503_6_gram100_run0_eq

private def box17503_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram100_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram100_left : Option (Grid 11) := box17503_6_gram100_leftRows.map Grid.ofRows
private theorem box17503_6_gram100_left_eq : splitChild? row17503Orientation.signs box17503_6_gram100_run0 0 0 1 8 (135617603363148) false = box17503_6_gram100_left := by decide +kernel

private def box17503_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram100_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram100_right : Option (Grid 11) := box17503_6_gram100_rightRows.map Grid.ofRows
private theorem box17503_6_gram100_right_eq : splitChild? row17503Orientation.signs box17503_6_gram100_run0 0 0 1 8 (135617603363148) true = box17503_6_gram100_right := by decide +kernel

private def box17503_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram100_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031))).map Grid.toRows)
private def box17503_6_gram101_run0 : Option (Grid 11) := box17503_6_gram101_run0Rows.map Grid.ofRows
private theorem box17503_6_gram101_run0_eq : (box17503_6_gram100_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031)) = box17503_6_gram101_run0 := by decide +kernel

private def box17503_6_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram101_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_6_gram101_run8 : Option (Grid 11) := box17503_6_gram101_run8Rows.map Grid.ofRows
private theorem box17503_6_gram101_run8_eq : (box17503_6_gram101_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_6_gram101_run8 := by decide +kernel

private theorem box17503_6_gram101_run : box17503_6_gram100_left.bind (run row17503Orientation.signs 11 0x927692a172a1a2512180215051a850a85183a0818031) = box17503_6_gram101_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a2512180215051a850a85183a0818031 box17503_6_gram101_run0_eq (box17503_6_gram101_run8_eq)

def box17503_6_gram101 : Tree 11 := .close 11 0x927692a172a1a2512180215051a850a85183a0818031
private theorem box17503_6_gram101_checked : box17503_6_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram101_run (by decide +kernel)

private def box17503_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram100_right.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a0a980512051a850a8a0818031))).map Grid.toRows)
private def box17503_6_gram102_run0 : Option (Grid 11) := box17503_6_gram102_run0Rows.map Grid.ofRows
private theorem box17503_6_gram102_run0_eq : (box17503_6_gram100_right.bind (run row17503Orientation.signs 8 0x927692a172a1a25121a0a980512051a850a8a0818031)) = box17503_6_gram102_run0 := by decide +kernel

private def box17503_6_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram102_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_6_gram102_run8 : Option (Grid 11) := box17503_6_gram102_run8Rows.map Grid.ofRows
private theorem box17503_6_gram102_run8_eq : (box17503_6_gram102_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_6_gram102_run8 := by decide +kernel

private theorem box17503_6_gram102_run : box17503_6_gram100_right.bind (run row17503Orientation.signs 11 0x927692a172a1a25121a0a980512051a850a8a0818031) = box17503_6_gram102_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a25121a0a980512051a850a8a0818031 box17503_6_gram102_run0_eq (box17503_6_gram102_run8_eq)

def box17503_6_gram102 : Tree 11 := .close 11 0x927692a172a1a25121a0a980512051a850a8a0818031
private theorem box17503_6_gram102_checked : box17503_6_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram100_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram102_run (by decide +kernel)

def box17503_6_gram100 : Tree 11 := .split 1 0x53a8 1 8 (135617603363148) box17503_6_gram101 box17503_6_gram102
private theorem box17503_6_gram100_checked : box17503_6_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram98_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram100_run box17503_6_gram100_left_eq box17503_6_gram100_right_eq box17503_6_gram101_checked box17503_6_gram102_checked

def box17503_6_gram98 : Tree 11 := .split 6 0x918497a184a190a1a081a980 8 10 (-184507073086181) box17503_6_gram99 box17503_6_gram100
private theorem box17503_6_gram98_checked : box17503_6_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram96_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram98_run box17503_6_gram98_left_eq box17503_6_gram98_right_eq box17503_6_gram99_checked box17503_6_gram100_checked

def box17503_6_gram96 : Tree 11 := .split 15 0x90a1a98090a1a98090a1a0414031908393814381918484a1a981a0818031 1 10 (57309910024795) box17503_6_gram97 box17503_6_gram98
private theorem box17503_6_gram96_checked : box17503_6_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram94_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram96_run box17503_6_gram96_left_eq box17503_6_gram96_right_eq box17503_6_gram97_checked box17503_6_gram98_checked

def box17503_6_gram94 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram95 box17503_6_gram96
private theorem box17503_6_gram94_checked : box17503_6_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram93_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram94_run box17503_6_gram94_left_eq box17503_6_gram94_right_eq box17503_6_gram95_checked box17503_6_gram96_checked

private def box17503_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram93_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_6_gram103_run0 : Option (Grid 11) := box17503_6_gram103_run0Rows.map Grid.ofRows
private theorem box17503_6_gram103_run0_eq : (box17503_6_gram93_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_6_gram103_run0 := by decide +kernel

private theorem box17503_6_gram103_run : box17503_6_gram93_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_6_gram103_run0 :=
  box17503_6_gram103_run0_eq

private def box17503_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram103_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram103_left : Option (Grid 11) := box17503_6_gram103_leftRows.map Grid.ofRows
private theorem box17503_6_gram103_left_eq : splitChild? row17503Orientation.signs box17503_6_gram103_run0 0 0 1 8 (123295766157314) false = box17503_6_gram103_left := by decide +kernel

private def box17503_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram103_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram103_right : Option (Grid 11) := box17503_6_gram103_rightRows.map Grid.ofRows
private theorem box17503_6_gram103_right_eq : splitChild? row17503Orientation.signs box17503_6_gram103_run0 0 0 1 8 (123295766157314) true = box17503_6_gram103_right := by decide +kernel

private def box17503_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram103_left.bind (run row17503Orientation.signs 8 0x21a72187729692a19781a2818271a251218051a8518791847183518387a184a1a98187318031))).map Grid.toRows)
private def box17503_6_gram104_run0 : Option (Grid 11) := box17503_6_gram104_run0Rows.map Grid.ofRows
private theorem box17503_6_gram104_run0_eq : (box17503_6_gram103_left.bind (run row17503Orientation.signs 8 0x21a72187729692a19781a2818271a251218051a8518791847183518387a184a1a98187318031)) = box17503_6_gram104_run0 := by decide +kernel

private def box17503_6_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram104_run0.bind (run row17503Orientation.signs 8 0x21a72187729692a19781a2818271a251218051a85187))).map Grid.toRows)
private def box17503_6_gram104_run8 : Option (Grid 11) := box17503_6_gram104_run8Rows.map Grid.ofRows
private theorem box17503_6_gram104_run8_eq : (box17503_6_gram104_run0.bind (run row17503Orientation.signs 8 0x21a72187729692a19781a2818271a251218051a85187)) = box17503_6_gram104_run8 := by decide +kernel

private def box17503_6_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram104_run8.bind (run row17503Orientation.signs 3 0x21a721877296))).map Grid.toRows)
private def box17503_6_gram104_run16 : Option (Grid 11) := box17503_6_gram104_run16Rows.map Grid.ofRows
private theorem box17503_6_gram104_run16_eq : (box17503_6_gram104_run8.bind (run row17503Orientation.signs 3 0x21a721877296)) = box17503_6_gram104_run16 := by decide +kernel

private theorem box17503_6_gram104_run : box17503_6_gram103_left.bind (run row17503Orientation.signs 19 0x21a72187729692a19781a2818271a251218051a8518791847183518387a184a1a98187318031) = box17503_6_gram104_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a72187729692a19781a2818271a251218051a8518791847183518387a184a1a98187318031 box17503_6_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a72187729692a19781a2818271a251218051a85187 box17503_6_gram104_run8_eq (box17503_6_gram104_run16_eq))

def box17503_6_gram104 : Tree 11 := .close 19 0x21a72187729692a19781a2818271a251218051a8518791847183518387a184a1a98187318031
private theorem box17503_6_gram104_checked : box17503_6_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram104_run (by decide +kernel)

private def box17503_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram103_right.bind (run row17503Orientation.signs 7 0x518353a8a3414031438184a18031))).map Grid.toRows)
private def box17503_6_gram105_run0 : Option (Grid 11) := box17503_6_gram105_run0Rows.map Grid.ofRows
private theorem box17503_6_gram105_run0_eq : (box17503_6_gram103_right.bind (run row17503Orientation.signs 7 0x518353a8a3414031438184a18031)) = box17503_6_gram105_run0 := by decide +kernel

private theorem box17503_6_gram105_run : box17503_6_gram103_right.bind (run row17503Orientation.signs 7 0x518353a8a3414031438184a18031) = box17503_6_gram105_run0 :=
  box17503_6_gram105_run0_eq

private def box17503_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram105_run0 0 0 1 10 (57309910024795) false).map Grid.toRows)
private def box17503_6_gram105_left : Option (Grid 11) := box17503_6_gram105_leftRows.map Grid.ofRows
private theorem box17503_6_gram105_left_eq : splitChild? row17503Orientation.signs box17503_6_gram105_run0 0 0 1 10 (57309910024795) false = box17503_6_gram105_left := by decide +kernel

private def box17503_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram105_run0 0 0 1 10 (57309910024795) true).map Grid.toRows)
private def box17503_6_gram105_right : Option (Grid 11) := box17503_6_gram105_rightRows.map Grid.ofRows
private theorem box17503_6_gram105_right_eq : splitChild? row17503Orientation.signs box17503_6_gram105_run0 0 0 1 10 (57309910024795) true = box17503_6_gram105_right := by decide +kernel

private def box17503_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram105_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a98090838753904375a19381438151a8918484a1a081a041))).map Grid.toRows)
private def box17503_6_gram106_run0 : Option (Grid 11) := box17503_6_gram106_run0Rows.map Grid.ofRows
private theorem box17503_6_gram106_run0_eq : (box17503_6_gram105_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a98090838753904375a19381438151a8918484a1a081a041)) = box17503_6_gram106_run0 := by decide +kernel

private def box17503_6_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram106_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a980908387539043))).map Grid.toRows)
private def box17503_6_gram106_run8 : Option (Grid 11) := box17503_6_gram106_run8Rows.map Grid.ofRows
private theorem box17503_6_gram106_run8_eq : (box17503_6_gram106_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a980908387539043)) = box17503_6_gram106_run8 := by decide +kernel

private def box17503_6_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram106_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1))).map Grid.toRows)
private def box17503_6_gram106_run16 : Option (Grid 11) := box17503_6_gram106_run16Rows.map Grid.ofRows
private theorem box17503_6_gram106_run16_eq : (box17503_6_gram106_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1)) = box17503_6_gram106_run16 := by decide +kernel

private def box17503_6_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram106_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1))).map Grid.toRows)
private def box17503_6_gram106_run24 : Option (Grid 11) := box17503_6_gram106_run24Rows.map Grid.ofRows
private theorem box17503_6_gram106_run24_eq : (box17503_6_gram106_run16.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a28582a172a1)) = box17503_6_gram106_run24 := by decide +kernel

private def box17503_6_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram106_run24.bind (run row17503Orientation.signs 1 0x2180))).map Grid.toRows)
private def box17503_6_gram106_run32 : Option (Grid 11) := box17503_6_gram106_run32Rows.map Grid.ofRows
private theorem box17503_6_gram106_run32_eq : (box17503_6_gram106_run24.bind (run row17503Orientation.signs 1 0x2180)) = box17503_6_gram106_run32 := by decide +kernel

private theorem box17503_6_gram106_run : box17503_6_gram105_left.bind (run row17503Orientation.signs 33 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a98090838753904375a19381438151a8918484a1a081a041) = box17503_6_gram106_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a98090838753904375a19381438151a8918484a1a081a041 box17503_6_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a980908387539043 box17503_6_gram106_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1 box17503_6_gram106_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x218021308210321021a99276a28582a172a1 box17503_6_gram106_run24_eq (box17503_6_gram106_run32_eq))))

def box17503_6_gram106 : Tree 11 := .close 33 0x218021308210321021a99276a28582a172a1a2512130321021a95187927675a172a1a251518797a187a1a98090838753904375a19381438151a8918484a1a081a041
private theorem box17503_6_gram106_checked : box17503_6_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram106_run (by decide +kernel)

private def box17503_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram105_right.bind (run row17503Orientation.signs 8 0x51839083904393814381a03153a8918484a1a381a371))).map Grid.toRows)
private def box17503_6_gram107_run0 : Option (Grid 11) := box17503_6_gram107_run0Rows.map Grid.ofRows
private theorem box17503_6_gram107_run0_eq : (box17503_6_gram105_right.bind (run row17503Orientation.signs 8 0x51839083904393814381a03153a8918484a1a381a371)) = box17503_6_gram107_run0 := by decide +kernel

private def box17503_6_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram107_run0.bind (run row17503Orientation.signs 3 0x518390839043))).map Grid.toRows)
private def box17503_6_gram107_run8 : Option (Grid 11) := box17503_6_gram107_run8Rows.map Grid.ofRows
private theorem box17503_6_gram107_run8_eq : (box17503_6_gram107_run0.bind (run row17503Orientation.signs 3 0x518390839043)) = box17503_6_gram107_run8 := by decide +kernel

private theorem box17503_6_gram107_run : box17503_6_gram105_right.bind (run row17503Orientation.signs 11 0x51839083904393814381a03153a8918484a1a381a371) = box17503_6_gram107_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51839083904393814381a03153a8918484a1a381a371 box17503_6_gram107_run0_eq (box17503_6_gram107_run8_eq)

private def box17503_6_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram107_run8 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram107_left : Option (Grid 11) := box17503_6_gram107_leftRows.map Grid.ofRows
private theorem box17503_6_gram107_left_eq : splitChild? row17503Orientation.signs box17503_6_gram107_run8 0 0 8 10 (-159067640473905) false = box17503_6_gram107_left := by decide +kernel

private def box17503_6_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram107_run8 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram107_right : Option (Grid 11) := box17503_6_gram107_rightRows.map Grid.ofRows
private theorem box17503_6_gram107_right_eq : splitChild? row17503Orientation.signs box17503_6_gram107_run8 0 0 8 10 (-159067640473905) true = box17503_6_gram107_right := by decide +kernel

private def box17503_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram107_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a98075a190a1a251a98051a8918484a1a081))).map Grid.toRows)
private def box17503_6_gram108_run0 : Option (Grid 11) := box17503_6_gram108_run0Rows.map Grid.ofRows
private theorem box17503_6_gram108_run0_eq : (box17503_6_gram107_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a98075a190a1a251a98051a8918484a1a081)) = box17503_6_gram108_run0 := by decide +kernel

private def box17503_6_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram108_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980))).map Grid.toRows)
private def box17503_6_gram108_run8 : Option (Grid 11) := box17503_6_gram108_run8Rows.map Grid.ofRows
private theorem box17503_6_gram108_run8_eq : (box17503_6_gram108_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980)) = box17503_6_gram108_run8 := by decide +kernel

private theorem box17503_6_gram108_run : box17503_6_gram107_left.bind (run row17503Orientation.signs 16 0xa21021a9927697a1a251725121a0a98075a190a1a251a98051a8918484a1a081) = box17503_6_gram108_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a9927697a1a251725121a0a98075a190a1a251a98051a8918484a1a081 box17503_6_gram108_run0_eq (box17503_6_gram108_run8_eq)

def box17503_6_gram108 : Tree 11 := .close 16 0xa21021a9927697a1a251725121a0a98075a190a1a251a98051a8918484a1a081
private theorem box17503_6_gram108_checked : box17503_6_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram107_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram108_run (by decide +kernel)

private def box17503_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram107_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1a251a98051a850a8918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram109_run0 : Option (Grid 11) := box17503_6_gram109_run0Rows.map Grid.ofRows
private theorem box17503_6_gram109_run0_eq : (box17503_6_gram107_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1a251a98051a850a8918487a184a1a081)) = box17503_6_gram109_run0 := by decide +kernel

private def box17503_6_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram109_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1))).map Grid.toRows)
private def box17503_6_gram109_run8 : Option (Grid 11) := box17503_6_gram109_run8Rows.map Grid.ofRows
private theorem box17503_6_gram109_run8_eq : (box17503_6_gram109_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1)) = box17503_6_gram109_run8 := by decide +kernel

private def box17503_6_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram109_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a0a980))).map Grid.toRows)
private def box17503_6_gram109_run16 : Option (Grid 11) := box17503_6_gram109_run16Rows.map Grid.ofRows
private theorem box17503_6_gram109_run16_eq : (box17503_6_gram109_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a0a980)) = box17503_6_gram109_run16 := by decide +kernel

private theorem box17503_6_gram109_run : box17503_6_gram107_right.bind (run row17503Orientation.signs 24 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1a251a98051a850a8918487a184a1a081) = box17503_6_gram109_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1a251a98051a850a8918487a184a1a081 box17503_6_gram109_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1 box17503_6_gram109_run8_eq (box17503_6_gram109_run16_eq))

def box17503_6_gram109 : Tree 11 := .close 24 0x21a77296a28592a1a25182a021a0a98021a9518792769062605297a175a172a1a251a98051a850a8918487a184a1a081
private theorem box17503_6_gram109_checked : box17503_6_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram107_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram109_run (by decide +kernel)

def box17503_6_gram107 : Tree 11 := .split 11 0x51839083904393814381a03153a8918484a1a381a371 8 10 (-159067640473905) box17503_6_gram108 box17503_6_gram109
private theorem box17503_6_gram107_checked : box17503_6_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram105_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram107_run box17503_6_gram107_left_eq box17503_6_gram107_right_eq box17503_6_gram108_checked box17503_6_gram109_checked

def box17503_6_gram105 : Tree 11 := .split 7 0x518353a8a3414031438184a18031 1 10 (57309910024795) box17503_6_gram106 box17503_6_gram107
private theorem box17503_6_gram105_checked : box17503_6_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram105_run box17503_6_gram105_left_eq box17503_6_gram105_right_eq box17503_6_gram106_checked box17503_6_gram107_checked

def box17503_6_gram103 : Tree 11 := .split 1 0x75a8 1 8 (123295766157314) box17503_6_gram104 box17503_6_gram105
private theorem box17503_6_gram103_checked : box17503_6_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram93_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram103_run box17503_6_gram103_left_eq box17503_6_gram103_right_eq box17503_6_gram104_checked box17503_6_gram105_checked

def box17503_6_gram93 : Tree 11 := .split 0 0x0 8 10 (-171787356780043) box17503_6_gram94 box17503_6_gram103
private theorem box17503_6_gram93_checked : box17503_6_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram92_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram93_run box17503_6_gram93_left_eq box17503_6_gram93_right_eq box17503_6_gram94_checked box17503_6_gram103_checked

private def box17503_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram92_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_6_gram110_run0 : Option (Grid 11) := box17503_6_gram110_run0Rows.map Grid.ofRows
private theorem box17503_6_gram110_run0_eq : (box17503_6_gram92_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_6_gram110_run0 := by decide +kernel

private theorem box17503_6_gram110_run : box17503_6_gram92_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_6_gram110_run0 :=
  box17503_6_gram110_run0_eq

private def box17503_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram110_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram110_left : Option (Grid 11) := box17503_6_gram110_leftRows.map Grid.ofRows
private theorem box17503_6_gram110_left_eq : splitChild? row17503Orientation.signs box17503_6_gram110_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram110_left := by decide +kernel

private def box17503_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram110_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram110_right : Option (Grid 11) := box17503_6_gram110_rightRows.map Grid.ofRows
private theorem box17503_6_gram110_right_eq : splitChild? row17503Orientation.signs box17503_6_gram110_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram110_right := by decide +kernel

private theorem box17503_6_gram111_run : box17503_6_gram110_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram110_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram110_left

private def box17503_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram110_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram111_left : Option (Grid 11) := box17503_6_gram111_leftRows.map Grid.ofRows
private theorem box17503_6_gram111_left_eq : splitChild? row17503Orientation.signs box17503_6_gram110_left 0 0 1 8 (123295766157314) false = box17503_6_gram111_left := by decide +kernel

private def box17503_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram110_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram111_right : Option (Grid 11) := box17503_6_gram111_rightRows.map Grid.ofRows
private theorem box17503_6_gram111_right_eq : splitChild? row17503Orientation.signs box17503_6_gram110_left 0 0 1 8 (123295766157314) true = box17503_6_gram111_right := by decide +kernel

private def box17503_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram111_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231218082a5a28597a1823132102180918484a1a9818031))).map Grid.toRows)
private def box17503_6_gram112_run0 : Option (Grid 11) := box17503_6_gram112_run0Rows.map Grid.ofRows
private theorem box17503_6_gram112_run0_eq : (box17503_6_gram111_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231218082a5a28597a1823132102180918484a1a9818031)) = box17503_6_gram112_run0 := by decide +kernel

private def box17503_6_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram112_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231218082a5a285))).map Grid.toRows)
private def box17503_6_gram112_run8 : Option (Grid 11) := box17503_6_gram112_run8Rows.map Grid.ofRows
private theorem box17503_6_gram112_run8_eq : (box17503_6_gram112_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592a172a18231218082a5a285)) = box17503_6_gram112_run8 := by decide +kernel

private def box17503_6_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram112_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_6_gram112_run16 : Option (Grid 11) := box17503_6_gram112_run16Rows.map Grid.ofRows
private theorem box17503_6_gram112_run16_eq : (box17503_6_gram112_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_6_gram112_run16 := by decide +kernel

private theorem box17503_6_gram112_run : box17503_6_gram111_left.bind (run row17503Orientation.signs 18 0x21a772969276a28592a172a18231218082a5a28597a1823132102180918484a1a9818031) = box17503_6_gram112_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a772969276a28592a172a18231218082a5a28597a1823132102180918484a1a9818031 box17503_6_gram112_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a28592a172a18231218082a5a285 box17503_6_gram112_run8_eq (box17503_6_gram112_run16_eq))

def box17503_6_gram112 : Tree 11 := .close 18 0x21a772969276a28592a172a18231218082a5a28597a1823132102180918484a1a9818031
private theorem box17503_6_gram112_checked : box17503_6_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram111_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram112_run (by decide +kernel)

private def box17503_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram111_right.bind (run row17503Orientation.signs 8 0xa04140317483438191a8908387a184a19381a0818031))).map Grid.toRows)
private def box17503_6_gram113_run0 : Option (Grid 11) := box17503_6_gram113_run0Rows.map Grid.ofRows
private theorem box17503_6_gram113_run0_eq : (box17503_6_gram111_right.bind (run row17503Orientation.signs 8 0xa04140317483438191a8908387a184a19381a0818031)) = box17503_6_gram113_run0 := by decide +kernel

private def box17503_6_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram113_run0.bind (run row17503Orientation.signs 3 0xa04140317483))).map Grid.toRows)
private def box17503_6_gram113_run8 : Option (Grid 11) := box17503_6_gram113_run8Rows.map Grid.ofRows
private theorem box17503_6_gram113_run8_eq : (box17503_6_gram113_run0.bind (run row17503Orientation.signs 3 0xa04140317483)) = box17503_6_gram113_run8 := by decide +kernel

private theorem box17503_6_gram113_run : box17503_6_gram111_right.bind (run row17503Orientation.signs 11 0xa04140317483438191a8908387a184a19381a0818031) = box17503_6_gram113_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa04140317483438191a8908387a184a19381a0818031 box17503_6_gram113_run0_eq (box17503_6_gram113_run8_eq)

private def box17503_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram113_run8 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram113_left : Option (Grid 11) := box17503_6_gram113_leftRows.map Grid.ofRows
private theorem box17503_6_gram113_left_eq : splitChild? row17503Orientation.signs box17503_6_gram113_run8 0 0 1 10 (82749342637072) false = box17503_6_gram113_left := by decide +kernel

private def box17503_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram113_run8 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram113_right : Option (Grid 11) := box17503_6_gram113_rightRows.map Grid.ofRows
private theorem box17503_6_gram113_right_eq : splitChild? row17503Orientation.signs box17503_6_gram113_run8 0 0 1 10 (82749342637072) true = box17503_6_gram113_right := by decide +kernel

private def box17503_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram113_left.bind (run row17503Orientation.signs 8 0x4276729697a192a172a1a980321064a7718387a174a1908121a071a4718374a190a1a941a041))).map Grid.toRows)
private def box17503_6_gram114_run0 : Option (Grid 11) := box17503_6_gram114_run0Rows.map Grid.ofRows
private theorem box17503_6_gram114_run0_eq : (box17503_6_gram113_left.bind (run row17503Orientation.signs 8 0x4276729697a192a172a1a980321064a7718387a174a1908121a071a4718374a190a1a941a041)) = box17503_6_gram114_run0 := by decide +kernel

private def box17503_6_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram114_run0.bind (run row17503Orientation.signs 8 0x4276729697a192a172a1a980321064a7718387a174a1))).map Grid.toRows)
private def box17503_6_gram114_run8 : Option (Grid 11) := box17503_6_gram114_run8Rows.map Grid.ofRows
private theorem box17503_6_gram114_run8_eq : (box17503_6_gram114_run0.bind (run row17503Orientation.signs 8 0x4276729697a192a172a1a980321064a7718387a174a1)) = box17503_6_gram114_run8 := by decide +kernel

private def box17503_6_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram114_run8.bind (run row17503Orientation.signs 3 0x4276729697a1))).map Grid.toRows)
private def box17503_6_gram114_run16 : Option (Grid 11) := box17503_6_gram114_run16Rows.map Grid.ofRows
private theorem box17503_6_gram114_run16_eq : (box17503_6_gram114_run8.bind (run row17503Orientation.signs 3 0x4276729697a1)) = box17503_6_gram114_run16 := by decide +kernel

private theorem box17503_6_gram114_run : box17503_6_gram113_left.bind (run row17503Orientation.signs 19 0x4276729697a192a172a1a980321064a7718387a174a1908121a071a4718374a190a1a941a041) = box17503_6_gram114_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4276729697a192a172a1a980321064a7718387a174a1908121a071a4718374a190a1a941a041 box17503_6_gram114_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4276729697a192a172a1a980321064a7718387a174a1 box17503_6_gram114_run8_eq (box17503_6_gram114_run16_eq))

private def box17503_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram114_run16 0 0 8 10 (-184507073086181) false).map Grid.toRows)
private def box17503_6_gram114_left : Option (Grid 11) := box17503_6_gram114_leftRows.map Grid.ofRows
private theorem box17503_6_gram114_left_eq : splitChild? row17503Orientation.signs box17503_6_gram114_run16 0 0 8 10 (-184507073086181) false = box17503_6_gram114_left := by decide +kernel

private def box17503_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram114_run16 0 0 8 10 (-184507073086181) true).map Grid.toRows)
private def box17503_6_gram114_right : Option (Grid 11) := box17503_6_gram114_rightRows.map Grid.ofRows
private theorem box17503_6_gram114_right_eq : splitChild? row17503Orientation.signs box17503_6_gram114_run16 0 0 8 10 (-184507073086181) true = box17503_6_gram114_right := by decide +kernel

private def box17503_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram114_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980))).map Grid.toRows)
private def box17503_6_gram115_run0 : Option (Grid 11) := box17503_6_gram115_run0Rows.map Grid.ofRows
private theorem box17503_6_gram115_run0_eq : (box17503_6_gram114_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980)) = box17503_6_gram115_run0 := by decide +kernel

private def box17503_6_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram115_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a8))).map Grid.toRows)
private def box17503_6_gram115_run8 : Option (Grid 11) := box17503_6_gram115_run8Rows.map Grid.ofRows
private theorem box17503_6_gram115_run8_eq : (box17503_6_gram115_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a091a8)) = box17503_6_gram115_run8 := by decide +kernel

private def box17503_6_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram115_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285))).map Grid.toRows)
private def box17503_6_gram115_run16 : Option (Grid 11) := box17503_6_gram115_run16Rows.map Grid.ofRows
private theorem box17503_6_gram115_run16_eq : (box17503_6_gram115_run8.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285)) = box17503_6_gram115_run16 := by decide +kernel

private theorem box17503_6_gram115_run : box17503_6_gram114_left.bind (run row17503Orientation.signs 21 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980) = box17503_6_gram115_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980 box17503_6_gram115_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a72187729682a5a285824397a192a14381a27142a021a091a8 box17503_6_gram115_run8_eq (box17503_6_gram115_run16_eq))

def box17503_6_gram115 : Tree 11 := .close 21 0x21a72187729682a5a285824397a192a14381a27142a021a091a87296718387a184a192a140a1a081a980
private theorem box17503_6_gram115_checked : box17503_6_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram114_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram115_run (by decide +kernel)

private def box17503_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram114_right.bind (run row17503Orientation.signs 4 0x53a8a38553a8a385))).map Grid.toRows)
private def box17503_6_gram116_run0 : Option (Grid 11) := box17503_6_gram116_run0Rows.map Grid.ofRows
private theorem box17503_6_gram116_run0_eq : (box17503_6_gram114_right.bind (run row17503Orientation.signs 4 0x53a8a38553a8a385)) = box17503_6_gram116_run0 := by decide +kernel

private theorem box17503_6_gram116_run : box17503_6_gram114_right.bind (run row17503Orientation.signs 4 0x53a8a38553a8a385) = box17503_6_gram116_run0 :=
  box17503_6_gram116_run0_eq

private def box17503_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram116_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram116_left : Option (Grid 11) := box17503_6_gram116_leftRows.map Grid.ofRows
private theorem box17503_6_gram116_left_eq : splitChild? row17503Orientation.signs box17503_6_gram116_run0 0 0 1 8 (135617603363148) false = box17503_6_gram116_left := by decide +kernel

private def box17503_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram116_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram116_right : Option (Grid 11) := box17503_6_gram116_rightRows.map Grid.ofRows
private theorem box17503_6_gram116_right_eq : splitChild? row17503Orientation.signs box17503_6_gram116_run0 0 0 1 8 (135617603363148) true = box17503_6_gram116_right := by decide +kernel

private def box17503_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram116_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031))).map Grid.toRows)
private def box17503_6_gram117_run0 : Option (Grid 11) := box17503_6_gram117_run0Rows.map Grid.ofRows
private theorem box17503_6_gram117_run0_eq : (box17503_6_gram116_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031)) = box17503_6_gram117_run0 := by decide +kernel

private theorem box17503_6_gram117_run : box17503_6_gram116_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031) = box17503_6_gram117_run0 :=
  box17503_6_gram117_run0_eq

def box17503_6_gram117 : Tree 11 := .close 8 0x927692a172a1a251218051a851838031
private theorem box17503_6_gram117_checked : box17503_6_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram116_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram117_run (by decide +kernel)

private def box17503_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram116_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a980718387a184a1a081908140818031))).map Grid.toRows)
private def box17503_6_gram118_run0 : Option (Grid 11) := box17503_6_gram118_run0Rows.map Grid.ofRows
private theorem box17503_6_gram118_run0_eq : (box17503_6_gram116_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a980718387a184a1a081908140818031)) = box17503_6_gram118_run0 := by decide +kernel

private def box17503_6_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram118_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0))).map Grid.toRows)
private def box17503_6_gram118_run8 : Option (Grid 11) := box17503_6_gram118_run8Rows.map Grid.ofRows
private theorem box17503_6_gram118_run8_eq : (box17503_6_gram118_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0)) = box17503_6_gram118_run8 := by decide +kernel

private def box17503_6_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram118_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_6_gram118_run16 : Option (Grid 11) := box17503_6_gram118_run16Rows.map Grid.ofRows
private theorem box17503_6_gram118_run16_eq : (box17503_6_gram118_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_6_gram118_run16 := by decide +kernel

private theorem box17503_6_gram118_run : box17503_6_gram116_right.bind (run row17503Orientation.signs 17 0x21a77296a285824397a192a1438142a021a0a980718387a184a1a081908140818031) = box17503_6_gram118_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a285824397a192a1438142a021a0a980718387a184a1a081908140818031 box17503_6_gram118_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285824397a192a1438142a021a0 box17503_6_gram118_run8_eq (box17503_6_gram118_run16_eq))

def box17503_6_gram118 : Tree 11 := .close 17 0x21a77296a285824397a192a1438142a021a0a980718387a184a1a081908140818031
private theorem box17503_6_gram118_checked : box17503_6_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram116_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram118_run (by decide +kernel)

def box17503_6_gram116 : Tree 11 := .split 4 0x53a8a38553a8a385 1 8 (135617603363148) box17503_6_gram117 box17503_6_gram118
private theorem box17503_6_gram116_checked : box17503_6_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram116_run box17503_6_gram116_left_eq box17503_6_gram116_right_eq box17503_6_gram117_checked box17503_6_gram118_checked

def box17503_6_gram114 : Tree 11 := .split 19 0x4276729697a192a172a1a980321064a7718387a174a1908121a071a4718374a190a1a941a041 8 10 (-184507073086181) box17503_6_gram115 box17503_6_gram116
private theorem box17503_6_gram114_checked : box17503_6_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram114_run box17503_6_gram114_left_eq box17503_6_gram114_right_eq box17503_6_gram115_checked box17503_6_gram116_checked

private def box17503_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram113_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a891a4718387a1a081))).map Grid.toRows)
private def box17503_6_gram119_run0 : Option (Grid 11) := box17503_6_gram119_run0Rows.map Grid.ofRows
private theorem box17503_6_gram119_run0_eq : (box17503_6_gram113_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a891a4718387a1a081)) = box17503_6_gram119_run0 := by decide +kernel

private def box17503_6_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram119_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a1))).map Grid.toRows)
private def box17503_6_gram119_run8 : Option (Grid 11) := box17503_6_gram119_run8Rows.map Grid.ofRows
private theorem box17503_6_gram119_run8_eq : (box17503_6_gram119_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2713210729697a1)) = box17503_6_gram119_run8 := by decide +kernel

private def box17503_6_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram119_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_6_gram119_run16 : Option (Grid 11) := box17503_6_gram119_run16Rows.map Grid.ofRows
private theorem box17503_6_gram119_run16_eq : (box17503_6_gram119_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_6_gram119_run16 := by decide +kernel

private theorem box17503_6_gram119_run : box17503_6_gram113_right.bind (run row17503Orientation.signs 19 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a891a4718387a1a081) = box17503_6_gram119_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a891a4718387a1a081 box17503_6_gram119_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a18231218082a5a2713210729697a1 box17503_6_gram119_run8_eq (box17503_6_gram119_run16_eq))

def box17503_6_gram119 : Tree 11 := .close 19 0x21a77296a28592a18231218082a5a2713210729697a192a1a94121a091a891a4718387a1a081
private theorem box17503_6_gram119_checked : box17503_6_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram113_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram119_run (by decide +kernel)

def box17503_6_gram113 : Tree 11 := .split 11 0xa04140317483438191a8908387a184a19381a0818031 1 10 (82749342637072) box17503_6_gram114 box17503_6_gram119
private theorem box17503_6_gram113_checked : box17503_6_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram111_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram113_run box17503_6_gram113_left_eq box17503_6_gram113_right_eq box17503_6_gram114_checked box17503_6_gram119_checked

def box17503_6_gram111 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram112 box17503_6_gram113
private theorem box17503_6_gram111_checked : box17503_6_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram110_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram111_run box17503_6_gram111_left_eq box17503_6_gram111_right_eq box17503_6_gram112_checked box17503_6_gram113_checked

private theorem box17503_6_gram120_run : box17503_6_gram110_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram110_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram110_right

private def box17503_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram110_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram120_left : Option (Grid 11) := box17503_6_gram120_leftRows.map Grid.ofRows
private theorem box17503_6_gram120_left_eq : splitChild? row17503Orientation.signs box17503_6_gram110_right 0 0 1 8 (123295766157314) false = box17503_6_gram120_left := by decide +kernel

private def box17503_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram110_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram120_right : Option (Grid 11) := box17503_6_gram120_rightRows.map Grid.ofRows
private theorem box17503_6_gram120_right_eq : splitChild? row17503Orientation.signs box17503_6_gram110_right 0 0 1 8 (123295766157314) true = box17503_6_gram120_right := by decide +kernel

private def box17503_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram120_left.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a9803210a081a04190412180708140818031))).map Grid.toRows)
private def box17503_6_gram121_run0 : Option (Grid 11) := box17503_6_gram121_run0Rows.map Grid.ofRows
private theorem box17503_6_gram121_run0_eq : (box17503_6_gram120_left.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a9803210a081a04190412180708140818031)) = box17503_6_gram121_run0 := by decide +kernel

private def box17503_6_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram121_run0.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a980))).map Grid.toRows)
private def box17503_6_gram121_run8 : Option (Grid 11) := box17503_6_gram121_run8Rows.map Grid.ofRows
private theorem box17503_6_gram121_run8_eq : (box17503_6_gram121_run0.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a980)) = box17503_6_gram121_run8 := by decide +kernel

private def box17503_6_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram121_run8.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280))).map Grid.toRows)
private def box17503_6_gram121_run16 : Option (Grid 11) := box17503_6_gram121_run16Rows.map Grid.ofRows
private theorem box17503_6_gram121_run16_eq : (box17503_6_gram121_run8.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280)) = box17503_6_gram121_run16 := by decide +kernel

private def box17503_6_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram121_run16.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a4))).map Grid.toRows)
private def box17503_6_gram121_run24 : Option (Grid 11) := box17503_6_gram121_run24Rows.map Grid.ofRows
private theorem box17503_6_gram121_run24_eq : (box17503_6_gram121_run16.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a4)) = box17503_6_gram121_run24 := by decide +kernel

private def box17503_6_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram121_run24.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a0))).map Grid.toRows)
private def box17503_6_gram121_run32 : Option (Grid 11) := box17503_6_gram121_run32Rows.map Grid.ofRows
private theorem box17503_6_gram121_run32_eq : (box17503_6_gram121_run24.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a0)) = box17503_6_gram121_run32 := by decide +kernel

private def box17503_6_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram121_run32.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372))).map Grid.toRows)
private def box17503_6_gram121_run40 : Option (Grid 11) := box17503_6_gram121_run40Rows.map Grid.ofRows
private theorem box17503_6_gram121_run40_eq : (box17503_6_gram121_run32.bind (run row17503Orientation.signs 8 0x8064645354a2869265928492958260826372)) = box17503_6_gram121_run40 := by decide +kernel

private def box17503_6_gram121_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram121_run40.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_6_gram121_run48 : Option (Grid 11) := box17503_6_gram121_run48Rows.map Grid.ofRows
private theorem box17503_6_gram121_run48_eq : (box17503_6_gram121_run40.bind (run row17503Orientation.signs 1 0x8064)) = box17503_6_gram121_run48 := by decide +kernel

private theorem box17503_6_gram121_run : box17503_6_gram120_left.bind (run row17503Orientation.signs 49 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a9803210a081a04190412180708140818031) = box17503_6_gram121_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a9803210a081a04190412180708140818031 box17503_6_gram121_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a980 box17503_6_gram121_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280 box17503_6_gram121_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a4 box17503_6_gram121_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a0 box17503_6_gram121_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x8064645354a2869265928492958260826372 box17503_6_gram121_run40_eq (box17503_6_gram121_run48_eq))))))

def box17503_6_gram121 : Tree 11 := .close 49 0x8064645354a2869265928492958260826372607292a172a142a13281408184a082a021a0a98053a87296927682a5a28590a491a2a08292a172a1a32182a042a0a280218082a5a28591844381823184a0a9803210a081a04190412180708140818031
private theorem box17503_6_gram121_checked : box17503_6_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram120_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram121_run (by decide +kernel)

private def box17503_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram120_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram122_run0 : Option (Grid 11) := box17503_6_gram122_run0Rows.map Grid.ofRows
private theorem box17503_6_gram122_run0_eq : (box17503_6_gram120_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram122_run0 := by decide +kernel

private theorem box17503_6_gram122_run : box17503_6_gram120_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram122_run0 :=
  box17503_6_gram122_run0_eq

private def box17503_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram122_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram122_left : Option (Grid 11) := box17503_6_gram122_leftRows.map Grid.ofRows
private theorem box17503_6_gram122_left_eq : splitChild? row17503Orientation.signs box17503_6_gram122_run0 0 0 1 10 (82749342637072) false = box17503_6_gram122_left := by decide +kernel

private def box17503_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram122_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram122_right : Option (Grid 11) := box17503_6_gram122_rightRows.map Grid.ofRows
private theorem box17503_6_gram122_right_eq : splitChild? row17503Orientation.signs box17503_6_gram122_run0 0 0 1 10 (82749342637072) true = box17503_6_gram122_right := by decide +kernel

private def box17503_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram122_left.bind (run row17503Orientation.signs 2 0x438184a1))).map Grid.toRows)
private def box17503_6_gram123_run0 : Option (Grid 11) := box17503_6_gram123_run0Rows.map Grid.ofRows
private theorem box17503_6_gram123_run0_eq : (box17503_6_gram122_left.bind (run row17503Orientation.signs 2 0x438184a1)) = box17503_6_gram123_run0 := by decide +kernel

private theorem box17503_6_gram123_run : box17503_6_gram122_left.bind (run row17503Orientation.signs 2 0x438184a1) = box17503_6_gram123_run0 :=
  box17503_6_gram123_run0_eq

private def box17503_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram123_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram123_left : Option (Grid 11) := box17503_6_gram123_leftRows.map Grid.ofRows
private theorem box17503_6_gram123_left_eq : splitChild? row17503Orientation.signs box17503_6_gram123_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram123_left := by decide +kernel

private def box17503_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram123_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram123_right : Option (Grid 11) := box17503_6_gram123_rightRows.map Grid.ofRows
private theorem box17503_6_gram123_right_eq : splitChild? row17503Orientation.signs box17503_6_gram123_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram123_right := by decide +kernel

private def box17503_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram123_left.bind (run row17503Orientation.signs 8 0x53a8a0414031908393819184748387a184a1))).map Grid.toRows)
private def box17503_6_gram124_run0 : Option (Grid 11) := box17503_6_gram124_run0Rows.map Grid.ofRows
private theorem box17503_6_gram124_run0_eq : (box17503_6_gram123_left.bind (run row17503Orientation.signs 8 0x53a8a0414031908393819184748387a184a1)) = box17503_6_gram124_run0 := by decide +kernel

private def box17503_6_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram124_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_6_gram124_run8 : Option (Grid 11) := box17503_6_gram124_run8Rows.map Grid.ofRows
private theorem box17503_6_gram124_run8_eq : (box17503_6_gram124_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_6_gram124_run8 := by decide +kernel

private theorem box17503_6_gram124_run : box17503_6_gram123_left.bind (run row17503Orientation.signs 9 0x53a8a0414031908393819184748387a184a1) = box17503_6_gram124_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a8a0414031908393819184748387a184a1 box17503_6_gram124_run0_eq (box17503_6_gram124_run8_eq)

private def box17503_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram124_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram124_left : Option (Grid 11) := box17503_6_gram124_leftRows.map Grid.ofRows
private theorem box17503_6_gram124_left_eq : splitChild? row17503Orientation.signs box17503_6_gram124_run8 0 0 1 8 (135617603363148) false = box17503_6_gram124_left := by decide +kernel

private def box17503_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram124_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram124_right : Option (Grid 11) := box17503_6_gram124_rightRows.map Grid.ofRows
private theorem box17503_6_gram124_right_eq : splitChild? row17503Orientation.signs box17503_6_gram124_run8 0 0 1 8 (135617603363148) true = box17503_6_gram124_right := by decide +kernel

private def box17503_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram124_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a081))).map Grid.toRows)
private def box17503_6_gram125_run0 : Option (Grid 11) := box17503_6_gram125_run0Rows.map Grid.ofRows
private theorem box17503_6_gram125_run0_eq : (box17503_6_gram124_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a081)) = box17503_6_gram125_run0 := by decide +kernel

private def box17503_6_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram125_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a980))).map Grid.toRows)
private def box17503_6_gram125_run8 : Option (Grid 11) := box17503_6_gram125_run8Rows.map Grid.ofRows
private theorem box17503_6_gram125_run8_eq : (box17503_6_gram125_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a980)) = box17503_6_gram125_run8 := by decide +kernel

private theorem box17503_6_gram125_run : box17503_6_gram124_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a081) = box17503_6_gram125_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a081 box17503_6_gram125_run0_eq (box17503_6_gram125_run8_eq)

def box17503_6_gram125 : Tree 11 := .close 14 0x927697a192a172a1a251a9802180215051a850a8518390a1a981a081
private theorem box17503_6_gram125_checked : box17503_6_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram124_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram125_run (by decide +kernel)

private def box17503_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram124_right.bind (run row17503Orientation.signs 8 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a864a774a190a140a1a9817481a0818031))).map Grid.toRows)
private def box17503_6_gram126_run0 : Option (Grid 11) := box17503_6_gram126_run0Rows.map Grid.ofRows
private theorem box17503_6_gram126_run0_eq : (box17503_6_gram124_right.bind (run row17503Orientation.signs 8 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a864a774a190a140a1a9817481a0818031)) = box17503_6_gram126_run0 := by decide +kernel

private def box17503_6_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram126_run0.bind (run row17503Orientation.signs 8 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a8))).map Grid.toRows)
private def box17503_6_gram126_run8 : Option (Grid 11) := box17503_6_gram126_run8Rows.map Grid.ofRows
private theorem box17503_6_gram126_run8_eq : (box17503_6_gram126_run0.bind (run row17503Orientation.signs 8 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a8)) = box17503_6_gram126_run8 := by decide +kernel

private def box17503_6_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram126_run8.bind (run row17503Orientation.signs 8 0x21808240842021a94296927682a597a192a172a1))).map Grid.toRows)
private def box17503_6_gram126_run16 : Option (Grid 11) := box17503_6_gram126_run16Rows.map Grid.ofRows
private theorem box17503_6_gram126_run16_eq : (box17503_6_gram126_run8.bind (run row17503Orientation.signs 8 0x21808240842021a94296927682a597a192a172a1)) = box17503_6_gram126_run16 := by decide +kernel

private def box17503_6_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram126_run16.bind (run row17503Orientation.signs 2 0x21808240))).map Grid.toRows)
private def box17503_6_gram126_run24 : Option (Grid 11) := box17503_6_gram126_run24Rows.map Grid.ofRows
private theorem box17503_6_gram126_run24_eq : (box17503_6_gram126_run16.bind (run row17503Orientation.signs 2 0x21808240)) = box17503_6_gram126_run24 := by decide +kernel

private theorem box17503_6_gram126_run : box17503_6_gram124_right.bind (run row17503Orientation.signs 26 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a864a774a190a140a1a9817481a0818031) = box17503_6_gram126_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a864a774a190a140a1a9817481a0818031 box17503_6_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a8 box17503_6_gram126_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21808240842021a94296927682a597a192a172a1 box17503_6_gram126_run16_eq (box17503_6_gram126_run24_eq)))

def box17503_6_gram126 : Tree 11 := .close 26 0x21808240842021a94296927682a597a192a172a142a1a25142a021a0a980512051a850a864a774a190a140a1a9817481a0818031
private theorem box17503_6_gram126_checked : box17503_6_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram124_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram126_run (by decide +kernel)

def box17503_6_gram124 : Tree 11 := .split 9 0x53a8a0414031908393819184748387a184a1 1 8 (135617603363148) box17503_6_gram125 box17503_6_gram126
private theorem box17503_6_gram124_checked : box17503_6_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram123_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram124_run box17503_6_gram124_left_eq box17503_6_gram124_right_eq box17503_6_gram125_checked box17503_6_gram126_checked

private def box17503_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram123_right.bind (run row17503Orientation.signs 8 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8518390839381a08153a89184a083a381))).map Grid.toRows)
private def box17503_6_gram127_run0 : Option (Grid 11) := box17503_6_gram127_run0Rows.map Grid.ofRows
private theorem box17503_6_gram127_run0_eq : (box17503_6_gram123_right.bind (run row17503Orientation.signs 8 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8518390839381a08153a89184a083a381)) = box17503_6_gram127_run0 := by decide +kernel

private def box17503_6_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram127_run0.bind (run row17503Orientation.signs 8 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8))).map Grid.toRows)
private def box17503_6_gram127_run8 : Option (Grid 11) := box17503_6_gram127_run8Rows.map Grid.ofRows
private theorem box17503_6_gram127_run8_eq : (box17503_6_gram127_run0.bind (run row17503Orientation.signs 8 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8)) = box17503_6_gram127_run8 := by decide +kernel

private def box17503_6_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram127_run8.bind (run row17503Orientation.signs 8 0xa21021a9a285a082a25182a021a021a9927682a5))).map Grid.toRows)
private def box17503_6_gram127_run16 : Option (Grid 11) := box17503_6_gram127_run16Rows.map Grid.ofRows
private theorem box17503_6_gram127_run16_eq : (box17503_6_gram127_run8.bind (run row17503Orientation.signs 8 0xa21021a9a285a082a25182a021a021a9927682a5)) = box17503_6_gram127_run16 := by decide +kernel

private def box17503_6_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram127_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_6_gram127_run24 : Option (Grid 11) := box17503_6_gram127_run24Rows.map Grid.ofRows
private theorem box17503_6_gram127_run24_eq : (box17503_6_gram127_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_6_gram127_run24 := by decide +kernel

private theorem box17503_6_gram127_run : box17503_6_gram123_right.bind (run row17503Orientation.signs 26 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8518390839381a08153a89184a083a381) = box17503_6_gram127_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8518390839381a08153a89184a083a381 box17503_6_gram127_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8 box17503_6_gram127_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a9a285a082a25182a021a021a9927682a5 box17503_6_gram127_run16_eq (box17503_6_gram127_run24_eq)))

def box17503_6_gram127 : Tree 11 := .close 26 0xa21021a9a285a082a25182a021a021a9927682a5a251725121a097a175a1a251a98051a8518390839381a08153a89184a083a381
private theorem box17503_6_gram127_checked : box17503_6_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram123_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram127_run (by decide +kernel)

def box17503_6_gram123 : Tree 11 := .split 2 0x438184a1 8 10 (-159067640473905) box17503_6_gram124 box17503_6_gram127
private theorem box17503_6_gram123_checked : box17503_6_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram122_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram123_run box17503_6_gram123_left_eq box17503_6_gram123_right_eq box17503_6_gram124_checked box17503_6_gram127_checked

private def box17503_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram122_right.bind (run row17503Orientation.signs 7 0x90839381438191a4918487a184a1))).map Grid.toRows)
private def box17503_6_gram128_run0 : Option (Grid 11) := box17503_6_gram128_run0Rows.map Grid.ofRows
private theorem box17503_6_gram128_run0_eq : (box17503_6_gram122_right.bind (run row17503Orientation.signs 7 0x90839381438191a4918487a184a1)) = box17503_6_gram128_run0 := by decide +kernel

private theorem box17503_6_gram128_run : box17503_6_gram122_right.bind (run row17503Orientation.signs 7 0x90839381438191a4918487a184a1) = box17503_6_gram128_run0 :=
  box17503_6_gram128_run0_eq

private def box17503_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram128_run0 0 0 8 10 (-159067640473905) false).map Grid.toRows)
private def box17503_6_gram128_left : Option (Grid 11) := box17503_6_gram128_leftRows.map Grid.ofRows
private theorem box17503_6_gram128_left_eq : splitChild? row17503Orientation.signs box17503_6_gram128_run0 0 0 8 10 (-159067640473905) false = box17503_6_gram128_left := by decide +kernel

private def box17503_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram128_run0 0 0 8 10 (-159067640473905) true).map Grid.toRows)
private def box17503_6_gram128_right : Option (Grid 11) := box17503_6_gram128_rightRows.map Grid.ofRows
private theorem box17503_6_gram128_right_eq : splitChild? row17503Orientation.signs box17503_6_gram128_run0 0 0 8 10 (-159067640473905) true = box17503_6_gram128_right := by decide +kernel

private def box17503_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram128_left.bind (run row17503Orientation.signs 8 0x53a864a7a38574a1a371718387a190a1a041403171a474a14381a94191a87483718387a184a1a081))).map Grid.toRows)
private def box17503_6_gram129_run0 : Option (Grid 11) := box17503_6_gram129_run0Rows.map Grid.ofRows
private theorem box17503_6_gram129_run0_eq : (box17503_6_gram128_left.bind (run row17503Orientation.signs 8 0x53a864a7a38574a1a371718387a190a1a041403171a474a14381a94191a87483718387a184a1a081)) = box17503_6_gram129_run0 := by decide +kernel

private def box17503_6_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram129_run0.bind (run row17503Orientation.signs 8 0x53a864a7a38574a1a371718387a190a1a041403171a474a1))).map Grid.toRows)
private def box17503_6_gram129_run8 : Option (Grid 11) := box17503_6_gram129_run8Rows.map Grid.ofRows
private theorem box17503_6_gram129_run8_eq : (box17503_6_gram129_run0.bind (run row17503Orientation.signs 8 0x53a864a7a38574a1a371718387a190a1a041403171a474a1)) = box17503_6_gram129_run8 := by decide +kernel

private def box17503_6_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram129_run8.bind (run row17503Orientation.signs 4 0x53a864a7a38574a1))).map Grid.toRows)
private def box17503_6_gram129_run16 : Option (Grid 11) := box17503_6_gram129_run16Rows.map Grid.ofRows
private theorem box17503_6_gram129_run16_eq : (box17503_6_gram129_run8.bind (run row17503Orientation.signs 4 0x53a864a7a38574a1)) = box17503_6_gram129_run16 := by decide +kernel

private theorem box17503_6_gram129_run : box17503_6_gram128_left.bind (run row17503Orientation.signs 20 0x53a864a7a38574a1a371718387a190a1a041403171a474a14381a94191a87483718387a184a1a081) = box17503_6_gram129_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x53a864a7a38574a1a371718387a190a1a041403171a474a14381a94191a87483718387a184a1a081 box17503_6_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x53a864a7a38574a1a371718387a190a1a041403171a474a1 box17503_6_gram129_run8_eq (box17503_6_gram129_run16_eq))

private def box17503_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram129_run16 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram129_left : Option (Grid 11) := box17503_6_gram129_leftRows.map Grid.ofRows
private theorem box17503_6_gram129_left_eq : splitChild? row17503Orientation.signs box17503_6_gram129_run16 0 0 1 8 (135617603363148) false = box17503_6_gram129_left := by decide +kernel

private def box17503_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram129_run16 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram129_right : Option (Grid 11) := box17503_6_gram129_rightRows.map Grid.ofRows
private theorem box17503_6_gram129_right_eq : splitChild? row17503Orientation.signs box17503_6_gram129_run16 0 0 1 8 (135617603363148) true = box17503_6_gram129_right := by decide +kernel

private def box17503_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram129_left.bind (run row17503Orientation.signs 8 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a85183a08384a1a381a081908140818031))).map Grid.toRows)
private def box17503_6_gram130_run0 : Option (Grid 11) := box17503_6_gram130_run0Rows.map Grid.ofRows
private theorem box17503_6_gram130_run0_eq : (box17503_6_gram129_left.bind (run row17503Orientation.signs 8 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a85183a08384a1a381a081908140818031)) = box17503_6_gram130_run0 := by decide +kernel

private def box17503_6_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram130_run0.bind (run row17503Orientation.signs 8 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a8))).map Grid.toRows)
private def box17503_6_gram130_run8 : Option (Grid 11) := box17503_6_gram130_run8Rows.map Grid.ofRows
private theorem box17503_6_gram130_run8_eq : (box17503_6_gram130_run0.bind (run row17503Orientation.signs 8 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a8)) = box17503_6_gram130_run8 := by decide +kernel

private def box17503_6_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram130_run8.bind (run row17503Orientation.signs 8 0xa921a980a2802180824021a94296927682a597a192a172a1))).map Grid.toRows)
private def box17503_6_gram130_run16 : Option (Grid 11) := box17503_6_gram130_run16Rows.map Grid.ofRows
private theorem box17503_6_gram130_run16_eq : (box17503_6_gram130_run8.bind (run row17503Orientation.signs 8 0xa921a980a2802180824021a94296927682a597a192a172a1)) = box17503_6_gram130_run16 := by decide +kernel

private def box17503_6_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram130_run16.bind (run row17503Orientation.signs 4 0xa921a980a2802180))).map Grid.toRows)
private def box17503_6_gram130_run24 : Option (Grid 11) := box17503_6_gram130_run24Rows.map Grid.ofRows
private theorem box17503_6_gram130_run24_eq : (box17503_6_gram130_run16.bind (run row17503Orientation.signs 4 0xa921a980a2802180)) = box17503_6_gram130_run24 := by decide +kernel

private theorem box17503_6_gram130_run : box17503_6_gram129_left.bind (run row17503Orientation.signs 28 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a85183a08384a1a381a081908140818031) = box17503_6_gram130_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a85183a08384a1a381a081908140818031 box17503_6_gram130_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a8 box17503_6_gram130_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa921a980a2802180824021a94296927682a597a192a172a1 box17503_6_gram130_run16_eq (box17503_6_gram130_run24_eq)))

def box17503_6_gram130 : Tree 11 := .close 28 0xa921a980a2802180824021a94296927682a597a192a172a140a1a0814081a25142a021a0a98051a85183a08384a1a381a081908140818031
private theorem box17503_6_gram130_checked : box17503_6_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram130_run (by decide +kernel)

private def box17503_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram129_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321097a121a091a8718387a1a0818031))).map Grid.toRows)
private def box17503_6_gram131_run0 : Option (Grid 11) := box17503_6_gram131_run0Rows.map Grid.ofRows
private theorem box17503_6_gram131_run0_eq : (box17503_6_gram129_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321097a121a091a8718387a1a0818031)) = box17503_6_gram131_run0 := by decide +kernel

private def box17503_6_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram131_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182312180))).map Grid.toRows)
private def box17503_6_gram131_run8 : Option (Grid 11) := box17503_6_gram131_run8Rows.map Grid.ofRows
private theorem box17503_6_gram131_run8_eq : (box17503_6_gram131_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182312180)) = box17503_6_gram131_run8 := by decide +kernel

private theorem box17503_6_gram131_run : box17503_6_gram129_right.bind (run row17503Orientation.signs 14 0x21a77296a28592a182312180321097a121a091a8718387a1a0818031) = box17503_6_gram131_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182312180321097a121a091a8718387a1a0818031 box17503_6_gram131_run0_eq (box17503_6_gram131_run8_eq)

def box17503_6_gram131 : Tree 11 := .close 14 0x21a77296a28592a182312180321097a121a091a8718387a1a0818031
private theorem box17503_6_gram131_checked : box17503_6_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram129_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram131_run (by decide +kernel)

def box17503_6_gram129 : Tree 11 := .split 20 0x53a864a7a38574a1a371718387a190a1a041403171a474a14381a94191a87483718387a184a1a081 1 8 (135617603363148) box17503_6_gram130 box17503_6_gram131
private theorem box17503_6_gram129_checked : box17503_6_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram128_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram129_run box17503_6_gram129_left_eq box17503_6_gram129_right_eq box17503_6_gram130_checked box17503_6_gram131_checked

private def box17503_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram128_right.bind (run row17503Orientation.signs 6 0xa04153a84081a285748384a1))).map Grid.toRows)
private def box17503_6_gram132_run0 : Option (Grid 11) := box17503_6_gram132_run0Rows.map Grid.ofRows
private theorem box17503_6_gram132_run0_eq : (box17503_6_gram128_right.bind (run row17503Orientation.signs 6 0xa04153a84081a285748384a1)) = box17503_6_gram132_run0 := by decide +kernel

private theorem box17503_6_gram132_run : box17503_6_gram128_right.bind (run row17503Orientation.signs 6 0xa04153a84081a285748384a1) = box17503_6_gram132_run0 :=
  box17503_6_gram132_run0_eq

private def box17503_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram132_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram132_left : Option (Grid 11) := box17503_6_gram132_leftRows.map Grid.ofRows
private theorem box17503_6_gram132_left_eq : splitChild? row17503Orientation.signs box17503_6_gram132_run0 0 0 1 8 (135617603363148) false = box17503_6_gram132_left := by decide +kernel

private def box17503_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram132_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram132_right : Option (Grid 11) := box17503_6_gram132_rightRows.map Grid.ofRows
private theorem box17503_6_gram132_right_eq : splitChild? row17503Orientation.signs box17503_6_gram132_run0 0 0 1 8 (135617603363148) true = box17503_6_gram132_right := by decide +kernel

private def box17503_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram132_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram133_run0 : Option (Grid 11) := box17503_6_gram133_run0Rows.map Grid.ofRows
private theorem box17503_6_gram133_run0_eq : (box17503_6_gram132_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031)) = box17503_6_gram133_run0 := by decide +kernel

private def box17503_6_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram133_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a8))).map Grid.toRows)
private def box17503_6_gram133_run8 : Option (Grid 11) := box17503_6_gram133_run8Rows.map Grid.ofRows
private theorem box17503_6_gram133_run8_eq : (box17503_6_gram133_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215051a8)) = box17503_6_gram133_run8 := by decide +kernel

private def box17503_6_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram133_run8.bind (run row17503Orientation.signs 4 0x927672a5a28597a1))).map Grid.toRows)
private def box17503_6_gram133_run16 : Option (Grid 11) := box17503_6_gram133_run16Rows.map Grid.ofRows
private theorem box17503_6_gram133_run16_eq : (box17503_6_gram133_run8.bind (run row17503Orientation.signs 4 0x927672a5a28597a1)) = box17503_6_gram133_run16 := by decide +kernel

private theorem box17503_6_gram133_run : box17503_6_gram132_left.bind (run row17503Orientation.signs 20 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031) = box17503_6_gram133_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031 box17503_6_gram133_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927672a5a28597a175a192a1a25182a0a9802180215051a8 box17503_6_gram133_run8_eq (box17503_6_gram133_run16_eq))

def box17503_6_gram133 : Tree 11 := .close 20 0x927672a5a28597a175a192a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031
private theorem box17503_6_gram133_checked : box17503_6_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram132_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram133_run (by decide +kernel)

private def box17503_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram132_right.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a174a190a140a1a9817481a381a0818031))).map Grid.toRows)
private def box17503_6_gram134_run0 : Option (Grid 11) := box17503_6_gram134_run0Rows.map Grid.ofRows
private theorem box17503_6_gram134_run0_eq : (box17503_6_gram132_right.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a174a190a140a1a9817481a381a0818031)) = box17503_6_gram134_run0 := by decide +kernel

private def box17503_6_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram134_run0.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a1))).map Grid.toRows)
private def box17503_6_gram134_run8 : Option (Grid 11) := box17503_6_gram134_run8Rows.map Grid.ofRows
private theorem box17503_6_gram134_run8_eq : (box17503_6_gram134_run0.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a1)) = box17503_6_gram134_run8 := by decide +kernel

private def box17503_6_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram134_run8.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0))).map Grid.toRows)
private def box17503_6_gram134_run16 : Option (Grid 11) := box17503_6_gram134_run16Rows.map Grid.ofRows
private theorem box17503_6_gram134_run16_eq : (box17503_6_gram134_run8.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0)) = box17503_6_gram134_run16 := by decide +kernel

private def box17503_6_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram134_run16.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a2857183))).map Grid.toRows)
private def box17503_6_gram134_run24 : Option (Grid 11) := box17503_6_gram134_run24Rows.map Grid.ofRows
private theorem box17503_6_gram134_run24_eq : (box17503_6_gram134_run16.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a2857183)) = box17503_6_gram134_run24 := by decide +kernel

private def box17503_6_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram134_run24.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130))).map Grid.toRows)
private def box17503_6_gram134_run32 : Option (Grid 11) := box17503_6_gram134_run32Rows.map Grid.ofRows
private theorem box17503_6_gram134_run32_eq : (box17503_6_gram134_run24.bind (run row17503Orientation.signs 8 0x809490a2a052905292a1a271a9802130)) = box17503_6_gram134_run32 := by decide +kernel

private theorem box17503_6_gram134_run : box17503_6_gram132_right.bind (run row17503Orientation.signs 40 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a174a190a140a1a9817481a381a0818031) = box17503_6_gram134_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a174a190a140a1a9817481a381a0818031 box17503_6_gram134_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a1 box17503_6_gram134_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0 box17503_6_gram134_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a2857183 box17503_6_gram134_run24_eq (box17503_6_gram134_run32_eq))))

def box17503_6_gram134 : Tree 11 := .close 40 0x809490a2a052905292a1a271a9802130321032a87296927682a572a5a285718397a187a175a192a19081a25182a021a0a980512051a850a871a4918487a384a174a190a140a1a9817481a381a0818031
private theorem box17503_6_gram134_checked : box17503_6_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram132_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram134_run (by decide +kernel)

def box17503_6_gram132 : Tree 11 := .split 6 0xa04153a84081a285748384a1 1 8 (135617603363148) box17503_6_gram133 box17503_6_gram134
private theorem box17503_6_gram132_checked : box17503_6_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram128_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram132_run box17503_6_gram132_left_eq box17503_6_gram132_right_eq box17503_6_gram133_checked box17503_6_gram134_checked

def box17503_6_gram128 : Tree 11 := .split 7 0x90839381438191a4918487a184a1 8 10 (-159067640473905) box17503_6_gram129 box17503_6_gram132
private theorem box17503_6_gram128_checked : box17503_6_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram128_run box17503_6_gram128_left_eq box17503_6_gram128_right_eq box17503_6_gram129_checked box17503_6_gram132_checked

def box17503_6_gram122 : Tree 11 := .split 1 0x8031 1 10 (82749342637072) box17503_6_gram123 box17503_6_gram128
private theorem box17503_6_gram122_checked : box17503_6_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram120_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram122_run box17503_6_gram122_left_eq box17503_6_gram122_right_eq box17503_6_gram123_checked box17503_6_gram128_checked

def box17503_6_gram120 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram121 box17503_6_gram122
private theorem box17503_6_gram120_checked : box17503_6_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram110_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram120_run box17503_6_gram120_left_eq box17503_6_gram120_right_eq box17503_6_gram121_checked box17503_6_gram122_checked

def box17503_6_gram110 : Tree 11 := .split 1 0x84a1 8 10 (-171787356780043) box17503_6_gram111 box17503_6_gram120
private theorem box17503_6_gram110_checked : box17503_6_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram92_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram110_run box17503_6_gram110_left_eq box17503_6_gram110_right_eq box17503_6_gram111_checked box17503_6_gram120_checked

def box17503_6_gram92 : Tree 11 := .split 0 0x0 1 10 (70029626330934) box17503_6_gram93 box17503_6_gram110
theorem box17503_6_gram92_checked : box17503_6_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram91_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram92_run box17503_6_gram92_left_eq box17503_6_gram92_right_eq box17503_6_gram93_checked box17503_6_gram110_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
