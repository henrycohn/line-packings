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
private def box17503_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_15_gram3_run0 : Option (Grid 11) := box17503_15_gram3_run0Rows.map Grid.ofRows
private theorem box17503_15_gram3_run0_eq : (box17503_15_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_15_gram3_run0 := by decide +kernel

private theorem box17503_15_gram3_run : box17503_15_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_15_gram3_run0 :=
  box17503_15_gram3_run0_eq

private def box17503_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram3_run0 0 0 1 10 (53751889668118) false).map Grid.toRows)
private def box17503_15_gram3_left : Option (Grid 11) := box17503_15_gram3_leftRows.map Grid.ofRows
private theorem box17503_15_gram3_left_eq : splitChild? row17503Orientation.signs box17503_15_gram3_run0 0 0 1 10 (53751889668118) false = box17503_15_gram3_left := by decide +kernel

private def box17503_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram3_run0 0 0 1 10 (53751889668118) true).map Grid.toRows)
private def box17503_15_gram3_right : Option (Grid 11) := box17503_15_gram3_rightRows.map Grid.ofRows
private theorem box17503_15_gram3_right_eq : splitChild? row17503Orientation.signs box17503_15_gram3_run0 0 0 1 10 (53751889668118) true = box17503_15_gram3_right := by decide +kernel

private def box17503_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram3_left.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_15_gram4_run0 : Option (Grid 11) := box17503_15_gram4_run0Rows.map Grid.ofRows
private theorem box17503_15_gram4_run0_eq : (box17503_15_gram3_left.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_15_gram4_run0 := by decide +kernel

private theorem box17503_15_gram4_run : box17503_15_gram3_left.bind (run row17503Orientation.signs 1 0x42a1) = box17503_15_gram4_run0 :=
  box17503_15_gram4_run0_eq

private def box17503_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram4_run0 0 0 8 10 (-151981013213558) false).map Grid.toRows)
private def box17503_15_gram4_left : Option (Grid 11) := box17503_15_gram4_leftRows.map Grid.ofRows
private theorem box17503_15_gram4_left_eq : splitChild? row17503Orientation.signs box17503_15_gram4_run0 0 0 8 10 (-151981013213558) false = box17503_15_gram4_left := by decide +kernel

private def box17503_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram4_run0 0 0 8 10 (-151981013213558) true).map Grid.toRows)
private def box17503_15_gram4_right : Option (Grid 11) := box17503_15_gram4_rightRows.map Grid.ofRows
private theorem box17503_15_gram4_right_eq : splitChild? row17503Orientation.signs box17503_15_gram4_run0 0 0 8 10 (-151981013213558) true = box17503_15_gram4_right := by decide +kernel

private def box17503_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram4_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram5_run0 : Option (Grid 11) := box17503_15_gram5_run0Rows.map Grid.ofRows
private theorem box17503_15_gram5_run0_eq : (box17503_15_gram4_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram5_run0 := by decide +kernel

private theorem box17503_15_gram5_run : box17503_15_gram4_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram5_run0 :=
  box17503_15_gram5_run0_eq

private def box17503_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram5_run0 0 0 1 8 (58024272135661) false).map Grid.toRows)
private def box17503_15_gram5_left : Option (Grid 11) := box17503_15_gram5_leftRows.map Grid.ofRows
private theorem box17503_15_gram5_left_eq : splitChild? row17503Orientation.signs box17503_15_gram5_run0 0 0 1 8 (58024272135661) false = box17503_15_gram5_left := by decide +kernel

private def box17503_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram5_run0 0 0 1 8 (58024272135661) true).map Grid.toRows)
private def box17503_15_gram5_right : Option (Grid 11) := box17503_15_gram5_rightRows.map Grid.ofRows
private theorem box17503_15_gram5_right_eq : splitChild? row17503Orientation.signs box17503_15_gram5_run0 0 0 1 8 (58024272135661) true = box17503_15_gram5_right := by decide +kernel

private def box17503_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_15_gram6_run0 : Option (Grid 11) := box17503_15_gram6_run0Rows.map Grid.ofRows
private theorem box17503_15_gram6_run0_eq : (box17503_15_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_15_gram6_run0 := by decide +kernel

private theorem box17503_15_gram6_run : box17503_15_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_15_gram6_run0 :=
  box17503_15_gram6_run0_eq

def box17503_15_gram6 : Tree 11 := .close 2 0x87a18731
private theorem box17503_15_gram6_checked : box17503_15_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram6_run (by decide +kernel)

private def box17503_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram5_right.bind (run row17503Orientation.signs 8 0x91a29276a28582a172a1a28582a1a28582a1a28582a5a28597a182404210a98484a140818031))).map Grid.toRows)
private def box17503_15_gram7_run0 : Option (Grid 11) := box17503_15_gram7_run0Rows.map Grid.ofRows
private theorem box17503_15_gram7_run0_eq : (box17503_15_gram5_right.bind (run row17503Orientation.signs 8 0x91a29276a28582a172a1a28582a1a28582a1a28582a5a28597a182404210a98484a140818031)) = box17503_15_gram7_run0 := by decide +kernel

private def box17503_15_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram7_run0.bind (run row17503Orientation.signs 8 0x91a29276a28582a172a1a28582a1a28582a1a28582a5))).map Grid.toRows)
private def box17503_15_gram7_run8 : Option (Grid 11) := box17503_15_gram7_run8Rows.map Grid.ofRows
private theorem box17503_15_gram7_run8_eq : (box17503_15_gram7_run0.bind (run row17503Orientation.signs 8 0x91a29276a28582a172a1a28582a1a28582a1a28582a5)) = box17503_15_gram7_run8 := by decide +kernel

private def box17503_15_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram7_run8.bind (run row17503Orientation.signs 3 0x91a29276a285))).map Grid.toRows)
private def box17503_15_gram7_run16 : Option (Grid 11) := box17503_15_gram7_run16Rows.map Grid.ofRows
private theorem box17503_15_gram7_run16_eq : (box17503_15_gram7_run8.bind (run row17503Orientation.signs 3 0x91a29276a285)) = box17503_15_gram7_run16 := by decide +kernel

private theorem box17503_15_gram7_run : box17503_15_gram5_right.bind (run row17503Orientation.signs 19 0x91a29276a28582a172a1a28582a1a28582a1a28582a5a28597a182404210a98484a140818031) = box17503_15_gram7_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a29276a28582a172a1a28582a1a28582a1a28582a5a28597a182404210a98484a140818031 box17503_15_gram7_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a29276a28582a172a1a28582a1a28582a1a28582a5 box17503_15_gram7_run8_eq (box17503_15_gram7_run16_eq))

private def box17503_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram7_run16 0 0 1 10 (29194608781758) false).map Grid.toRows)
private def box17503_15_gram7_left : Option (Grid 11) := box17503_15_gram7_leftRows.map Grid.ofRows
private theorem box17503_15_gram7_left_eq : splitChild? row17503Orientation.signs box17503_15_gram7_run16 0 0 1 10 (29194608781758) false = box17503_15_gram7_left := by decide +kernel

private def box17503_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram7_run16 0 0 1 10 (29194608781758) true).map Grid.toRows)
private def box17503_15_gram7_right : Option (Grid 11) := box17503_15_gram7_rightRows.map Grid.ofRows
private theorem box17503_15_gram7_right_eq : splitChild? row17503Orientation.signs box17503_15_gram7_run16 0 0 1 10 (29194608781758) true = box17503_15_gram7_right := by decide +kernel

private def box17503_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram7_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a984817397a187a184a182a172a1))).map Grid.toRows)
private def box17503_15_gram8_run0 : Option (Grid 11) := box17503_15_gram8_run0Rows.map Grid.ofRows
private theorem box17503_15_gram8_run0_eq : (box17503_15_gram7_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a984817397a187a184a182a172a1)) = box17503_15_gram8_run0 := by decide +kernel

private def box17503_15_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram8_run0.bind (run row17503Orientation.signs 6 0x218021308210321021a99276))).map Grid.toRows)
private def box17503_15_gram8_run8 : Option (Grid 11) := box17503_15_gram8_run8Rows.map Grid.ofRows
private theorem box17503_15_gram8_run8_eq : (box17503_15_gram8_run0.bind (run row17503Orientation.signs 6 0x218021308210321021a99276)) = box17503_15_gram8_run8 := by decide +kernel

private theorem box17503_15_gram8_run : box17503_15_gram7_left.bind (run row17503Orientation.signs 14 0x218021308210321021a99276a285a984817397a187a184a182a172a1) = box17503_15_gram8_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x218021308210321021a99276a285a984817397a187a184a182a172a1 box17503_15_gram8_run0_eq (box17503_15_gram8_run8_eq)

def box17503_15_gram8 : Tree 11 := .close 14 0x218021308210321021a99276a285a984817397a187a184a182a172a1
private theorem box17503_15_gram8_checked : box17503_15_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram8_run (by decide +kernel)

private def box17503_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram7_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a182a172a121802130321021a9927682a5a285a98491a297a184a182a172a1))).map Grid.toRows)
private def box17503_15_gram9_run0 : Option (Grid 11) := box17503_15_gram9_run0Rows.map Grid.ofRows
private theorem box17503_15_gram9_run0_eq : (box17503_15_gram7_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a182a172a121802130321021a9927682a5a285a98491a297a184a182a172a1)) = box17503_15_gram9_run0 := by decide +kernel

private def box17503_15_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram9_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a182a172a121802130321021a99276))).map Grid.toRows)
private def box17503_15_gram9_run8 : Option (Grid 11) := box17503_15_gram9_run8Rows.map Grid.ofRows
private theorem box17503_15_gram9_run8_eq : (box17503_15_gram9_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a192a182a172a121802130321021a99276)) = box17503_15_gram9_run8 := by decide +kernel

private def box17503_15_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram9_run8.bind (run row17503Orientation.signs 6 0x219821a772969276a28597a1))).map Grid.toRows)
private def box17503_15_gram9_run16 : Option (Grid 11) := box17503_15_gram9_run16Rows.map Grid.ofRows
private theorem box17503_15_gram9_run16_eq : (box17503_15_gram9_run8.bind (run row17503Orientation.signs 6 0x219821a772969276a28597a1)) = box17503_15_gram9_run16 := by decide +kernel

private theorem box17503_15_gram9_run : box17503_15_gram7_right.bind (run row17503Orientation.signs 22 0x219821a772969276a28597a192a182a172a121802130321021a9927682a5a285a98491a297a184a182a172a1) = box17503_15_gram9_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x219821a772969276a28597a192a182a172a121802130321021a9927682a5a285a98491a297a184a182a172a1 box17503_15_gram9_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x219821a772969276a28597a192a182a172a121802130321021a99276 box17503_15_gram9_run8_eq (box17503_15_gram9_run16_eq))

def box17503_15_gram9 : Tree 11 := .close 22 0x219821a772969276a28597a192a182a172a121802130321021a9927682a5a285a98491a297a184a182a172a1
private theorem box17503_15_gram9_checked : box17503_15_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram9_run (by decide +kernel)

def box17503_15_gram7 : Tree 11 := .split 19 0x91a29276a28582a172a1a28582a1a28582a1a28582a5a28597a182404210a98484a140818031 1 10 (29194608781758) box17503_15_gram8 box17503_15_gram9
private theorem box17503_15_gram7_checked : box17503_15_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram7_run box17503_15_gram7_left_eq box17503_15_gram7_right_eq box17503_15_gram8_checked box17503_15_gram9_checked

def box17503_15_gram5 : Tree 11 := .split 1 0x84a1 1 8 (58024272135661) box17503_15_gram6 box17503_15_gram7
private theorem box17503_15_gram5_checked : box17503_15_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram5_run box17503_15_gram5_left_eq box17503_15_gram5_right_eq box17503_15_gram6_checked box17503_15_gram7_checked

private def box17503_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_15_gram10_run0 : Option (Grid 11) := box17503_15_gram10_run0Rows.map Grid.ofRows
private theorem box17503_15_gram10_run0_eq : (box17503_15_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_15_gram10_run0 := by decide +kernel

private theorem box17503_15_gram10_run : box17503_15_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_15_gram10_run0 :=
  box17503_15_gram10_run0_eq

def box17503_15_gram10 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_15_gram10_checked : box17503_15_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram10_run (by decide +kernel)

def box17503_15_gram4 : Tree 11 := .split 1 0x42a1 8 10 (-151981013213558) box17503_15_gram5 box17503_15_gram10
private theorem box17503_15_gram4_checked : box17503_15_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram4_run box17503_15_gram4_left_eq box17503_15_gram4_right_eq box17503_15_gram5_checked box17503_15_gram10_checked

private theorem box17503_15_gram11_run : box17503_15_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram3_right

private def box17503_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram3_right 0 0 8 10 (-151981013213558) false).map Grid.toRows)
private def box17503_15_gram11_left : Option (Grid 11) := box17503_15_gram11_leftRows.map Grid.ofRows
private theorem box17503_15_gram11_left_eq : splitChild? row17503Orientation.signs box17503_15_gram3_right 0 0 8 10 (-151981013213558) false = box17503_15_gram11_left := by decide +kernel

private def box17503_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram3_right 0 0 8 10 (-151981013213558) true).map Grid.toRows)
private def box17503_15_gram11_right : Option (Grid 11) := box17503_15_gram11_rightRows.map Grid.ofRows
private theorem box17503_15_gram11_right_eq : splitChild? row17503Orientation.signs box17503_15_gram3_right 0 0 8 10 (-151981013213558) true = box17503_15_gram11_right := by decide +kernel

private def box17503_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram11_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_15_gram12_run0 : Option (Grid 11) := box17503_15_gram12_run0Rows.map Grid.ofRows
private theorem box17503_15_gram12_run0_eq : (box17503_15_gram11_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285)) = box17503_15_gram12_run0 := by decide +kernel

private theorem box17503_15_gram12_run : box17503_15_gram11_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285) = box17503_15_gram12_run0 :=
  box17503_15_gram12_run0_eq

private def box17503_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram12_run0 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram12_left : Option (Grid 11) := box17503_15_gram12_leftRows.map Grid.ofRows
private theorem box17503_15_gram12_left_eq : splitChild? row17503Orientation.signs box17503_15_gram12_run0 0 0 1 8 (57881936604164) false = box17503_15_gram12_left := by decide +kernel

private def box17503_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram12_run0 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram12_right : Option (Grid 11) := box17503_15_gram12_rightRows.map Grid.ofRows
private theorem box17503_15_gram12_right_eq : splitChild? row17503Orientation.signs box17503_15_gram12_run0 0 0 1 8 (57881936604164) true = box17503_15_gram12_right := by decide +kernel

private def box17503_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram12_left.bind (run row17503Orientation.signs 8 0xa081a04140818671618384a1708187312180))).map Grid.toRows)
private def box17503_15_gram13_run0 : Option (Grid 11) := box17503_15_gram13_run0Rows.map Grid.ofRows
private theorem box17503_15_gram13_run0_eq : (box17503_15_gram12_left.bind (run row17503Orientation.signs 8 0xa081a04140818671618384a1708187312180)) = box17503_15_gram13_run0 := by decide +kernel

private def box17503_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram13_run0.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram13_run8 : Option (Grid 11) := box17503_15_gram13_run8Rows.map Grid.ofRows
private theorem box17503_15_gram13_run8_eq : (box17503_15_gram13_run0.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram13_run8 := by decide +kernel

private theorem box17503_15_gram13_run : box17503_15_gram12_left.bind (run row17503Orientation.signs 9 0xa081a04140818671618384a1708187312180) = box17503_15_gram13_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa081a04140818671618384a1708187312180 box17503_15_gram13_run0_eq (box17503_15_gram13_run8_eq)

private def box17503_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram13_run8 0 0 1 10 (78309170554478) false).map Grid.toRows)
private def box17503_15_gram13_left : Option (Grid 11) := box17503_15_gram13_leftRows.map Grid.ofRows
private theorem box17503_15_gram13_left_eq : splitChild? row17503Orientation.signs box17503_15_gram13_run8 0 0 1 10 (78309170554478) false = box17503_15_gram13_left := by decide +kernel

private def box17503_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram13_run8 0 0 1 10 (78309170554478) true).map Grid.toRows)
private def box17503_15_gram13_right : Option (Grid 11) := box17503_15_gram13_rightRows.map Grid.ofRows
private theorem box17503_15_gram13_right_eq : splitChild? row17503Orientation.signs box17503_15_gram13_run8 0 0 1 10 (78309170554478) true = box17503_15_gram13_right := by decide +kernel

private def box17503_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram13_left.bind (run row17503Orientation.signs 2 0x807687a1))).map Grid.toRows)
private def box17503_15_gram14_run0 : Option (Grid 11) := box17503_15_gram14_run0Rows.map Grid.ofRows
private theorem box17503_15_gram14_run0_eq : (box17503_15_gram13_left.bind (run row17503Orientation.signs 2 0x807687a1)) = box17503_15_gram14_run0 := by decide +kernel

private theorem box17503_15_gram14_run : box17503_15_gram13_left.bind (run row17503Orientation.signs 2 0x807687a1) = box17503_15_gram14_run0 :=
  box17503_15_gram14_run0_eq

def box17503_15_gram14 : Tree 11 := .close 2 0x807687a1
private theorem box17503_15_gram14_checked : box17503_15_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram14_run (by decide +kernel)

private def box17503_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram13_right.bind (run row17503Orientation.signs 5 0x4210408142a084a1a041))).map Grid.toRows)
private def box17503_15_gram15_run0 : Option (Grid 11) := box17503_15_gram15_run0Rows.map Grid.ofRows
private theorem box17503_15_gram15_run0_eq : (box17503_15_gram13_right.bind (run row17503Orientation.signs 5 0x4210408142a084a1a041)) = box17503_15_gram15_run0 := by decide +kernel

private theorem box17503_15_gram15_run : box17503_15_gram13_right.bind (run row17503Orientation.signs 5 0x4210408142a084a1a041) = box17503_15_gram15_run0 :=
  box17503_15_gram15_run0_eq

private def box17503_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram15_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram15_left : Option (Grid 11) := box17503_15_gram15_leftRows.map Grid.ofRows
private theorem box17503_15_gram15_left_eq : splitChild? row17503Orientation.signs box17503_15_gram15_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram15_left := by decide +kernel

private def box17503_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram15_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram15_right : Option (Grid 11) := box17503_15_gram15_rightRows.map Grid.ofRows
private theorem box17503_15_gram15_right_eq : splitChild? row17503Orientation.signs box17503_15_gram15_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram15_right := by decide +kernel

private def box17503_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram15_left.bind (run row17503Orientation.signs 8 0x42969276648297a192a182a172814280218082406420a984918460848173807387a14281408184a0))).map Grid.toRows)
private def box17503_15_gram16_run0 : Option (Grid 11) := box17503_15_gram16_run0Rows.map Grid.ofRows
private theorem box17503_15_gram16_run0_eq : (box17503_15_gram15_left.bind (run row17503Orientation.signs 8 0x42969276648297a192a182a172814280218082406420a984918460848173807387a14281408184a0)) = box17503_15_gram16_run0 := by decide +kernel

private def box17503_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram16_run0.bind (run row17503Orientation.signs 8 0x42969276648297a192a182a172814280218082406420a984))).map Grid.toRows)
private def box17503_15_gram16_run8 : Option (Grid 11) := box17503_15_gram16_run8Rows.map Grid.ofRows
private theorem box17503_15_gram16_run8_eq : (box17503_15_gram16_run0.bind (run row17503Orientation.signs 8 0x42969276648297a192a182a172814280218082406420a984)) = box17503_15_gram16_run8 := by decide +kernel

private def box17503_15_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram16_run8.bind (run row17503Orientation.signs 4 0x42969276648297a1))).map Grid.toRows)
private def box17503_15_gram16_run16 : Option (Grid 11) := box17503_15_gram16_run16Rows.map Grid.ofRows
private theorem box17503_15_gram16_run16_eq : (box17503_15_gram16_run8.bind (run row17503Orientation.signs 4 0x42969276648297a1)) = box17503_15_gram16_run16 := by decide +kernel

private theorem box17503_15_gram16_run : box17503_15_gram15_left.bind (run row17503Orientation.signs 20 0x42969276648297a192a182a172814280218082406420a984918460848173807387a14281408184a0) = box17503_15_gram16_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x42969276648297a192a182a172814280218082406420a984918460848173807387a14281408184a0 box17503_15_gram16_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x42969276648297a192a182a172814280218082406420a984 box17503_15_gram16_run8_eq (box17503_15_gram16_run16_eq))

def box17503_15_gram16 : Tree 11 := .close 20 0x42969276648297a192a182a172814280218082406420a984918460848173807387a14281408184a0
private theorem box17503_15_gram16_checked : box17503_15_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram16_run (by decide +kernel)

private def box17503_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram15_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_15_gram17_run0 : Option (Grid 11) := box17503_15_gram17_run0Rows.map Grid.ofRows
private theorem box17503_15_gram17_run0_eq : (box17503_15_gram15_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_15_gram17_run0 := by decide +kernel

private theorem box17503_15_gram17_run : box17503_15_gram15_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_15_gram17_run0 :=
  box17503_15_gram17_run0_eq

def box17503_15_gram17 : Tree 11 := .close 1 0x87a1
private theorem box17503_15_gram17_checked : box17503_15_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram17_run (by decide +kernel)

def box17503_15_gram15 : Tree 11 := .split 5 0x4210408142a084a1a041 8 10 (-176538294099918) box17503_15_gram16 box17503_15_gram17
private theorem box17503_15_gram15_checked : box17503_15_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram15_run box17503_15_gram15_left_eq box17503_15_gram15_right_eq box17503_15_gram16_checked box17503_15_gram17_checked

def box17503_15_gram13 : Tree 11 := .split 9 0xa081a04140818671618384a1708187312180 1 10 (78309170554478) box17503_15_gram14 box17503_15_gram15
private theorem box17503_15_gram13_checked : box17503_15_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram13_run box17503_15_gram13_left_eq box17503_15_gram13_right_eq box17503_15_gram14_checked box17503_15_gram15_checked

private def box17503_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram12_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_15_gram18_run0 : Option (Grid 11) := box17503_15_gram18_run0Rows.map Grid.ofRows
private theorem box17503_15_gram18_run0_eq : (box17503_15_gram12_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_15_gram18_run0 := by decide +kernel

private theorem box17503_15_gram18_run : box17503_15_gram12_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_15_gram18_run0 :=
  box17503_15_gram18_run0_eq

private def box17503_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram18_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
private def box17503_15_gram18_left : Option (Grid 11) := box17503_15_gram18_leftRows.map Grid.ofRows
private theorem box17503_15_gram18_left_eq : splitChild? row17503Orientation.signs box17503_15_gram18_run0 0 0 1 10 (78309170554478) false = box17503_15_gram18_left := by decide +kernel

private def box17503_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram18_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
private def box17503_15_gram18_right : Option (Grid 11) := box17503_15_gram18_rightRows.map Grid.ofRows
private theorem box17503_15_gram18_right_eq : splitChild? row17503Orientation.signs box17503_15_gram18_run0 0 0 1 10 (78309170554478) true = box17503_15_gram18_right := by decide +kernel

private def box17503_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram18_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram19_run0 : Option (Grid 11) := box17503_15_gram19_run0Rows.map Grid.ofRows
private theorem box17503_15_gram19_run0_eq : (box17503_15_gram18_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram19_run0 := by decide +kernel

private theorem box17503_15_gram19_run : box17503_15_gram18_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram19_run0 :=
  box17503_15_gram19_run0_eq

private def box17503_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram19_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram19_left : Option (Grid 11) := box17503_15_gram19_leftRows.map Grid.ofRows
private theorem box17503_15_gram19_left_eq : splitChild? row17503Orientation.signs box17503_15_gram19_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram19_left := by decide +kernel

private def box17503_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram19_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram19_right : Option (Grid 11) := box17503_15_gram19_rightRows.map Grid.ofRows
private theorem box17503_15_gram19_right_eq : splitChild? row17503Orientation.signs box17503_15_gram19_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram19_right := by decide +kernel

private def box17503_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram19_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_15_gram20_run0 : Option (Grid 11) := box17503_15_gram20_run0Rows.map Grid.ofRows
private theorem box17503_15_gram20_run0_eq : (box17503_15_gram19_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram20_run0 := by decide +kernel

private theorem box17503_15_gram20_run : box17503_15_gram19_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram20_run0 :=
  box17503_15_gram20_run0_eq

private def box17503_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram20_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram20_left : Option (Grid 11) := box17503_15_gram20_leftRows.map Grid.ofRows
private theorem box17503_15_gram20_left_eq : splitChild? row17503Orientation.signs box17503_15_gram20_run0 0 0 1 8 (81750876334516) false = box17503_15_gram20_left := by decide +kernel

private def box17503_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram20_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram20_right : Option (Grid 11) := box17503_15_gram20_rightRows.map Grid.ofRows
private theorem box17503_15_gram20_right_eq : splitChild? row17503Orientation.signs box17503_15_gram20_run0 0 0 1 8 (81750876334516) true = box17503_15_gram20_right := by decide +kernel

private def box17503_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram20_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281218082404210a9849184718387a184a142a1408180312180))).map Grid.toRows)
private def box17503_15_gram21_run0 : Option (Grid 11) := box17503_15_gram21_run0Rows.map Grid.ofRows
private theorem box17503_15_gram21_run0_eq : (box17503_15_gram20_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281218082404210a9849184718387a184a142a1408180312180)) = box17503_15_gram21_run0 := by decide +kernel

private def box17503_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram21_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281218082404210a984))).map Grid.toRows)
private def box17503_15_gram21_run8 : Option (Grid 11) := box17503_15_gram21_run8Rows.map Grid.ofRows
private theorem box17503_15_gram21_run8_eq : (box17503_15_gram21_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281218082404210a984)) = box17503_15_gram21_run8 := by decide +kernel

private def box17503_15_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram21_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram21_run16 : Option (Grid 11) := box17503_15_gram21_run16Rows.map Grid.ofRows
private theorem box17503_15_gram21_run16_eq : (box17503_15_gram21_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram21_run16 := by decide +kernel

private theorem box17503_15_gram21_run : box17503_15_gram20_left.bind (run row17503Orientation.signs 17 0x927697a192a1a2817281218082404210a9849184718387a184a142a1408180312180) = box17503_15_gram21_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a1a2817281218082404210a9849184718387a184a142a1408180312180 box17503_15_gram21_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a2817281218082404210a984 box17503_15_gram21_run8_eq (box17503_15_gram21_run16_eq))

def box17503_15_gram21 : Tree 11 := .close 17 0x927697a192a1a2817281218082404210a9849184718387a184a142a1408180312180
private theorem box17503_15_gram21_checked : box17503_15_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram21_run (by decide +kernel)

private def box17503_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram20_right.bind (run row17503Orientation.signs 8 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210a984918442a184a02180a08140818031))).map Grid.toRows)
private def box17503_15_gram22_run0 : Option (Grid 11) := box17503_15_gram22_run0Rows.map Grid.ofRows
private theorem box17503_15_gram22_run0_eq : (box17503_15_gram20_right.bind (run row17503Orientation.signs 8 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210a984918442a184a02180a08140818031)) = box17503_15_gram22_run0 := by decide +kernel

private def box17503_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram22_run0.bind (run row17503Orientation.signs 8 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210))).map Grid.toRows)
private def box17503_15_gram22_run8 : Option (Grid 11) := box17503_15_gram22_run8Rows.map Grid.ofRows
private theorem box17503_15_gram22_run8_eq : (box17503_15_gram22_run0.bind (run row17503Orientation.signs 8 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210)) = box17503_15_gram22_run8 := by decide +kernel

private def box17503_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram22_run8.bind (run row17503Orientation.signs 6 0xa281a27121a7729682a5a285))).map Grid.toRows)
private def box17503_15_gram22_run16 : Option (Grid 11) := box17503_15_gram22_run16Rows.map Grid.ofRows
private theorem box17503_15_gram22_run16_eq : (box17503_15_gram22_run8.bind (run row17503Orientation.signs 6 0xa281a27121a7729682a5a285)) = box17503_15_gram22_run16 := by decide +kernel

private theorem box17503_15_gram22_run : box17503_15_gram20_right.bind (run row17503Orientation.signs 22 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210a984918442a184a02180a08140818031) = box17503_15_gram22_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210a984918442a184a02180a08140818031 box17503_15_gram22_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210 box17503_15_gram22_run8_eq (box17503_15_gram22_run16_eq))

def box17503_15_gram22 : Tree 11 := .close 22 0xa281a27121a7729682a5a28597a192a182a1a2414280218082404210a984918442a184a02180a08140818031
private theorem box17503_15_gram22_checked : box17503_15_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram22_run (by decide +kernel)

def box17503_15_gram20 : Tree 11 := .split 1 0x84a1 1 8 (81750876334516) box17503_15_gram21 box17503_15_gram22
private theorem box17503_15_gram20_checked : box17503_15_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram20_run box17503_15_gram20_left_eq box17503_15_gram20_right_eq box17503_15_gram21_checked box17503_15_gram22_checked

private def box17503_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram19_right.bind (run row17503Orientation.signs 8 0x82a5904184a075a8a087a2855183408187318031703171837083817387a1a081))).map Grid.toRows)
private def box17503_15_gram23_run0 : Option (Grid 11) := box17503_15_gram23_run0Rows.map Grid.ofRows
private theorem box17503_15_gram23_run0_eq : (box17503_15_gram19_right.bind (run row17503Orientation.signs 8 0x82a5904184a075a8a087a2855183408187318031703171837083817387a1a081)) = box17503_15_gram23_run0 := by decide +kernel

private def box17503_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram23_run0.bind (run row17503Orientation.signs 8 0x82a5904184a075a8a087a28551834081))).map Grid.toRows)
private def box17503_15_gram23_run8 : Option (Grid 11) := box17503_15_gram23_run8Rows.map Grid.ofRows
private theorem box17503_15_gram23_run8_eq : (box17503_15_gram23_run0.bind (run row17503Orientation.signs 8 0x82a5904184a075a8a087a28551834081)) = box17503_15_gram23_run8 := by decide +kernel

private theorem box17503_15_gram23_run : box17503_15_gram19_right.bind (run row17503Orientation.signs 16 0x82a5904184a075a8a087a2855183408187318031703171837083817387a1a081) = box17503_15_gram23_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a5904184a075a8a087a2855183408187318031703171837083817387a1a081 box17503_15_gram23_run0_eq (box17503_15_gram23_run8_eq)

private def box17503_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram23_run8 0 0 1 8 (84884488469615) false).map Grid.toRows)
private def box17503_15_gram23_left : Option (Grid 11) := box17503_15_gram23_leftRows.map Grid.ofRows
private theorem box17503_15_gram23_left_eq : splitChild? row17503Orientation.signs box17503_15_gram23_run8 0 0 1 8 (84884488469615) false = box17503_15_gram23_left := by decide +kernel

private def box17503_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram23_run8 0 0 1 8 (84884488469615) true).map Grid.toRows)
private def box17503_15_gram23_right : Option (Grid 11) := box17503_15_gram23_rightRows.map Grid.ofRows
private theorem box17503_15_gram23_right_eq : splitChild? row17503Orientation.signs box17503_15_gram23_run8 0 0 1 8 (84884488469615) true = box17503_15_gram23_right := by decide +kernel

private def box17503_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram23_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a281a08182712180))).map Grid.toRows)
private def box17503_15_gram24_run0 : Option (Grid 11) := box17503_15_gram24_run0Rows.map Grid.ofRows
private theorem box17503_15_gram24_run0_eq : (box17503_15_gram23_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a281a08182712180)) = box17503_15_gram24_run0 := by decide +kernel

private theorem box17503_15_gram24_run : box17503_15_gram23_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a281a08182712180) = box17503_15_gram24_run0 :=
  box17503_15_gram24_run0_eq

def box17503_15_gram24 : Tree 11 := .close 8 0x108380a2a08282a1a281a08182712180
private theorem box17503_15_gram24_checked : box17503_15_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram24_run (by decide +kernel)

private def box17503_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram23_right.bind (run row17503Orientation.signs 8 0x812021a9927682a5a28597a182a1a28172818271a251a98021805187a087918490847281408187318031))).map Grid.toRows)
private def box17503_15_gram25_run0 : Option (Grid 11) := box17503_15_gram25_run0Rows.map Grid.ofRows
private theorem box17503_15_gram25_run0_eq : (box17503_15_gram23_right.bind (run row17503Orientation.signs 8 0x812021a9927682a5a28597a182a1a28172818271a251a98021805187a087918490847281408187318031)) = box17503_15_gram25_run0 := by decide +kernel

private def box17503_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram25_run0.bind (run row17503Orientation.signs 8 0x812021a9927682a5a28597a182a1a28172818271a251a9802180))).map Grid.toRows)
private def box17503_15_gram25_run8 : Option (Grid 11) := box17503_15_gram25_run8Rows.map Grid.ofRows
private theorem box17503_15_gram25_run8_eq : (box17503_15_gram25_run0.bind (run row17503Orientation.signs 8 0x812021a9927682a5a28597a182a1a28172818271a251a9802180)) = box17503_15_gram25_run8 := by decide +kernel

private def box17503_15_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram25_run8.bind (run row17503Orientation.signs 5 0x812021a9927682a5a285))).map Grid.toRows)
private def box17503_15_gram25_run16 : Option (Grid 11) := box17503_15_gram25_run16Rows.map Grid.ofRows
private theorem box17503_15_gram25_run16_eq : (box17503_15_gram25_run8.bind (run row17503Orientation.signs 5 0x812021a9927682a5a285)) = box17503_15_gram25_run16 := by decide +kernel

private theorem box17503_15_gram25_run : box17503_15_gram23_right.bind (run row17503Orientation.signs 21 0x812021a9927682a5a28597a182a1a28172818271a251a98021805187a087918490847281408187318031) = box17503_15_gram25_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x812021a9927682a5a28597a182a1a28172818271a251a98021805187a087918490847281408187318031 box17503_15_gram25_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x812021a9927682a5a28597a182a1a28172818271a251a9802180 box17503_15_gram25_run8_eq (box17503_15_gram25_run16_eq))

def box17503_15_gram25 : Tree 11 := .close 21 0x812021a9927682a5a28597a182a1a28172818271a251a98021805187a087918490847281408187318031
private theorem box17503_15_gram25_checked : box17503_15_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram25_run (by decide +kernel)

def box17503_15_gram23 : Tree 11 := .split 16 0x82a5904184a075a8a087a2855183408187318031703171837083817387a1a081 1 8 (84884488469615) box17503_15_gram24 box17503_15_gram25
private theorem box17503_15_gram23_checked : box17503_15_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram23_run box17503_15_gram23_left_eq box17503_15_gram23_right_eq box17503_15_gram24_checked box17503_15_gram25_checked

def box17503_15_gram19 : Tree 11 := .split 1 0xa041 8 10 (-176538294099918) box17503_15_gram20 box17503_15_gram23
private theorem box17503_15_gram19_checked : box17503_15_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram19_run box17503_15_gram19_left_eq box17503_15_gram19_right_eq box17503_15_gram20_checked box17503_15_gram23_checked

private def box17503_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram18_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram26_run0 : Option (Grid 11) := box17503_15_gram26_run0Rows.map Grid.ofRows
private theorem box17503_15_gram26_run0_eq : (box17503_15_gram18_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram26_run0 := by decide +kernel

private theorem box17503_15_gram26_run : box17503_15_gram18_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram26_run0 :=
  box17503_15_gram26_run0_eq

private def box17503_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram26_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram26_left : Option (Grid 11) := box17503_15_gram26_leftRows.map Grid.ofRows
private theorem box17503_15_gram26_left_eq : splitChild? row17503Orientation.signs box17503_15_gram26_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram26_left := by decide +kernel

private def box17503_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram26_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram26_right : Option (Grid 11) := box17503_15_gram26_rightRows.map Grid.ofRows
private theorem box17503_15_gram26_right_eq : splitChild? row17503Orientation.signs box17503_15_gram26_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram26_right := by decide +kernel

private def box17503_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram26_left.bind (run row17503Orientation.signs 2 0xa98484a0))).map Grid.toRows)
private def box17503_15_gram27_run0 : Option (Grid 11) := box17503_15_gram27_run0Rows.map Grid.ofRows
private theorem box17503_15_gram27_run0_eq : (box17503_15_gram26_left.bind (run row17503Orientation.signs 2 0xa98484a0)) = box17503_15_gram27_run0 := by decide +kernel

private theorem box17503_15_gram27_run : box17503_15_gram26_left.bind (run row17503Orientation.signs 2 0xa98484a0) = box17503_15_gram27_run0 :=
  box17503_15_gram27_run0_eq

private def box17503_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram27_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram27_left : Option (Grid 11) := box17503_15_gram27_leftRows.map Grid.ofRows
private theorem box17503_15_gram27_left_eq : splitChild? row17503Orientation.signs box17503_15_gram27_run0 0 0 1 8 (81750876334516) false = box17503_15_gram27_left := by decide +kernel

private def box17503_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram27_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram27_right : Option (Grid 11) := box17503_15_gram27_rightRows.map Grid.ofRows
private theorem box17503_15_gram27_right_eq : splitChild? row17503Orientation.signs box17503_15_gram27_run0 0 0 1 8 (81750876334516) true = box17503_15_gram27_right := by decide +kernel

private def box17503_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram27_left.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1748184a042804210a081408180312180))).map Grid.toRows)
private def box17503_15_gram28_run0 : Option (Grid 11) := box17503_15_gram28_run0Rows.map Grid.ofRows
private theorem box17503_15_gram28_run0_eq : (box17503_15_gram27_left.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1748184a042804210a081408180312180)) = box17503_15_gram28_run0 := by decide +kernel

private def box17503_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram28_run0.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1))).map Grid.toRows)
private def box17503_15_gram28_run8 : Option (Grid 11) := box17503_15_gram28_run8Rows.map Grid.ofRows
private theorem box17503_15_gram28_run8_eq : (box17503_15_gram28_run0.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1)) = box17503_15_gram28_run8 := by decide +kernel

private def box17503_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram28_run8.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a1))).map Grid.toRows)
private def box17503_15_gram28_run16 : Option (Grid 11) := box17503_15_gram28_run16Rows.map Grid.ofRows
private theorem box17503_15_gram28_run16_eq : (box17503_15_gram28_run8.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a1)) = box17503_15_gram28_run16 := by decide +kernel

private def box17503_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram28_run16.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a1))).map Grid.toRows)
private def box17503_15_gram28_run24 : Option (Grid 11) := box17503_15_gram28_run24Rows.map Grid.ofRows
private theorem box17503_15_gram28_run24_eq : (box17503_15_gram28_run16.bind (run row17503Orientation.signs 8 0x864286a042808240a620427682a5a28560848692a08292a1)) = box17503_15_gram28_run24 := by decide +kernel

private def box17503_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram28_run24.bind (run row17503Orientation.signs 4 0x864286a042808240))).map Grid.toRows)
private def box17503_15_gram28_run32 : Option (Grid 11) := box17503_15_gram28_run32Rows.map Grid.ofRows
private theorem box17503_15_gram28_run32_eq : (box17503_15_gram28_run24.bind (run row17503Orientation.signs 4 0x864286a042808240)) = box17503_15_gram28_run32 := by decide +kernel

private theorem box17503_15_gram28_run : box17503_15_gram27_left.bind (run row17503Orientation.signs 36 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1748184a042804210a081408180312180) = box17503_15_gram28_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1748184a042804210a081408180312180 box17503_15_gram28_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1 box17503_15_gram28_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a1 box17503_15_gram28_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x864286a042808240a620427682a5a28560848692a08292a1 box17503_15_gram28_run24_eq (box17503_15_gram28_run32_eq))))

def box17503_15_gram28 : Tree 11 := .close 36 0x864286a042808240a620427682a5a28560848692a08292a182a172a1218064a9729682a5a28592a182a1218082a5a285a9849184825474a1748184a042804210a081408180312180
private theorem box17503_15_gram28_checked : box17503_15_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram28_run (by decide +kernel)

private def box17503_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram27_right.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1a041904184a0218091a8a08140818031))).map Grid.toRows)
private def box17503_15_gram29_run0 : Option (Grid 11) := box17503_15_gram29_run0Rows.map Grid.ofRows
private theorem box17503_15_gram29_run0_eq : (box17503_15_gram27_right.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1a041904184a0218091a8a08140818031)) = box17503_15_gram29_run0 := by decide +kernel

private def box17503_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram29_run0.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1))).map Grid.toRows)
private def box17503_15_gram29_run8 : Option (Grid 11) := box17503_15_gram29_run8Rows.map Grid.ofRows
private theorem box17503_15_gram29_run8_eq : (box17503_15_gram29_run0.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1)) = box17503_15_gram29_run8 := by decide +kernel

private def box17503_15_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram29_run8.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a4))).map Grid.toRows)
private def box17503_15_gram29_run16 : Option (Grid 11) := box17503_15_gram29_run16Rows.map Grid.ofRows
private theorem box17503_15_gram29_run16_eq : (box17503_15_gram29_run8.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a4)) = box17503_15_gram29_run16 := by decide +kernel

private def box17503_15_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram29_run16.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a2858692))).map Grid.toRows)
private def box17503_15_gram29_run24 : Option (Grid 11) := box17503_15_gram29_run24Rows.map Grid.ofRows
private theorem box17503_15_gram29_run24_eq : (box17503_15_gram29_run16.bind (run row17503Orientation.signs 8 0x826486926482864292a14280218082a5a2858692)) = box17503_15_gram29_run24 := by decide +kernel

private def box17503_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram29_run24.bind (run row17503Orientation.signs 2 0x82648692))).map Grid.toRows)
private def box17503_15_gram29_run32 : Option (Grid 11) := box17503_15_gram29_run32Rows.map Grid.ofRows
private theorem box17503_15_gram29_run32_eq : (box17503_15_gram29_run24.bind (run row17503Orientation.signs 2 0x82648692)) = box17503_15_gram29_run32 := by decide +kernel

private theorem box17503_15_gram29_run : box17503_15_gram27_right.bind (run row17503Orientation.signs 34 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1a041904184a0218091a8a08140818031) = box17503_15_gram29_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1a041904184a0218091a8a08140818031 box17503_15_gram29_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1 box17503_15_gram29_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a4 box17503_15_gram29_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x826486926482864292a14280218082a5a2858692 box17503_15_gram29_run24_eq (box17503_15_gram29_run32_eq))))

def box17503_15_gram29 : Tree 11 := .close 34 0x826486926482864292a14280218082a5a285869292a121808240429664a982a5a28592a48254a9809081428042109184908490a1a041904184a0218091a8a08140818031
private theorem box17503_15_gram29_checked : box17503_15_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram29_run (by decide +kernel)

def box17503_15_gram27 : Tree 11 := .split 2 0xa98484a0 1 8 (81750876334516) box17503_15_gram28 box17503_15_gram29
private theorem box17503_15_gram27_checked : box17503_15_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram27_run box17503_15_gram27_left_eq box17503_15_gram27_right_eq box17503_15_gram28_checked box17503_15_gram29_checked

private theorem box17503_15_gram30_run : box17503_15_gram26_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram26_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram26_right

private def box17503_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram26_right 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram30_left : Option (Grid 11) := box17503_15_gram30_leftRows.map Grid.ofRows
private theorem box17503_15_gram30_left_eq : splitChild? row17503Orientation.signs box17503_15_gram26_right 0 0 1 8 (81750876334516) false = box17503_15_gram30_left := by decide +kernel

private def box17503_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram26_right 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram30_right : Option (Grid 11) := box17503_15_gram30_rightRows.map Grid.ofRows
private theorem box17503_15_gram30_right_eq : splitChild? row17503Orientation.signs box17503_15_gram26_right 0 0 1 8 (81750876334516) true = box17503_15_gram30_right := by decide +kernel

private def box17503_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram30_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a28082a5a28582a1a08180312180))).map Grid.toRows)
private def box17503_15_gram31_run0 : Option (Grid 11) := box17503_15_gram31_run0Rows.map Grid.ofRows
private theorem box17503_15_gram31_run0_eq : (box17503_15_gram30_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a28082a5a28582a1a08180312180)) = box17503_15_gram31_run0 := by decide +kernel

private def box17503_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram31_run0.bind (run row17503Orientation.signs 3 0x108380a2a082))).map Grid.toRows)
private def box17503_15_gram31_run8 : Option (Grid 11) := box17503_15_gram31_run8Rows.map Grid.ofRows
private theorem box17503_15_gram31_run8_eq : (box17503_15_gram31_run0.bind (run row17503Orientation.signs 3 0x108380a2a082)) = box17503_15_gram31_run8 := by decide +kernel

private theorem box17503_15_gram31_run : box17503_15_gram30_left.bind (run row17503Orientation.signs 11 0x108380a2a08282a1a28082a5a28582a1a08180312180) = box17503_15_gram31_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x108380a2a08282a1a28082a5a28582a1a08180312180 box17503_15_gram31_run0_eq (box17503_15_gram31_run8_eq)

def box17503_15_gram31 : Tree 11 := .close 11 0x108380a2a08282a1a28082a5a28582a1a08180312180
private theorem box17503_15_gram31_checked : box17503_15_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram31_run (by decide +kernel)

private def box17503_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram30_right.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a0218050a8a08140818031))).map Grid.toRows)
private def box17503_15_gram32_run0 : Option (Grid 11) := box17503_15_gram32_run0Rows.map Grid.ofRows
private theorem box17503_15_gram32_run0_eq : (box17503_15_gram30_right.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a0218050a8a08140818031)) = box17503_15_gram32_run0 := by decide +kernel

private def box17503_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram32_run0.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a980428042109184))).map Grid.toRows)
private def box17503_15_gram32_run8 : Option (Grid 11) := box17503_15_gram32_run8Rows.map Grid.ofRows
private theorem box17503_15_gram32_run8_eq : (box17503_15_gram32_run0.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a980428042109184)) = box17503_15_gram32_run8 := by decide +kernel

private def box17503_15_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram32_run8.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281))).map Grid.toRows)
private def box17503_15_gram32_run16 : Option (Grid 11) := box17503_15_gram32_run16Rows.map Grid.ofRows
private theorem box17503_15_gram32_run16_eq : (box17503_15_gram32_run8.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281)) = box17503_15_gram32_run16 := by decide +kernel

private def box17503_15_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram32_run16.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a0825082))).map Grid.toRows)
private def box17503_15_gram32_run24 : Option (Grid 11) := box17503_15_gram32_run24Rows.map Grid.ofRows
private theorem box17503_15_gram32_run24_eq : (box17503_15_gram32_run16.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a0825082)) = box17503_15_gram32_run24 := by decide +kernel

private def box17503_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram32_run24.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490))).map Grid.toRows)
private def box17503_15_gram32_run32 : Option (Grid 11) := box17503_15_gram32_run32Rows.map Grid.ofRows
private theorem box17503_15_gram32_run32_eq : (box17503_15_gram32_run24.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490)) = box17503_15_gram32_run32 := by decide +kernel

private def box17503_15_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram32_run32.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285))).map Grid.toRows)
private def box17503_15_gram32_run40 : Option (Grid 11) := box17503_15_gram32_run40Rows.map Grid.ofRows
private theorem box17503_15_gram32_run40_eq : (box17503_15_gram32_run32.bind (run row17503Orientation.signs 8 0xa0626052a67161808620652082a5a285)) = box17503_15_gram32_run40 := by decide +kernel

private theorem box17503_15_gram32_run : box17503_15_gram30_right.bind (run row17503Orientation.signs 48 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a0218050a8a08140818031) = box17503_15_gram32_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a0218050a8a08140818031 box17503_15_gram32_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a980428042109184 box17503_15_gram32_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281 box17503_15_gram32_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a0825082 box17503_15_gram32_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490 box17503_15_gram32_run32_eq (box17503_15_gram32_run40_eq)))))

def box17503_15_gram32 : Tree 11 := .close 48 0xa0626052a67161808620652082a5a285608486925082605292a182a021a08490a940927682a5a28590a490a2a082508292a172a182a0218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a0218050a8a08140818031
private theorem box17503_15_gram32_checked : box17503_15_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram32_run (by decide +kernel)

def box17503_15_gram30 : Tree 11 := .split 0 0x0 1 8 (81750876334516) box17503_15_gram31 box17503_15_gram32
private theorem box17503_15_gram30_checked : box17503_15_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram30_run box17503_15_gram30_left_eq box17503_15_gram30_right_eq box17503_15_gram31_checked box17503_15_gram32_checked

def box17503_15_gram26 : Tree 11 := .split 1 0xa041 8 10 (-176538294099918) box17503_15_gram27 box17503_15_gram30
private theorem box17503_15_gram26_checked : box17503_15_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram26_run box17503_15_gram26_left_eq box17503_15_gram26_right_eq box17503_15_gram27_checked box17503_15_gram30_checked

def box17503_15_gram18 : Tree 11 := .split 3 0x408184a18031 1 10 (78309170554478) box17503_15_gram19 box17503_15_gram26
private theorem box17503_15_gram18_checked : box17503_15_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram18_run box17503_15_gram18_left_eq box17503_15_gram18_right_eq box17503_15_gram19_checked box17503_15_gram26_checked

def box17503_15_gram12 : Tree 11 := .split 6 0x82a5a28582a5a28582a5a285 1 8 (57881936604164) box17503_15_gram13 box17503_15_gram18
private theorem box17503_15_gram12_checked : box17503_15_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram12_run box17503_15_gram12_left_eq box17503_15_gram12_right_eq box17503_15_gram13_checked box17503_15_gram18_checked

private theorem box17503_15_gram33_run : box17503_15_gram11_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram11_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram11_right

private def box17503_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram11_right 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram33_left : Option (Grid 11) := box17503_15_gram33_leftRows.map Grid.ofRows
private theorem box17503_15_gram33_left_eq : splitChild? row17503Orientation.signs box17503_15_gram11_right 0 0 1 8 (57881936604164) false = box17503_15_gram33_left := by decide +kernel

private def box17503_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram11_right 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram33_right : Option (Grid 11) := box17503_15_gram33_rightRows.map Grid.ofRows
private theorem box17503_15_gram33_right_eq : splitChild? row17503Orientation.signs box17503_15_gram11_right 0 0 1 8 (57881936604164) true = box17503_15_gram33_right := by decide +kernel

private def box17503_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram33_left.bind (run row17503Orientation.signs 4 0xa18787a1a8718731))).map Grid.toRows)
private def box17503_15_gram34_run0 : Option (Grid 11) := box17503_15_gram34_run0Rows.map Grid.ofRows
private theorem box17503_15_gram34_run0_eq : (box17503_15_gram33_left.bind (run row17503Orientation.signs 4 0xa18787a1a8718731)) = box17503_15_gram34_run0 := by decide +kernel

private theorem box17503_15_gram34_run : box17503_15_gram33_left.bind (run row17503Orientation.signs 4 0xa18787a1a8718731) = box17503_15_gram34_run0 :=
  box17503_15_gram34_run0_eq

def box17503_15_gram34 : Tree 11 := .close 4 0xa18787a1a8718731
private theorem box17503_15_gram34_checked : box17503_15_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram34_run (by decide +kernel)

private def box17503_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram33_right.bind (run row17503Orientation.signs 3 0x408184a18731))).map Grid.toRows)
private def box17503_15_gram35_run0 : Option (Grid 11) := box17503_15_gram35_run0Rows.map Grid.ofRows
private theorem box17503_15_gram35_run0_eq : (box17503_15_gram33_right.bind (run row17503Orientation.signs 3 0x408184a18731)) = box17503_15_gram35_run0 := by decide +kernel

private theorem box17503_15_gram35_run : box17503_15_gram33_right.bind (run row17503Orientation.signs 3 0x408184a18731) = box17503_15_gram35_run0 :=
  box17503_15_gram35_run0_eq

private def box17503_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram35_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
private def box17503_15_gram35_left : Option (Grid 11) := box17503_15_gram35_leftRows.map Grid.ofRows
private theorem box17503_15_gram35_left_eq : splitChild? row17503Orientation.signs box17503_15_gram35_run0 0 0 1 10 (78309170554478) false = box17503_15_gram35_left := by decide +kernel

private def box17503_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram35_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
private def box17503_15_gram35_right : Option (Grid 11) := box17503_15_gram35_rightRows.map Grid.ofRows
private theorem box17503_15_gram35_right_eq : splitChild? row17503Orientation.signs box17503_15_gram35_run0 0 0 1 10 (78309170554478) true = box17503_15_gram35_right := by decide +kernel

private def box17503_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram35_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram36_run0 : Option (Grid 11) := box17503_15_gram36_run0Rows.map Grid.ofRows
private theorem box17503_15_gram36_run0_eq : (box17503_15_gram35_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram36_run0 := by decide +kernel

private theorem box17503_15_gram36_run : box17503_15_gram35_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram36_run0 :=
  box17503_15_gram36_run0_eq

private def box17503_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram36_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram36_left : Option (Grid 11) := box17503_15_gram36_leftRows.map Grid.ofRows
private theorem box17503_15_gram36_left_eq : splitChild? row17503Orientation.signs box17503_15_gram36_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram36_left := by decide +kernel

private def box17503_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram36_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram36_right : Option (Grid 11) := box17503_15_gram36_rightRows.map Grid.ofRows
private theorem box17503_15_gram36_right_eq : splitChild? row17503Orientation.signs box17503_15_gram36_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram36_right := by decide +kernel

private def box17503_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram36_left.bind (run row17503Orientation.signs 8 0xa08550a250a1a081a871a071a25187318031703151a8a1875187a087718351837083817387a1))).map Grid.toRows)
private def box17503_15_gram37_run0 : Option (Grid 11) := box17503_15_gram37_run0Rows.map Grid.ofRows
private theorem box17503_15_gram37_run0_eq : (box17503_15_gram36_left.bind (run row17503Orientation.signs 8 0xa08550a250a1a081a871a071a25187318031703151a8a1875187a087718351837083817387a1)) = box17503_15_gram37_run0 := by decide +kernel

private def box17503_15_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram37_run0.bind (run row17503Orientation.signs 8 0xa08550a250a1a081a871a071a25187318031703151a8))).map Grid.toRows)
private def box17503_15_gram37_run8 : Option (Grid 11) := box17503_15_gram37_run8Rows.map Grid.ofRows
private theorem box17503_15_gram37_run8_eq : (box17503_15_gram37_run0.bind (run row17503Orientation.signs 8 0xa08550a250a1a081a871a071a25187318031703151a8)) = box17503_15_gram37_run8 := by decide +kernel

private def box17503_15_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram37_run8.bind (run row17503Orientation.signs 3 0xa08550a250a1))).map Grid.toRows)
private def box17503_15_gram37_run16 : Option (Grid 11) := box17503_15_gram37_run16Rows.map Grid.ofRows
private theorem box17503_15_gram37_run16_eq : (box17503_15_gram37_run8.bind (run row17503Orientation.signs 3 0xa08550a250a1)) = box17503_15_gram37_run16 := by decide +kernel

private theorem box17503_15_gram37_run : box17503_15_gram36_left.bind (run row17503Orientation.signs 19 0xa08550a250a1a081a871a071a25187318031703151a8a1875187a087718351837083817387a1) = box17503_15_gram37_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa08550a250a1a081a871a071a25187318031703151a8a1875187a087718351837083817387a1 box17503_15_gram37_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa08550a250a1a081a871a071a25187318031703151a8 box17503_15_gram37_run8_eq (box17503_15_gram37_run16_eq))

def box17503_15_gram37 : Tree 11 := .close 19 0xa08550a250a1a081a871a071a25187318031703151a8a1875187a087718351837083817387a1
private theorem box17503_15_gram37_checked : box17503_15_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram37_run (by decide +kernel)

private def box17503_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram36_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_15_gram38_run0 : Option (Grid 11) := box17503_15_gram38_run0Rows.map Grid.ofRows
private theorem box17503_15_gram38_run0_eq : (box17503_15_gram36_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_15_gram38_run0 := by decide +kernel

private theorem box17503_15_gram38_run : box17503_15_gram36_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_15_gram38_run0 :=
  box17503_15_gram38_run0_eq

def box17503_15_gram38 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_15_gram38_checked : box17503_15_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram38_run (by decide +kernel)

def box17503_15_gram36 : Tree 11 := .split 1 0xa041 8 10 (-127423732327198) box17503_15_gram37 box17503_15_gram38
private theorem box17503_15_gram36_checked : box17503_15_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram36_run box17503_15_gram36_left_eq box17503_15_gram36_right_eq box17503_15_gram37_checked box17503_15_gram38_checked

private def box17503_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram35_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram39_run0 : Option (Grid 11) := box17503_15_gram39_run0Rows.map Grid.ofRows
private theorem box17503_15_gram39_run0_eq : (box17503_15_gram35_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram39_run0 := by decide +kernel

private theorem box17503_15_gram39_run : box17503_15_gram35_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram39_run0 :=
  box17503_15_gram39_run0_eq

private def box17503_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram39_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram39_left : Option (Grid 11) := box17503_15_gram39_leftRows.map Grid.ofRows
private theorem box17503_15_gram39_left_eq : splitChild? row17503Orientation.signs box17503_15_gram39_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram39_left := by decide +kernel

private def box17503_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram39_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram39_right : Option (Grid 11) := box17503_15_gram39_rightRows.map Grid.ofRows
private theorem box17503_15_gram39_right_eq : splitChild? row17503Orientation.signs box17503_15_gram39_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram39_right := by decide +kernel

private def box17503_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram39_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_15_gram40_run0 : Option (Grid 11) := box17503_15_gram40_run0Rows.map Grid.ofRows
private theorem box17503_15_gram40_run0_eq : (box17503_15_gram39_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_15_gram40_run0 := by decide +kernel

private theorem box17503_15_gram40_run : box17503_15_gram39_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_15_gram40_run0 :=
  box17503_15_gram40_run0_eq

private def box17503_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram40_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram40_left : Option (Grid 11) := box17503_15_gram40_leftRows.map Grid.ofRows
private theorem box17503_15_gram40_left_eq : splitChild? row17503Orientation.signs box17503_15_gram40_run0 0 0 1 8 (81750876334516) false = box17503_15_gram40_left := by decide +kernel

private def box17503_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram40_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram40_right : Option (Grid 11) := box17503_15_gram40_rightRows.map Grid.ofRows
private theorem box17503_15_gram40_right_eq : splitChild? row17503Orientation.signs box17503_15_gram40_run0 0 0 1 8 (81750876334516) true = box17503_15_gram40_right := by decide +kernel

private def box17503_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram40_left.bind (run row17503Orientation.signs 8 0x817387a187a3a32121802130321021a8a28582a18031))).map Grid.toRows)
private def box17503_15_gram41_run0 : Option (Grid 11) := box17503_15_gram41_run0Rows.map Grid.ofRows
private theorem box17503_15_gram41_run0_eq : (box17503_15_gram40_left.bind (run row17503Orientation.signs 8 0x817387a187a3a32121802130321021a8a28582a18031)) = box17503_15_gram41_run0 := by decide +kernel

private def box17503_15_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram41_run0.bind (run row17503Orientation.signs 3 0x817387a187a3))).map Grid.toRows)
private def box17503_15_gram41_run8 : Option (Grid 11) := box17503_15_gram41_run8Rows.map Grid.ofRows
private theorem box17503_15_gram41_run8_eq : (box17503_15_gram41_run0.bind (run row17503Orientation.signs 3 0x817387a187a3)) = box17503_15_gram41_run8 := by decide +kernel

private theorem box17503_15_gram41_run : box17503_15_gram40_left.bind (run row17503Orientation.signs 11 0x817387a187a3a32121802130321021a8a28582a18031) = box17503_15_gram41_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x817387a187a3a32121802130321021a8a28582a18031 box17503_15_gram41_run0_eq (box17503_15_gram41_run8_eq)

def box17503_15_gram41 : Tree 11 := .close 11 0x817387a187a3a32121802130321021a8a28582a18031
private theorem box17503_15_gram41_checked : box17503_15_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram41_run (by decide +kernel)

private def box17503_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram40_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_15_gram42_run0 : Option (Grid 11) := box17503_15_gram42_run0Rows.map Grid.ofRows
private theorem box17503_15_gram42_run0_eq : (box17503_15_gram40_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_15_gram42_run0 := by decide +kernel

private theorem box17503_15_gram42_run : box17503_15_gram40_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_15_gram42_run0 :=
  box17503_15_gram42_run0_eq

private def box17503_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram42_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram42_left : Option (Grid 11) := box17503_15_gram42_leftRows.map Grid.ofRows
private theorem box17503_15_gram42_left_eq : splitChild? row17503Orientation.signs box17503_15_gram42_run0 0 0 1 10 (90587810997658) false = box17503_15_gram42_left := by decide +kernel

private def box17503_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram42_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram42_right : Option (Grid 11) := box17503_15_gram42_rightRows.map Grid.ofRows
private theorem box17503_15_gram42_right_eq : splitChild? row17503Orientation.signs box17503_15_gram42_run0 0 0 1 10 (90587810997658) true = box17503_15_gram42_right := by decide +kernel

private def box17503_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram42_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a25075a850a8a0877183708350a287a1a081))).map Grid.toRows)
private def box17503_15_gram43_run0 : Option (Grid 11) := box17503_15_gram43_run0Rows.map Grid.ofRows
private theorem box17503_15_gram43_run0_eq : (box17503_15_gram42_left.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a25075a850a8a0877183708350a287a1a081)) = box17503_15_gram43_run0 := by decide +kernel

private def box17503_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram43_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a250))).map Grid.toRows)
private def box17503_15_gram43_run8 : Option (Grid 11) := box17503_15_gram43_run8Rows.map Grid.ofRows
private theorem box17503_15_gram43_run8_eq : (box17503_15_gram43_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a250)) = box17503_15_gram43_run8 := by decide +kernel

private def box17503_15_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram43_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a2857285))).map Grid.toRows)
private def box17503_15_gram43_run16 : Option (Grid 11) := box17503_15_gram43_run16Rows.map Grid.ofRows
private theorem box17503_15_gram43_run16_eq : (box17503_15_gram43_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a2857285)) = box17503_15_gram43_run16 := by decide +kernel

private def box17503_15_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram43_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a9802180))).map Grid.toRows)
private def box17503_15_gram43_run24 : Option (Grid 11) := box17503_15_gram43_run24Rows.map Grid.ofRows
private theorem box17503_15_gram43_run24_eq : (box17503_15_gram43_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a19781a28182a0a9802180)) = box17503_15_gram43_run24 := by decide +kernel

private def box17503_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram43_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram43_run32 : Option (Grid 11) := box17503_15_gram43_run32Rows.map Grid.ofRows
private theorem box17503_15_gram43_run32_eq : (box17503_15_gram43_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram43_run32 := by decide +kernel

private theorem box17503_15_gram43_run : box17503_15_gram42_left.bind (run row17503Orientation.signs 33 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a25075a850a8a0877183708350a287a1a081) = box17503_15_gram43_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a25075a850a8a0877183708350a287a1a081 box17503_15_gram43_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a250 box17503_15_gram43_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a2857285 box17503_15_gram43_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276728575a192a19781a28182a0a9802180 box17503_15_gram43_run24_eq (box17503_15_gram43_run32_eq))))

def box17503_15_gram43 : Tree 11 := .close 33 0x9276728575a192a19781a28182a0a980218082702130321021a85187a087a28572859184908482a190418731703184a0a25075a850a8a0877183708350a287a1a081
private theorem box17503_15_gram43_checked : box17503_15_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram43_run (by decide +kernel)

private def box17503_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram42_right.bind (run row17503Orientation.signs 8 0x51878731703175a851a870a8718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram44_run0 : Option (Grid 11) := box17503_15_gram44_run0Rows.map Grid.ofRows
private theorem box17503_15_gram44_run0_eq : (box17503_15_gram42_right.bind (run row17503Orientation.signs 8 0x51878731703175a851a870a8718387a184a1a081)) = box17503_15_gram44_run0 := by decide +kernel

private def box17503_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram44_run0.bind (run row17503Orientation.signs 2 0x51878731))).map Grid.toRows)
private def box17503_15_gram44_run8 : Option (Grid 11) := box17503_15_gram44_run8Rows.map Grid.ofRows
private theorem box17503_15_gram44_run8_eq : (box17503_15_gram44_run0.bind (run row17503Orientation.signs 2 0x51878731)) = box17503_15_gram44_run8 := by decide +kernel

private theorem box17503_15_gram44_run : box17503_15_gram42_right.bind (run row17503Orientation.signs 10 0x51878731703175a851a870a8718387a184a1a081) = box17503_15_gram44_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51878731703175a851a870a8718387a184a1a081 box17503_15_gram44_run0_eq (box17503_15_gram44_run8_eq)

private def box17503_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram44_run8 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram44_left : Option (Grid 11) := box17503_15_gram44_leftRows.map Grid.ofRows
private theorem box17503_15_gram44_left_eq : splitChild? row17503Orientation.signs box17503_15_gram44_run8 0 0 8 10 (-139702372770378) false = box17503_15_gram44_left := by decide +kernel

private def box17503_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram44_run8 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram44_right : Option (Grid 11) := box17503_15_gram44_rightRows.map Grid.ofRows
private theorem box17503_15_gram44_right_eq : splitChild? row17503Orientation.signs box17503_15_gram44_run8 0 0 8 10 (-139702372770378) true = box17503_15_gram44_right := by decide +kernel

private def box17503_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram44_left.bind (run row17503Orientation.signs 8 0x21a7218772969276a285728592a182a19781a2818271a251a980218051a882a59184908484a0))).map Grid.toRows)
private def box17503_15_gram45_run0 : Option (Grid 11) := box17503_15_gram45_run0Rows.map Grid.ofRows
private theorem box17503_15_gram45_run0_eq : (box17503_15_gram44_left.bind (run row17503Orientation.signs 8 0x21a7218772969276a285728592a182a19781a2818271a251a980218051a882a59184908484a0)) = box17503_15_gram45_run0 := by decide +kernel

private def box17503_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram45_run0.bind (run row17503Orientation.signs 8 0x21a7218772969276a285728592a182a19781a2818271))).map Grid.toRows)
private def box17503_15_gram45_run8 : Option (Grid 11) := box17503_15_gram45_run8Rows.map Grid.ofRows
private theorem box17503_15_gram45_run8_eq : (box17503_15_gram45_run0.bind (run row17503Orientation.signs 8 0x21a7218772969276a285728592a182a19781a2818271)) = box17503_15_gram45_run8 := by decide +kernel

private def box17503_15_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram45_run8.bind (run row17503Orientation.signs 3 0x21a721877296))).map Grid.toRows)
private def box17503_15_gram45_run16 : Option (Grid 11) := box17503_15_gram45_run16Rows.map Grid.ofRows
private theorem box17503_15_gram45_run16_eq : (box17503_15_gram45_run8.bind (run row17503Orientation.signs 3 0x21a721877296)) = box17503_15_gram45_run16 := by decide +kernel

private theorem box17503_15_gram45_run : box17503_15_gram44_left.bind (run row17503Orientation.signs 19 0x21a7218772969276a285728592a182a19781a2818271a251a980218051a882a59184908484a0) = box17503_15_gram45_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a7218772969276a285728592a182a19781a2818271a251a980218051a882a59184908484a0 box17503_15_gram45_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7218772969276a285728592a182a19781a2818271 box17503_15_gram45_run8_eq (box17503_15_gram45_run16_eq))

def box17503_15_gram45 : Tree 11 := .close 19 0x21a7218772969276a285728592a182a19781a2818271a251a980218051a882a59184908484a0
private theorem box17503_15_gram45_checked : box17503_15_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram45_run (by decide +kernel)

private def box17503_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram44_right.bind (run row17503Orientation.signs 8 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a0879184718350a287a184a1a081408184a0))).map Grid.toRows)
private def box17503_15_gram46_run0 : Option (Grid 11) := box17503_15_gram46_run0Rows.map Grid.ofRows
private theorem box17503_15_gram46_run0_eq : (box17503_15_gram44_right.bind (run row17503Orientation.signs 8 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a0879184718350a287a184a1a081408184a0)) = box17503_15_gram46_run0 := by decide +kernel

private def box17503_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram46_run0.bind (run row17503Orientation.signs 8 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a087))).map Grid.toRows)
private def box17503_15_gram46_run8 : Option (Grid 11) := box17503_15_gram46_run8Rows.map Grid.ofRows
private theorem box17503_15_gram46_run8_eq : (box17503_15_gram46_run0.bind (run row17503Orientation.signs 8 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a087)) = box17503_15_gram46_run8 := by decide +kernel

private def box17503_15_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram46_run8.bind (run row17503Orientation.signs 7 0x21a99276a2857285a98491849781))).map Grid.toRows)
private def box17503_15_gram46_run16 : Option (Grid 11) := box17503_15_gram46_run16Rows.map Grid.ofRows
private theorem box17503_15_gram46_run16_eq : (box17503_15_gram46_run8.bind (run row17503Orientation.signs 7 0x21a99276a2857285a98491849781)) = box17503_15_gram46_run16 := by decide +kernel

private theorem box17503_15_gram46_run : box17503_15_gram44_right.bind (run row17503Orientation.signs 23 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a0879184718350a287a184a1a081408184a0) = box17503_15_gram46_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a0879184718350a287a184a1a081408184a0 box17503_15_gram46_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a087 box17503_15_gram46_run8_eq (box17503_15_gram46_run16_eq))

def box17503_15_gram46 : Tree 11 := .close 23 0x21a99276a2857285a9849184978184a082a0a250215075a850a85187a0879184718350a287a184a1a081408184a0
private theorem box17503_15_gram46_checked : box17503_15_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram46_run (by decide +kernel)

def box17503_15_gram44 : Tree 11 := .split 10 0x51878731703175a851a870a8718387a184a1a081 8 10 (-139702372770378) box17503_15_gram45 box17503_15_gram46
private theorem box17503_15_gram44_checked : box17503_15_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram44_run box17503_15_gram44_left_eq box17503_15_gram44_right_eq box17503_15_gram45_checked box17503_15_gram46_checked

def box17503_15_gram42 : Tree 11 := .split 3 0x408184a18031 1 10 (90587810997658) box17503_15_gram43 box17503_15_gram44
private theorem box17503_15_gram42_checked : box17503_15_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram42_run box17503_15_gram42_left_eq box17503_15_gram42_right_eq box17503_15_gram43_checked box17503_15_gram44_checked

def box17503_15_gram40 : Tree 11 := .split 2 0x82a5a285 1 8 (81750876334516) box17503_15_gram41 box17503_15_gram42
private theorem box17503_15_gram40_checked : box17503_15_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram40_run box17503_15_gram40_left_eq box17503_15_gram40_right_eq box17503_15_gram41_checked box17503_15_gram42_checked

private def box17503_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram39_right.bind (run row17503Orientation.signs 3 0x51a050a8a081))).map Grid.toRows)
private def box17503_15_gram47_run0 : Option (Grid 11) := box17503_15_gram47_run0Rows.map Grid.ofRows
private theorem box17503_15_gram47_run0_eq : (box17503_15_gram39_right.bind (run row17503Orientation.signs 3 0x51a050a8a081)) = box17503_15_gram47_run0 := by decide +kernel

private theorem box17503_15_gram47_run : box17503_15_gram39_right.bind (run row17503Orientation.signs 3 0x51a050a8a081) = box17503_15_gram47_run0 :=
  box17503_15_gram47_run0_eq

private def box17503_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram47_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram47_left : Option (Grid 11) := box17503_15_gram47_leftRows.map Grid.ofRows
private theorem box17503_15_gram47_left_eq : splitChild? row17503Orientation.signs box17503_15_gram47_run0 0 0 1 8 (81750876334516) false = box17503_15_gram47_left := by decide +kernel

private def box17503_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram47_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram47_right : Option (Grid 11) := box17503_15_gram47_rightRows.map Grid.ofRows
private theorem box17503_15_gram47_right_eq : splitChild? row17503Orientation.signs box17503_15_gram47_run0 0 0 1 8 (81750876334516) true = box17503_15_gram47_right := by decide +kernel

private def box17503_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram47_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_15_gram48_run0 : Option (Grid 11) := box17503_15_gram48_run0Rows.map Grid.ofRows
private theorem box17503_15_gram48_run0_eq : (box17503_15_gram47_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_15_gram48_run0 := by decide +kernel

private theorem box17503_15_gram48_run : box17503_15_gram47_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_15_gram48_run0 :=
  box17503_15_gram48_run0_eq

def box17503_15_gram48 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_15_gram48_checked : box17503_15_gram48.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram48_run (by decide +kernel)

private def box17503_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram47_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram49_run0 : Option (Grid 11) := box17503_15_gram49_run0Rows.map Grid.ofRows
private theorem box17503_15_gram49_run0_eq : (box17503_15_gram47_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram49_run0 := by decide +kernel

private theorem box17503_15_gram49_run : box17503_15_gram47_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram49_run0 :=
  box17503_15_gram49_run0_eq

private def box17503_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram49_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram49_left : Option (Grid 11) := box17503_15_gram49_leftRows.map Grid.ofRows
private theorem box17503_15_gram49_left_eq : splitChild? row17503Orientation.signs box17503_15_gram49_run0 0 0 1 10 (90587810997658) false = box17503_15_gram49_left := by decide +kernel

private def box17503_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram49_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram49_right : Option (Grid 11) := box17503_15_gram49_rightRows.map Grid.ofRows
private theorem box17503_15_gram49_right_eq : splitChild? row17503Orientation.signs box17503_15_gram49_run0 0 0 1 10 (90587810997658) true = box17503_15_gram49_right := by decide +kernel

private def box17503_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram49_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_15_gram50_run0 : Option (Grid 11) := box17503_15_gram50_run0Rows.map Grid.ofRows
private theorem box17503_15_gram50_run0_eq : (box17503_15_gram49_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_15_gram50_run0 := by decide +kernel

private theorem box17503_15_gram50_run : box17503_15_gram49_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_15_gram50_run0 :=
  box17503_15_gram50_run0_eq

def box17503_15_gram50 : Tree 11 := .close 2 0x817387a1
private theorem box17503_15_gram50_checked : box17503_15_gram50.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram50_run (by decide +kernel)

private def box17503_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram49_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a25121a075a851a8918487a384a1a381a041))).map Grid.toRows)
private def box17503_15_gram51_run0 : Option (Grid 11) := box17503_15_gram51_run0Rows.map Grid.ofRows
private theorem box17503_15_gram51_run0_eq : (box17503_15_gram49_right.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a25121a075a851a8918487a384a1a381a041)) = box17503_15_gram51_run0 := by decide +kernel

private def box17503_15_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram51_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a251))).map Grid.toRows)
private def box17503_15_gram51_run8 : Option (Grid 11) := box17503_15_gram51_run8Rows.map Grid.ofRows
private theorem box17503_15_gram51_run8_eq : (box17503_15_gram51_run0.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a251)) = box17503_15_gram51_run8 := by decide +kernel

private def box17503_15_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram51_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a4))).map Grid.toRows)
private def box17503_15_gram51_run16 : Option (Grid 11) := box17503_15_gram51_run16Rows.map Grid.ofRows
private theorem box17503_15_gram51_run16_eq : (box17503_15_gram51_run8.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a4)) = box17503_15_gram51_run16 := by decide +kernel

private def box17503_15_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram51_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a2518731))).map Grid.toRows)
private def box17503_15_gram51_run24 : Option (Grid 11) := box17503_15_gram51_run24Rows.map Grid.ofRows
private theorem box17503_15_gram51_run24_eq : (box17503_15_gram51_run16.bind (run row17503Orientation.signs 8 0x9276728575a192a1a9819781a871a2518731)) = box17503_15_gram51_run24 := by decide +kernel

private def box17503_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram51_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram51_run32 : Option (Grid 11) := box17503_15_gram51_run32Rows.map Grid.ofRows
private theorem box17503_15_gram51_run32_eq : (box17503_15_gram51_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram51_run32 := by decide +kernel

private theorem box17503_15_gram51_run : box17503_15_gram49_right.bind (run row17503Orientation.signs 33 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a25121a075a851a8918487a384a1a381a041) = box17503_15_gram51_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a25121a075a851a8918487a384a1a381a041 box17503_15_gram51_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a251 box17503_15_gram51_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a4 box17503_15_gram51_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276728575a192a1a9819781a871a2518731 box17503_15_gram51_run24_eq (box17503_15_gram51_run32_eq))))

def box17503_15_gram51 : Tree 11 := .close 33 0x9276728575a192a1a9819781a871a251873182a021a0213032105187a087a28591a471837083817387a175a182a1a981a25121a075a851a8918487a384a1a381a041
private theorem box17503_15_gram51_checked : box17503_15_gram51.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram51_run (by decide +kernel)

def box17503_15_gram49 : Tree 11 := .split 1 0xa081 1 10 (90587810997658) box17503_15_gram50 box17503_15_gram51
private theorem box17503_15_gram49_checked : box17503_15_gram49.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram49_run box17503_15_gram49_left_eq box17503_15_gram49_right_eq box17503_15_gram50_checked box17503_15_gram51_checked

def box17503_15_gram47 : Tree 11 := .split 3 0x51a050a8a081 1 8 (81750876334516) box17503_15_gram48 box17503_15_gram49
private theorem box17503_15_gram47_checked : box17503_15_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram47_run box17503_15_gram47_left_eq box17503_15_gram47_right_eq box17503_15_gram48_checked box17503_15_gram49_checked

def box17503_15_gram39 : Tree 11 := .split 1 0xa041 8 10 (-127423732327198) box17503_15_gram40 box17503_15_gram47
private theorem box17503_15_gram39_checked : box17503_15_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram39_run box17503_15_gram39_left_eq box17503_15_gram39_right_eq box17503_15_gram40_checked box17503_15_gram47_checked

def box17503_15_gram35 : Tree 11 := .split 3 0x408184a18731 1 10 (78309170554478) box17503_15_gram36 box17503_15_gram39
private theorem box17503_15_gram35_checked : box17503_15_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram35_run box17503_15_gram35_left_eq box17503_15_gram35_right_eq box17503_15_gram36_checked box17503_15_gram39_checked

def box17503_15_gram33 : Tree 11 := .split 0 0x0 1 8 (57881936604164) box17503_15_gram34 box17503_15_gram35
private theorem box17503_15_gram33_checked : box17503_15_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram33_run box17503_15_gram33_left_eq box17503_15_gram33_right_eq box17503_15_gram34_checked box17503_15_gram35_checked

def box17503_15_gram11 : Tree 11 := .split 0 0x0 8 10 (-151981013213558) box17503_15_gram12 box17503_15_gram33
private theorem box17503_15_gram11_checked : box17503_15_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram11_run box17503_15_gram11_left_eq box17503_15_gram11_right_eq box17503_15_gram12_checked box17503_15_gram33_checked

def box17503_15_gram3 : Tree 11 := .split 1 0x8731 1 10 (53751889668118) box17503_15_gram4 box17503_15_gram11
theorem box17503_15_gram3_checked : box17503_15_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram3_run box17503_15_gram3_left_eq box17503_15_gram3_right_eq box17503_15_gram4_checked box17503_15_gram11_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
