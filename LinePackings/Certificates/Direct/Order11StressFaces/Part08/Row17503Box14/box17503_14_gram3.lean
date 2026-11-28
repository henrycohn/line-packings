module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_14_gram3_run0 : Option (Grid 11) := box17503_14_gram3_run0Rows.map Grid.ofRows
private theorem box17503_14_gram3_run0_eq : (box17503_14_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_14_gram3_run0 := by decide +kernel

private theorem box17503_14_gram3_run : box17503_14_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_14_gram3_run0 :=
  box17503_14_gram3_run0_eq

private def box17503_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram3_run0 0 0 1 10 (52726045636846) false).map Grid.toRows)
private def box17503_14_gram3_left : Option (Grid 11) := box17503_14_gram3_leftRows.map Grid.ofRows
private theorem box17503_14_gram3_left_eq : splitChild? row17503Orientation.signs box17503_14_gram3_run0 0 0 1 10 (52726045636846) false = box17503_14_gram3_left := by decide +kernel

private def box17503_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram3_run0 0 0 1 10 (52726045636846) true).map Grid.toRows)
private def box17503_14_gram3_right : Option (Grid 11) := box17503_14_gram3_rightRows.map Grid.ofRows
private theorem box17503_14_gram3_right_eq : splitChild? row17503Orientation.signs box17503_14_gram3_run0 0 0 1 10 (52726045636846) true = box17503_14_gram3_right := by decide +kernel

private def box17503_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram3_left.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_14_gram4_run0 : Option (Grid 11) := box17503_14_gram4_run0Rows.map Grid.ofRows
private theorem box17503_14_gram4_run0_eq : (box17503_14_gram3_left.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_14_gram4_run0 := by decide +kernel

private theorem box17503_14_gram4_run : box17503_14_gram3_left.bind (run row17503Orientation.signs 1 0x42a1) = box17503_14_gram4_run0 :=
  box17503_14_gram4_run0_eq

private def box17503_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram4_run0 0 0 8 10 (-151352488492470) false).map Grid.toRows)
private def box17503_14_gram4_left : Option (Grid 11) := box17503_14_gram4_leftRows.map Grid.ofRows
private theorem box17503_14_gram4_left_eq : splitChild? row17503Orientation.signs box17503_14_gram4_run0 0 0 8 10 (-151352488492470) false = box17503_14_gram4_left := by decide +kernel

private def box17503_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram4_run0 0 0 8 10 (-151352488492470) true).map Grid.toRows)
private def box17503_14_gram4_right : Option (Grid 11) := box17503_14_gram4_rightRows.map Grid.ofRows
private theorem box17503_14_gram4_right_eq : splitChild? row17503Orientation.signs box17503_14_gram4_run0 0 0 8 10 (-151352488492470) true = box17503_14_gram4_right := by decide +kernel

private def box17503_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram4_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram5_run0 : Option (Grid 11) := box17503_14_gram5_run0Rows.map Grid.ofRows
private theorem box17503_14_gram5_run0_eq : (box17503_14_gram4_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram5_run0 := by decide +kernel

private theorem box17503_14_gram5_run : box17503_14_gram4_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram5_run0 :=
  box17503_14_gram5_run0_eq

private def box17503_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram5_run0 0 0 1 8 (58192453931558) false).map Grid.toRows)
private def box17503_14_gram5_left : Option (Grid 11) := box17503_14_gram5_leftRows.map Grid.ofRows
private theorem box17503_14_gram5_left_eq : splitChild? row17503Orientation.signs box17503_14_gram5_run0 0 0 1 8 (58192453931558) false = box17503_14_gram5_left := by decide +kernel

private def box17503_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram5_run0 0 0 1 8 (58192453931558) true).map Grid.toRows)
private def box17503_14_gram5_right : Option (Grid 11) := box17503_14_gram5_rightRows.map Grid.ofRows
private theorem box17503_14_gram5_right_eq : splitChild? row17503Orientation.signs box17503_14_gram5_run0 0 0 1 8 (58192453931558) true = box17503_14_gram5_right := by decide +kernel

private def box17503_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_14_gram6_run0 : Option (Grid 11) := box17503_14_gram6_run0Rows.map Grid.ofRows
private theorem box17503_14_gram6_run0_eq : (box17503_14_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_14_gram6_run0 := by decide +kernel

private theorem box17503_14_gram6_run : box17503_14_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_14_gram6_run0 :=
  box17503_14_gram6_run0_eq

def box17503_14_gram6 : Tree 11 := .close 2 0x87a18731
private theorem box17503_14_gram6_checked : box17503_14_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram6_run (by decide +kernel)

private def box17503_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram5_right.bind (run row17503Orientation.signs 8 0xa28591a282a19276a28582a172a1a28582a182a5a28597a182404210a98484a140818031))).map Grid.toRows)
private def box17503_14_gram7_run0 : Option (Grid 11) := box17503_14_gram7_run0Rows.map Grid.ofRows
private theorem box17503_14_gram7_run0_eq : (box17503_14_gram5_right.bind (run row17503Orientation.signs 8 0xa28591a282a19276a28582a172a1a28582a182a5a28597a182404210a98484a140818031)) = box17503_14_gram7_run0 := by decide +kernel

private def box17503_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram7_run0.bind (run row17503Orientation.signs 8 0xa28591a282a19276a28582a172a1a28582a182a5))).map Grid.toRows)
private def box17503_14_gram7_run8 : Option (Grid 11) := box17503_14_gram7_run8Rows.map Grid.ofRows
private theorem box17503_14_gram7_run8_eq : (box17503_14_gram7_run0.bind (run row17503Orientation.signs 8 0xa28591a282a19276a28582a172a1a28582a182a5)) = box17503_14_gram7_run8 := by decide +kernel

private def box17503_14_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram7_run8.bind (run row17503Orientation.signs 2 0xa28591a2))).map Grid.toRows)
private def box17503_14_gram7_run16 : Option (Grid 11) := box17503_14_gram7_run16Rows.map Grid.ofRows
private theorem box17503_14_gram7_run16_eq : (box17503_14_gram7_run8.bind (run row17503Orientation.signs 2 0xa28591a2)) = box17503_14_gram7_run16 := by decide +kernel

private theorem box17503_14_gram7_run : box17503_14_gram5_right.bind (run row17503Orientation.signs 18 0xa28591a282a19276a28582a172a1a28582a182a5a28597a182404210a98484a140818031) = box17503_14_gram7_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28591a282a19276a28582a172a1a28582a182a5a28597a182404210a98484a140818031 box17503_14_gram7_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28591a282a19276a28582a172a1a28582a182a5 box17503_14_gram7_run8_eq (box17503_14_gram7_run16_eq))

private def box17503_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram7_run16 0 0 1 10 (28069434922940) false).map Grid.toRows)
private def box17503_14_gram7_left : Option (Grid 11) := box17503_14_gram7_leftRows.map Grid.ofRows
private theorem box17503_14_gram7_left_eq : splitChild? row17503Orientation.signs box17503_14_gram7_run16 0 0 1 10 (28069434922940) false = box17503_14_gram7_left := by decide +kernel

private def box17503_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram7_run16 0 0 1 10 (28069434922940) true).map Grid.toRows)
private def box17503_14_gram7_right : Option (Grid 11) := box17503_14_gram7_rightRows.map Grid.ofRows
private theorem box17503_14_gram7_right_eq : splitChild? row17503Orientation.signs box17503_14_gram7_run16 0 0 1 10 (28069434922940) true = box17503_14_gram7_right := by decide +kernel

private def box17503_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram7_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a98497a184a182a172a1))).map Grid.toRows)
private def box17503_14_gram8_run0 : Option (Grid 11) := box17503_14_gram8_run0Rows.map Grid.ofRows
private theorem box17503_14_gram8_run0_eq : (box17503_14_gram7_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a98497a184a182a172a1)) = box17503_14_gram8_run0 := by decide +kernel

private def box17503_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram8_run0.bind (run row17503Orientation.signs 4 0x2180213082103210))).map Grid.toRows)
private def box17503_14_gram8_run8 : Option (Grid 11) := box17503_14_gram8_run8Rows.map Grid.ofRows
private theorem box17503_14_gram8_run8_eq : (box17503_14_gram8_run0.bind (run row17503Orientation.signs 4 0x2180213082103210)) = box17503_14_gram8_run8 := by decide +kernel

private theorem box17503_14_gram8_run : box17503_14_gram7_left.bind (run row17503Orientation.signs 12 0x218021308210321021a99276a285a98497a184a182a172a1) = box17503_14_gram8_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x218021308210321021a99276a285a98497a184a182a172a1 box17503_14_gram8_run0_eq (box17503_14_gram8_run8_eq)

def box17503_14_gram8 : Tree 11 := .close 12 0x218021308210321021a99276a285a98497a184a182a172a1
private theorem box17503_14_gram8_checked : box17503_14_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram8_run (by decide +kernel)

private def box17503_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram7_right.bind (run row17503Orientation.signs 8 0x91a491a2a921218021308210321021a9927682a5a98491a297a184a172a1))).map Grid.toRows)
private def box17503_14_gram9_run0 : Option (Grid 11) := box17503_14_gram9_run0Rows.map Grid.ofRows
private theorem box17503_14_gram9_run0_eq : (box17503_14_gram7_right.bind (run row17503Orientation.signs 8 0x91a491a2a921218021308210321021a9927682a5a98491a297a184a172a1)) = box17503_14_gram9_run0 := by decide +kernel

private def box17503_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram9_run0.bind (run row17503Orientation.signs 7 0x91a491a2a9212180213082103210))).map Grid.toRows)
private def box17503_14_gram9_run8 : Option (Grid 11) := box17503_14_gram9_run8Rows.map Grid.ofRows
private theorem box17503_14_gram9_run8_eq : (box17503_14_gram9_run0.bind (run row17503Orientation.signs 7 0x91a491a2a9212180213082103210)) = box17503_14_gram9_run8 := by decide +kernel

private theorem box17503_14_gram9_run : box17503_14_gram7_right.bind (run row17503Orientation.signs 15 0x91a491a2a921218021308210321021a9927682a5a98491a297a184a172a1) = box17503_14_gram9_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a491a2a921218021308210321021a9927682a5a98491a297a184a172a1 box17503_14_gram9_run0_eq (box17503_14_gram9_run8_eq)

def box17503_14_gram9 : Tree 11 := .close 15 0x91a491a2a921218021308210321021a9927682a5a98491a297a184a172a1
private theorem box17503_14_gram9_checked : box17503_14_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram9_run (by decide +kernel)

def box17503_14_gram7 : Tree 11 := .split 18 0xa28591a282a19276a28582a172a1a28582a182a5a28597a182404210a98484a140818031 1 10 (28069434922940) box17503_14_gram8 box17503_14_gram9
private theorem box17503_14_gram7_checked : box17503_14_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram7_run box17503_14_gram7_left_eq box17503_14_gram7_right_eq box17503_14_gram8_checked box17503_14_gram9_checked

def box17503_14_gram5 : Tree 11 := .split 1 0x84a1 1 8 (58192453931558) box17503_14_gram6 box17503_14_gram7
private theorem box17503_14_gram5_checked : box17503_14_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram5_run box17503_14_gram5_left_eq box17503_14_gram5_right_eq box17503_14_gram6_checked box17503_14_gram7_checked

private def box17503_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_14_gram10_run0 : Option (Grid 11) := box17503_14_gram10_run0Rows.map Grid.ofRows
private theorem box17503_14_gram10_run0_eq : (box17503_14_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_14_gram10_run0 := by decide +kernel

private theorem box17503_14_gram10_run : box17503_14_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_14_gram10_run0 :=
  box17503_14_gram10_run0_eq

def box17503_14_gram10 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_14_gram10_checked : box17503_14_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram10_run (by decide +kernel)

def box17503_14_gram4 : Tree 11 := .split 1 0x42a1 8 10 (-151352488492470) box17503_14_gram5 box17503_14_gram10
private theorem box17503_14_gram4_checked : box17503_14_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram4_run box17503_14_gram4_left_eq box17503_14_gram4_right_eq box17503_14_gram5_checked box17503_14_gram10_checked

private theorem box17503_14_gram11_run : box17503_14_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram3_right

private def box17503_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram3_right 0 0 8 10 (-151352488492470) false).map Grid.toRows)
private def box17503_14_gram11_left : Option (Grid 11) := box17503_14_gram11_leftRows.map Grid.ofRows
private theorem box17503_14_gram11_left_eq : splitChild? row17503Orientation.signs box17503_14_gram3_right 0 0 8 10 (-151352488492470) false = box17503_14_gram11_left := by decide +kernel

private def box17503_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram3_right 0 0 8 10 (-151352488492470) true).map Grid.toRows)
private def box17503_14_gram11_right : Option (Grid 11) := box17503_14_gram11_rightRows.map Grid.ofRows
private theorem box17503_14_gram11_right_eq : splitChild? row17503Orientation.signs box17503_14_gram3_right 0 0 8 10 (-151352488492470) true = box17503_14_gram11_right := by decide +kernel

private def box17503_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram11_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_14_gram12_run0 : Option (Grid 11) := box17503_14_gram12_run0Rows.map Grid.ofRows
private theorem box17503_14_gram12_run0_eq : (box17503_14_gram11_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285)) = box17503_14_gram12_run0 := by decide +kernel

private theorem box17503_14_gram12_run : box17503_14_gram11_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285) = box17503_14_gram12_run0 :=
  box17503_14_gram12_run0_eq

private def box17503_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram12_run0 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram12_left : Option (Grid 11) := box17503_14_gram12_leftRows.map Grid.ofRows
private theorem box17503_14_gram12_left_eq : splitChild? row17503Orientation.signs box17503_14_gram12_run0 0 0 1 8 (56924552795319) false = box17503_14_gram12_left := by decide +kernel

private def box17503_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram12_run0 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram12_right : Option (Grid 11) := box17503_14_gram12_rightRows.map Grid.ofRows
private theorem box17503_14_gram12_right_eq : splitChild? row17503Orientation.signs box17503_14_gram12_run0 0 0 1 8 (56924552795319) true = box17503_14_gram12_right := by decide +kernel

private def box17503_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram12_left.bind (run row17503Orientation.signs 8 0xa081a0414081867184a1708187312180))).map Grid.toRows)
private def box17503_14_gram13_run0 : Option (Grid 11) := box17503_14_gram13_run0Rows.map Grid.ofRows
private theorem box17503_14_gram13_run0_eq : (box17503_14_gram12_left.bind (run row17503Orientation.signs 8 0xa081a0414081867184a1708187312180)) = box17503_14_gram13_run0 := by decide +kernel

private theorem box17503_14_gram13_run : box17503_14_gram12_left.bind (run row17503Orientation.signs 8 0xa081a0414081867184a1708187312180) = box17503_14_gram13_run0 :=
  box17503_14_gram13_run0_eq

private def box17503_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram13_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
private def box17503_14_gram13_left : Option (Grid 11) := box17503_14_gram13_leftRows.map Grid.ofRows
private theorem box17503_14_gram13_left_eq : splitChild? row17503Orientation.signs box17503_14_gram13_run0 0 0 1 10 (77382656350752) false = box17503_14_gram13_left := by decide +kernel

private def box17503_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram13_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
private def box17503_14_gram13_right : Option (Grid 11) := box17503_14_gram13_rightRows.map Grid.ofRows
private theorem box17503_14_gram13_right_eq : splitChild? row17503Orientation.signs box17503_14_gram13_run0 0 0 1 10 (77382656350752) true = box17503_14_gram13_right := by decide +kernel

private def box17503_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram13_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_14_gram14_run0 : Option (Grid 11) := box17503_14_gram14_run0Rows.map Grid.ofRows
private theorem box17503_14_gram14_run0_eq : (box17503_14_gram13_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_14_gram14_run0 := by decide +kernel

private theorem box17503_14_gram14_run : box17503_14_gram13_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_14_gram14_run0 :=
  box17503_14_gram14_run0_eq

def box17503_14_gram14 : Tree 11 := .close 1 0x87a1
private theorem box17503_14_gram14_checked : box17503_14_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram14_run (by decide +kernel)

private def box17503_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram13_right.bind (run row17503Orientation.signs 3 0x42a04210a041))).map Grid.toRows)
private def box17503_14_gram15_run0 : Option (Grid 11) := box17503_14_gram15_run0Rows.map Grid.ofRows
private theorem box17503_14_gram15_run0_eq : (box17503_14_gram13_right.bind (run row17503Orientation.signs 3 0x42a04210a041)) = box17503_14_gram15_run0 := by decide +kernel

private theorem box17503_14_gram15_run : box17503_14_gram13_right.bind (run row17503Orientation.signs 3 0x42a04210a041) = box17503_14_gram15_run0 :=
  box17503_14_gram15_run0_eq

private def box17503_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram15_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram15_left : Option (Grid 11) := box17503_14_gram15_leftRows.map Grid.ofRows
private theorem box17503_14_gram15_left_eq : splitChild? row17503Orientation.signs box17503_14_gram15_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram15_left := by decide +kernel

private def box17503_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram15_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram15_right : Option (Grid 11) := box17503_14_gram15_rightRows.map Grid.ofRows
private theorem box17503_14_gram15_right_eq : splitChild? row17503Orientation.signs box17503_14_gram15_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram15_right := by decide +kernel

private def box17503_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram15_left.bind (run row17503Orientation.signs 8 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184608471838173807387a14281408184a0))).map Grid.toRows)
private def box17503_14_gram16_run0 : Option (Grid 11) := box17503_14_gram16_run0Rows.map Grid.ofRows
private theorem box17503_14_gram16_run0_eq : (box17503_14_gram15_left.bind (run row17503Orientation.signs 8 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184608471838173807387a14281408184a0)) = box17503_14_gram16_run0 := by decide +kernel

private def box17503_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram16_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184))).map Grid.toRows)
private def box17503_14_gram16_run8 : Option (Grid 11) := box17503_14_gram16_run8Rows.map Grid.ofRows
private theorem box17503_14_gram16_run8_eq : (box17503_14_gram16_run0.bind (run row17503Orientation.signs 8 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184)) = box17503_14_gram16_run8 := by decide +kernel

private def box17503_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram16_run8.bind (run row17503Orientation.signs 7 0x2176619491a2648282a1a2817281))).map Grid.toRows)
private def box17503_14_gram16_run16 : Option (Grid 11) := box17503_14_gram16_run16Rows.map Grid.ofRows
private theorem box17503_14_gram16_run16_eq : (box17503_14_gram16_run8.bind (run row17503Orientation.signs 7 0x2176619491a2648282a1a2817281)) = box17503_14_gram16_run16 := by decide +kernel

private theorem box17503_14_gram16_run : box17503_14_gram15_left.bind (run row17503Orientation.signs 23 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184608471838173807387a14281408184a0) = box17503_14_gram16_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184608471838173807387a14281408184a0 box17503_14_gram16_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184 box17503_14_gram16_run8_eq (box17503_14_gram16_run16_eq))

def box17503_14_gram16 : Tree 11 := .close 23 0x2176619491a2648282a1a28172818671a2414280218082406420a9849184608471838173807387a14281408184a0
private theorem box17503_14_gram16_checked : box17503_14_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram16_run (by decide +kernel)

private def box17503_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram15_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_14_gram17_run0 : Option (Grid 11) := box17503_14_gram17_run0Rows.map Grid.ofRows
private theorem box17503_14_gram17_run0_eq : (box17503_14_gram15_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_14_gram17_run0 := by decide +kernel

private theorem box17503_14_gram17_run : box17503_14_gram15_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_14_gram17_run0 :=
  box17503_14_gram17_run0_eq

def box17503_14_gram17 : Tree 11 := .close 1 0x87a1
private theorem box17503_14_gram17_checked : box17503_14_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram17_run (by decide +kernel)

def box17503_14_gram15 : Tree 11 := .split 3 0x42a04210a041 8 10 (-176009099206376) box17503_14_gram16 box17503_14_gram17
private theorem box17503_14_gram15_checked : box17503_14_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram15_run box17503_14_gram15_left_eq box17503_14_gram15_right_eq box17503_14_gram16_checked box17503_14_gram17_checked

def box17503_14_gram13 : Tree 11 := .split 8 0xa081a0414081867184a1708187312180 1 10 (77382656350752) box17503_14_gram14 box17503_14_gram15
private theorem box17503_14_gram13_checked : box17503_14_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram13_run box17503_14_gram13_left_eq box17503_14_gram13_right_eq box17503_14_gram14_checked box17503_14_gram15_checked

private def box17503_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram12_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_14_gram18_run0 : Option (Grid 11) := box17503_14_gram18_run0Rows.map Grid.ofRows
private theorem box17503_14_gram18_run0_eq : (box17503_14_gram12_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_14_gram18_run0 := by decide +kernel

private theorem box17503_14_gram18_run : box17503_14_gram12_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_14_gram18_run0 :=
  box17503_14_gram18_run0_eq

private def box17503_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram18_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
private def box17503_14_gram18_left : Option (Grid 11) := box17503_14_gram18_leftRows.map Grid.ofRows
private theorem box17503_14_gram18_left_eq : splitChild? row17503Orientation.signs box17503_14_gram18_run0 0 0 1 10 (77382656350752) false = box17503_14_gram18_left := by decide +kernel

private def box17503_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram18_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
private def box17503_14_gram18_right : Option (Grid 11) := box17503_14_gram18_rightRows.map Grid.ofRows
private theorem box17503_14_gram18_right_eq : splitChild? row17503Orientation.signs box17503_14_gram18_run0 0 0 1 10 (77382656350752) true = box17503_14_gram18_right := by decide +kernel

private def box17503_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram18_left.bind (run row17503Orientation.signs 2 0xa0419041))).map Grid.toRows)
private def box17503_14_gram19_run0 : Option (Grid 11) := box17503_14_gram19_run0Rows.map Grid.ofRows
private theorem box17503_14_gram19_run0_eq : (box17503_14_gram18_left.bind (run row17503Orientation.signs 2 0xa0419041)) = box17503_14_gram19_run0 := by decide +kernel

private theorem box17503_14_gram19_run : box17503_14_gram18_left.bind (run row17503Orientation.signs 2 0xa0419041) = box17503_14_gram19_run0 :=
  box17503_14_gram19_run0_eq

private def box17503_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram19_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram19_left : Option (Grid 11) := box17503_14_gram19_leftRows.map Grid.ofRows
private theorem box17503_14_gram19_left_eq : splitChild? row17503Orientation.signs box17503_14_gram19_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram19_left := by decide +kernel

private def box17503_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram19_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram19_right : Option (Grid 11) := box17503_14_gram19_rightRows.map Grid.ofRows
private theorem box17503_14_gram19_right_eq : splitChild? row17503Orientation.signs box17503_14_gram19_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram19_right := by decide +kernel

private theorem box17503_14_gram20_run : box17503_14_gram19_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram19_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram19_left

private def box17503_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram19_left 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram20_left : Option (Grid 11) := box17503_14_gram20_leftRows.map Grid.ofRows
private theorem box17503_14_gram20_left_eq : splitChild? row17503Orientation.signs box17503_14_gram19_left 0 0 1 8 (80881412316146) false = box17503_14_gram20_left := by decide +kernel

private def box17503_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram19_left 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram20_right : Option (Grid 11) := box17503_14_gram20_rightRows.map Grid.ofRows
private theorem box17503_14_gram20_right_eq : splitChild? row17503Orientation.signs box17503_14_gram19_left 0 0 1 8 (80881412316146) true = box17503_14_gram20_right := by decide +kernel

private def box17503_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram20_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a241428021804210a9849184718387a184a1408180312180))).map Grid.toRows)
private def box17503_14_gram21_run0 : Option (Grid 11) := box17503_14_gram21_run0Rows.map Grid.ofRows
private theorem box17503_14_gram21_run0_eq : (box17503_14_gram20_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a241428021804210a9849184718387a184a1408180312180)) = box17503_14_gram21_run0 := by decide +kernel

private def box17503_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram21_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a241428021804210))).map Grid.toRows)
private def box17503_14_gram21_run8 : Option (Grid 11) := box17503_14_gram21_run8Rows.map Grid.ofRows
private theorem box17503_14_gram21_run8_eq : (box17503_14_gram21_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a241428021804210)) = box17503_14_gram21_run8 := by decide +kernel

private def box17503_14_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram21_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_14_gram21_run16 : Option (Grid 11) := box17503_14_gram21_run16Rows.map Grid.ofRows
private theorem box17503_14_gram21_run16_eq : (box17503_14_gram21_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_14_gram21_run16 := by decide +kernel

private theorem box17503_14_gram21_run : box17503_14_gram20_left.bind (run row17503Orientation.signs 17 0x927697a192a1a2817281a241428021804210a9849184718387a184a1408180312180) = box17503_14_gram21_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a1a2817281a241428021804210a9849184718387a184a1408180312180 box17503_14_gram21_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a2817281a241428021804210 box17503_14_gram21_run8_eq (box17503_14_gram21_run16_eq))

def box17503_14_gram21 : Tree 11 := .close 17 0x927697a192a1a2817281a241428021804210a9849184718387a184a1408180312180
private theorem box17503_14_gram21_checked : box17503_14_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram21_run (by decide +kernel)

private def box17503_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram20_right.bind (run row17503Orientation.signs 8 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a98021809184908487a184a1a08140818031))).map Grid.toRows)
private def box17503_14_gram22_run0 : Option (Grid 11) := box17503_14_gram22_run0Rows.map Grid.ofRows
private theorem box17503_14_gram22_run0_eq : (box17503_14_gram20_right.bind (run row17503Orientation.signs 8 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a98021809184908487a184a1a08140818031)) = box17503_14_gram22_run0 := by decide +kernel

private def box17503_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram22_run0.bind (run row17503Orientation.signs 8 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a980))).map Grid.toRows)
private def box17503_14_gram22_run8 : Option (Grid 11) := box17503_14_gram22_run8Rows.map Grid.ofRows
private theorem box17503_14_gram22_run8_eq : (box17503_14_gram22_run0.bind (run row17503Orientation.signs 8 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a980)) = box17503_14_gram22_run8 := by decide +kernel

private def box17503_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram22_run8.bind (run row17503Orientation.signs 8 0x21877296927682a5a28597a192a17281a2718271a2418721a98042802180))).map Grid.toRows)
private def box17503_14_gram22_run16 : Option (Grid 11) := box17503_14_gram22_run16Rows.map Grid.ofRows
private theorem box17503_14_gram22_run16_eq : (box17503_14_gram22_run8.bind (run row17503Orientation.signs 8 0x21877296927682a5a28597a192a17281a2718271a2418721a98042802180)) = box17503_14_gram22_run16 := by decide +kernel

private def box17503_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram22_run16.bind (run row17503Orientation.signs 7 0x21877296927682a5a28597a192a1))).map Grid.toRows)
private def box17503_14_gram22_run24 : Option (Grid 11) := box17503_14_gram22_run24Rows.map Grid.ofRows
private theorem box17503_14_gram22_run24_eq : (box17503_14_gram22_run16.bind (run row17503Orientation.signs 7 0x21877296927682a5a28597a192a1)) = box17503_14_gram22_run24 := by decide +kernel

private theorem box17503_14_gram22_run : box17503_14_gram20_right.bind (run row17503Orientation.signs 31 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a98021809184908487a184a1a08140818031) = box17503_14_gram22_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a98021809184908487a184a1a08140818031 box17503_14_gram22_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a980 box17503_14_gram22_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21877296927682a5a28597a192a17281a2718271a2418721a98042802180 box17503_14_gram22_run16_eq (box17503_14_gram22_run24_eq)))

def box17503_14_gram22 : Tree 11 := .close 31 0x21877296927682a5a28597a192a17281a2718271a2418721a9804280218082404210729697a192a142a190a1a98021809184908487a184a1a08140818031
private theorem box17503_14_gram22_checked : box17503_14_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram22_run (by decide +kernel)

def box17503_14_gram20 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram21 box17503_14_gram22
private theorem box17503_14_gram20_checked : box17503_14_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram20_run box17503_14_gram20_left_eq box17503_14_gram20_right_eq box17503_14_gram21_checked box17503_14_gram22_checked

private def box17503_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram19_right.bind (run row17503Orientation.signs 8 0x108380a2a08282a1218082a5a28582a121802130321021a551875183a073803175a870a8a387817387a1a081))).map Grid.toRows)
private def box17503_14_gram23_run0 : Option (Grid 11) := box17503_14_gram23_run0Rows.map Grid.ofRows
private theorem box17503_14_gram23_run0_eq : (box17503_14_gram19_right.bind (run row17503Orientation.signs 8 0x108380a2a08282a1218082a5a28582a121802130321021a551875183a073803175a870a8a387817387a1a081)) = box17503_14_gram23_run0 := by decide +kernel

private def box17503_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram23_run0.bind (run row17503Orientation.signs 8 0x108380a2a08282a1218082a5a28582a121802130321021a551875183))).map Grid.toRows)
private def box17503_14_gram23_run8 : Option (Grid 11) := box17503_14_gram23_run8Rows.map Grid.ofRows
private theorem box17503_14_gram23_run8_eq : (box17503_14_gram23_run0.bind (run row17503Orientation.signs 8 0x108380a2a08282a1218082a5a28582a121802130321021a551875183)) = box17503_14_gram23_run8 := by decide +kernel

private def box17503_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram23_run8.bind (run row17503Orientation.signs 6 0x108380a2a08282a1218082a5))).map Grid.toRows)
private def box17503_14_gram23_run16 : Option (Grid 11) := box17503_14_gram23_run16Rows.map Grid.ofRows
private theorem box17503_14_gram23_run16_eq : (box17503_14_gram23_run8.bind (run row17503Orientation.signs 6 0x108380a2a08282a1218082a5)) = box17503_14_gram23_run16 := by decide +kernel

private theorem box17503_14_gram23_run : box17503_14_gram19_right.bind (run row17503Orientation.signs 22 0x108380a2a08282a1218082a5a28582a121802130321021a551875183a073803175a870a8a387817387a1a081) = box17503_14_gram23_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x108380a2a08282a1218082a5a28582a121802130321021a551875183a073803175a870a8a387817387a1a081 box17503_14_gram23_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x108380a2a08282a1218082a5a28582a121802130321021a551875183 box17503_14_gram23_run8_eq (box17503_14_gram23_run16_eq))

def box17503_14_gram23 : Tree 11 := .close 22 0x108380a2a08282a1218082a5a28582a121802130321021a551875183a073803175a870a8a387817387a1a081
private theorem box17503_14_gram23_checked : box17503_14_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram23_run (by decide +kernel)

def box17503_14_gram19 : Tree 11 := .split 2 0xa0419041 8 10 (-176009099206376) box17503_14_gram20 box17503_14_gram23
private theorem box17503_14_gram19_checked : box17503_14_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram19_run box17503_14_gram19_left_eq box17503_14_gram19_right_eq box17503_14_gram20_checked box17503_14_gram23_checked

private def box17503_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram18_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram24_run0 : Option (Grid 11) := box17503_14_gram24_run0Rows.map Grid.ofRows
private theorem box17503_14_gram24_run0_eq : (box17503_14_gram18_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram24_run0 := by decide +kernel

private theorem box17503_14_gram24_run : box17503_14_gram18_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram24_run0 :=
  box17503_14_gram24_run0_eq

private def box17503_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram24_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram24_left : Option (Grid 11) := box17503_14_gram24_leftRows.map Grid.ofRows
private theorem box17503_14_gram24_left_eq : splitChild? row17503Orientation.signs box17503_14_gram24_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram24_left := by decide +kernel

private def box17503_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram24_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram24_right : Option (Grid 11) := box17503_14_gram24_rightRows.map Grid.ofRows
private theorem box17503_14_gram24_right_eq : splitChild? row17503Orientation.signs box17503_14_gram24_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram24_right := by decide +kernel

private def box17503_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram24_left.bind (run row17503Orientation.signs 2 0xa98484a0))).map Grid.toRows)
private def box17503_14_gram25_run0 : Option (Grid 11) := box17503_14_gram25_run0Rows.map Grid.ofRows
private theorem box17503_14_gram25_run0_eq : (box17503_14_gram24_left.bind (run row17503Orientation.signs 2 0xa98484a0)) = box17503_14_gram25_run0 := by decide +kernel

private theorem box17503_14_gram25_run : box17503_14_gram24_left.bind (run row17503Orientation.signs 2 0xa98484a0) = box17503_14_gram25_run0 :=
  box17503_14_gram25_run0_eq

private def box17503_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram25_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram25_left : Option (Grid 11) := box17503_14_gram25_leftRows.map Grid.ofRows
private theorem box17503_14_gram25_left_eq : splitChild? row17503Orientation.signs box17503_14_gram25_run0 0 0 1 8 (80881412316146) false = box17503_14_gram25_left := by decide +kernel

private def box17503_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram25_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram25_right : Option (Grid 11) := box17503_14_gram25_rightRows.map Grid.ofRows
private theorem box17503_14_gram25_right_eq : splitChild? row17503Orientation.signs box17503_14_gram25_run0 0 0 1 8 (80881412316146) true = box17503_14_gram25_right := by decide +kernel

private def box17503_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram25_left.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a042802180421087a1a081408180312180))).map Grid.toRows)
private def box17503_14_gram26_run0 : Option (Grid 11) := box17503_14_gram26_run0Rows.map Grid.ofRows
private theorem box17503_14_gram26_run0_eq : (box17503_14_gram25_left.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a042802180421087a1a081408180312180)) = box17503_14_gram26_run0 := by decide +kernel

private def box17503_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram26_run0.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a0))).map Grid.toRows)
private def box17503_14_gram26_run8 : Option (Grid 11) := box17503_14_gram26_run8Rows.map Grid.ofRows
private theorem box17503_14_gram26_run8_eq : (box17503_14_gram26_run0.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a0)) = box17503_14_gram26_run8 := by decide +kernel

private def box17503_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram26_run8.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a984))).map Grid.toRows)
private def box17503_14_gram26_run16 : Option (Grid 11) := box17503_14_gram26_run16Rows.map Grid.ofRows
private theorem box17503_14_gram26_run16_eq : (box17503_14_gram26_run8.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a984)) = box17503_14_gram26_run16 := by decide +kernel

private def box17503_14_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram26_run16.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281))).map Grid.toRows)
private def box17503_14_gram26_run24 : Option (Grid 11) := box17503_14_gram26_run24Rows.map Grid.ofRows
private theorem box17503_14_gram26_run24_eq : (box17503_14_gram26_run16.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281)) = box17503_14_gram26_run24 := by decide +kernel

private def box17503_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram26_run24.bind (run row17503Orientation.signs 7 0x42767281428021806420729682a5))).map Grid.toRows)
private def box17503_14_gram26_run32 : Option (Grid 11) := box17503_14_gram26_run32Rows.map Grid.ofRows
private theorem box17503_14_gram26_run32_eq : (box17503_14_gram26_run24.bind (run row17503Orientation.signs 7 0x42767281428021806420729682a5)) = box17503_14_gram26_run32 := by decide +kernel

private theorem box17503_14_gram26_run : box17503_14_gram25_left.bind (run row17503Orientation.signs 39 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a042802180421087a1a081408180312180) = box17503_14_gram26_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a042802180421087a1a081408180312180 box17503_14_gram26_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a0 box17503_14_gram26_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a984 box17503_14_gram26_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281 box17503_14_gram26_run24_eq (box17503_14_gram26_run32_eq))))

def box17503_14_gram26 : Tree 11 := .close 39 0x42767281428021806420729682a5a28592a46084869292a182a142a1a281a98042802180824064a982a5a285a98491849084825474a142a17481904184a042802180421087a1a081408180312180
private theorem box17503_14_gram26_checked : box17503_14_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram26_run (by decide +kernel)

private def box17503_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram25_right.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481a041904184a0218091a8a08140818031))).map Grid.toRows)
private def box17503_14_gram27_run0 : Option (Grid 11) := box17503_14_gram27_run0Rows.map Grid.ofRows
private theorem box17503_14_gram27_run0_eq : (box17503_14_gram25_right.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481a041904184a0218091a8a08140818031)) = box17503_14_gram27_run0 := by decide +kernel

private def box17503_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram27_run0.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481))).map Grid.toRows)
private def box17503_14_gram27_run8 : Option (Grid 11) := box17503_14_gram27_run8Rows.map Grid.ofRows
private theorem box17503_14_gram27_run8_eq : (box17503_14_gram27_run0.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481)) = box17503_14_gram27_run8 := by decide +kernel

private def box17503_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram27_run8.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254))).map Grid.toRows)
private def box17503_14_gram27_run16 : Option (Grid 11) := box17503_14_gram27_run16Rows.map Grid.ofRows
private theorem box17503_14_gram27_run16_eq : (box17503_14_gram27_run8.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254)) = box17503_14_gram27_run16 := by decide +kernel

private def box17503_14_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram27_run16.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a285))).map Grid.toRows)
private def box17503_14_gram27_run24 : Option (Grid 11) := box17503_14_gram27_run24Rows.map Grid.ofRows
private theorem box17503_14_gram27_run24_eq : (box17503_14_gram27_run16.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a285)) = box17503_14_gram27_run24 := by decide +kernel

private def box17503_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram27_run24.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a285))).map Grid.toRows)
private def box17503_14_gram27_run32 : Option (Grid 11) := box17503_14_gram27_run32Rows.map Grid.ofRows
private theorem box17503_14_gram27_run32_eq : (box17503_14_gram27_run24.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a285)) = box17503_14_gram27_run32 := by decide +kernel

private def box17503_14_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram27_run32.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285))).map Grid.toRows)
private def box17503_14_gram27_run40 : Option (Grid 11) := box17503_14_gram27_run40Rows.map Grid.ofRows
private theorem box17503_14_gram27_run40_eq : (box17503_14_gram27_run32.bind (run row17503Orientation.signs 8 0x9862864292a1428021808240427682a5a285)) = box17503_14_gram27_run40 := by decide +kernel

private def box17503_14_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram27_run40.bind (run row17503Orientation.signs 1 0x9862))).map Grid.toRows)
private def box17503_14_gram27_run48 : Option (Grid 11) := box17503_14_gram27_run48Rows.map Grid.ofRows
private theorem box17503_14_gram27_run48_eq : (box17503_14_gram27_run40.bind (run row17503Orientation.signs 1 0x9862)) = box17503_14_gram27_run48 := by decide +kernel

private theorem box17503_14_gram27_run : box17503_14_gram25_right.bind (run row17503Orientation.signs 49 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481a041904184a0218091a8a08140818031) = box17503_14_gram27_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481a041904184a0218091a8a08140818031 box17503_14_gram27_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481 box17503_14_gram27_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254 box17503_14_gram27_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a285 box17503_14_gram27_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a285 box17503_14_gram27_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x9862864292a1428021808240427682a5a285 box17503_14_gram27_run40_eq (box17503_14_gram27_run48_eq))))))

def box17503_14_gram27 : Tree 11 := .close 49 0x9862864292a1428021808240427682a5a285869292a172a12180824072964276a28592a172a182a0218064a9729682a5a28592a48254a980428082a5a28590848254908184a042804210918474a190a17481a041904184a0218091a8a08140818031
private theorem box17503_14_gram27_checked : box17503_14_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram27_run (by decide +kernel)

def box17503_14_gram25 : Tree 11 := .split 2 0xa98484a0 1 8 (80881412316146) box17503_14_gram26 box17503_14_gram27
private theorem box17503_14_gram25_checked : box17503_14_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram25_run box17503_14_gram25_left_eq box17503_14_gram25_right_eq box17503_14_gram26_checked box17503_14_gram27_checked

private theorem box17503_14_gram28_run : box17503_14_gram24_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram24_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram24_right

private def box17503_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram24_right 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram28_left : Option (Grid 11) := box17503_14_gram28_leftRows.map Grid.ofRows
private theorem box17503_14_gram28_left_eq : splitChild? row17503Orientation.signs box17503_14_gram24_right 0 0 1 8 (80881412316146) false = box17503_14_gram28_left := by decide +kernel

private def box17503_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram24_right 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram28_right : Option (Grid 11) := box17503_14_gram28_rightRows.map Grid.ofRows
private theorem box17503_14_gram28_right_eq : splitChild? row17503Orientation.signs box17503_14_gram24_right 0 0 1 8 (80881412316146) true = box17503_14_gram28_right := by decide +kernel

private def box17503_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram28_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a182a5a28582a1a08180312180))).map Grid.toRows)
private def box17503_14_gram29_run0 : Option (Grid 11) := box17503_14_gram29_run0Rows.map Grid.ofRows
private theorem box17503_14_gram29_run0_eq : (box17503_14_gram28_left.bind (run row17503Orientation.signs 8 0x108380a2a08282a182a5a28582a1a08180312180)) = box17503_14_gram29_run0 := by decide +kernel

private def box17503_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram29_run0.bind (run row17503Orientation.signs 2 0x108380a2))).map Grid.toRows)
private def box17503_14_gram29_run8 : Option (Grid 11) := box17503_14_gram29_run8Rows.map Grid.ofRows
private theorem box17503_14_gram29_run8_eq : (box17503_14_gram29_run0.bind (run row17503Orientation.signs 2 0x108380a2)) = box17503_14_gram29_run8 := by decide +kernel

private theorem box17503_14_gram29_run : box17503_14_gram28_left.bind (run row17503Orientation.signs 10 0x108380a2a08282a182a5a28582a1a08180312180) = box17503_14_gram29_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x108380a2a08282a182a5a28582a1a08180312180 box17503_14_gram29_run0_eq (box17503_14_gram29_run8_eq)

def box17503_14_gram29 : Tree 11 := .close 10 0x108380a2a08282a182a5a28582a1a08180312180
private theorem box17503_14_gram29_checked : box17503_14_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram29_run (by decide +kernel)

private def box17503_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram28_right.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a02180a08140818031))).map Grid.toRows)
private def box17503_14_gram30_run0 : Option (Grid 11) := box17503_14_gram30_run0Rows.map Grid.ofRows
private theorem box17503_14_gram30_run0_eq : (box17503_14_gram28_right.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a02180a08140818031)) = box17503_14_gram30_run0 := by decide +kernel

private def box17503_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram30_run0.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a98042804210))).map Grid.toRows)
private def box17503_14_gram30_run8 : Option (Grid 11) := box17503_14_gram30_run8Rows.map Grid.ofRows
private theorem box17503_14_gram30_run8_eq : (box17503_14_gram30_run0.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a98042804210)) = box17503_14_gram30_run8 := by decide +kernel

private def box17503_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram30_run8.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1))).map Grid.toRows)
private def box17503_14_gram30_run16 : Option (Grid 11) := box17503_14_gram30_run16Rows.map Grid.ofRows
private theorem box17503_14_gram30_run16_eq : (box17503_14_gram30_run8.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1)) = box17503_14_gram30_run16 := by decide +kernel

private def box17503_14_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram30_run16.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a082))).map Grid.toRows)
private def box17503_14_gram30_run24 : Option (Grid 11) := box17503_14_gram30_run24Rows.map Grid.ofRows
private theorem box17503_14_gram30_run24_eq : (box17503_14_gram30_run16.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a082)) = box17503_14_gram30_run24 := by decide +kernel

private def box17503_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram30_run24.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a0))).map Grid.toRows)
private def box17503_14_gram30_run32 : Option (Grid 11) := box17503_14_gram30_run32Rows.map Grid.ofRows
private theorem box17503_14_gram30_run32_eq : (box17503_14_gram30_run24.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a172a142a182a0)) = box17503_14_gram30_run32 := by decide +kernel

private def box17503_14_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram30_run32.bind (run row17503Orientation.signs 3 0x429692766485))).map Grid.toRows)
private def box17503_14_gram30_run40 : Option (Grid 11) := box17503_14_gram30_run40Rows.map Grid.ofRows
private theorem box17503_14_gram30_run40_eq : (box17503_14_gram30_run32.bind (run row17503Orientation.signs 3 0x429692766485)) = box17503_14_gram30_run40 := by decide +kernel

private theorem box17503_14_gram30_run : box17503_14_gram28_right.bind (run row17503Orientation.signs 43 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a02180a08140818031) = box17503_14_gram30_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a02180a08140818031 box17503_14_gram30_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a98042804210 box17503_14_gram30_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1 box17503_14_gram30_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a082 box17503_14_gram30_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x42969276648554a286926592958292a172a142a182a0 box17503_14_gram30_run32_eq (box17503_14_gram30_run40_eq)))))

def box17503_14_gram30 : Tree 11 := .close 43 0x42969276648554a286926592958292a172a142a182a021a084909276a28590a491a290a2a08292a172a182a04280218082a5a28582a1a281218082a5a2858254a9804280421091849084904184a02180a08140818031
private theorem box17503_14_gram30_checked : box17503_14_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram30_run (by decide +kernel)

def box17503_14_gram28 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram29 box17503_14_gram30
private theorem box17503_14_gram28_checked : box17503_14_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram28_run box17503_14_gram28_left_eq box17503_14_gram28_right_eq box17503_14_gram29_checked box17503_14_gram30_checked

def box17503_14_gram24 : Tree 11 := .split 1 0xa041 8 10 (-176009099206376) box17503_14_gram25 box17503_14_gram28
private theorem box17503_14_gram24_checked : box17503_14_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram24_run box17503_14_gram24_left_eq box17503_14_gram24_right_eq box17503_14_gram25_checked box17503_14_gram28_checked

def box17503_14_gram18 : Tree 11 := .split 3 0x408184a18031 1 10 (77382656350752) box17503_14_gram19 box17503_14_gram24
private theorem box17503_14_gram18_checked : box17503_14_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram18_run box17503_14_gram18_left_eq box17503_14_gram18_right_eq box17503_14_gram19_checked box17503_14_gram24_checked

def box17503_14_gram12 : Tree 11 := .split 6 0x82a5a28582a5a28582a5a285 1 8 (56924552795319) box17503_14_gram13 box17503_14_gram18
private theorem box17503_14_gram12_checked : box17503_14_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram12_run box17503_14_gram12_left_eq box17503_14_gram12_right_eq box17503_14_gram13_checked box17503_14_gram18_checked

private theorem box17503_14_gram31_run : box17503_14_gram11_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram11_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram11_right

private def box17503_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram11_right 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram31_left : Option (Grid 11) := box17503_14_gram31_leftRows.map Grid.ofRows
private theorem box17503_14_gram31_left_eq : splitChild? row17503Orientation.signs box17503_14_gram11_right 0 0 1 8 (56924552795319) false = box17503_14_gram31_left := by decide +kernel

private def box17503_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram11_right 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram31_right : Option (Grid 11) := box17503_14_gram31_rightRows.map Grid.ofRows
private theorem box17503_14_gram31_right_eq : splitChild? row17503Orientation.signs box17503_14_gram11_right 0 0 1 8 (56924552795319) true = box17503_14_gram31_right := by decide +kernel

private def box17503_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram31_left.bind (run row17503Orientation.signs 4 0x807687a1a8718731))).map Grid.toRows)
private def box17503_14_gram32_run0 : Option (Grid 11) := box17503_14_gram32_run0Rows.map Grid.ofRows
private theorem box17503_14_gram32_run0_eq : (box17503_14_gram31_left.bind (run row17503Orientation.signs 4 0x807687a1a8718731)) = box17503_14_gram32_run0 := by decide +kernel

private theorem box17503_14_gram32_run : box17503_14_gram31_left.bind (run row17503Orientation.signs 4 0x807687a1a8718731) = box17503_14_gram32_run0 :=
  box17503_14_gram32_run0_eq

def box17503_14_gram32 : Tree 11 := .close 4 0x807687a1a8718731
private theorem box17503_14_gram32_checked : box17503_14_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram32_run (by decide +kernel)

private def box17503_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram31_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_14_gram33_run0 : Option (Grid 11) := box17503_14_gram33_run0Rows.map Grid.ofRows
private theorem box17503_14_gram33_run0_eq : (box17503_14_gram31_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_14_gram33_run0 := by decide +kernel

private theorem box17503_14_gram33_run : box17503_14_gram31_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_14_gram33_run0 :=
  box17503_14_gram33_run0_eq

private def box17503_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram33_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
private def box17503_14_gram33_left : Option (Grid 11) := box17503_14_gram33_leftRows.map Grid.ofRows
private theorem box17503_14_gram33_left_eq : splitChild? row17503Orientation.signs box17503_14_gram33_run0 0 0 1 10 (77382656350752) false = box17503_14_gram33_left := by decide +kernel

private def box17503_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram33_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
private def box17503_14_gram33_right : Option (Grid 11) := box17503_14_gram33_rightRows.map Grid.ofRows
private theorem box17503_14_gram33_right_eq : splitChild? row17503Orientation.signs box17503_14_gram33_run0 0 0 1 10 (77382656350752) true = box17503_14_gram33_right := by decide +kernel

private theorem box17503_14_gram34_run : box17503_14_gram33_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram33_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram33_left

private def box17503_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram33_left 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram34_left : Option (Grid 11) := box17503_14_gram34_leftRows.map Grid.ofRows
private theorem box17503_14_gram34_left_eq : splitChild? row17503Orientation.signs box17503_14_gram33_left 0 0 8 10 (-126695877778564) false = box17503_14_gram34_left := by decide +kernel

private def box17503_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram33_left 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram34_right : Option (Grid 11) := box17503_14_gram34_rightRows.map Grid.ofRows
private theorem box17503_14_gram34_right_eq : splitChild? row17503Orientation.signs box17503_14_gram33_left 0 0 8 10 (-126695877778564) true = box17503_14_gram34_right := by decide +kernel

private def box17503_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram34_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_14_gram35_run0 : Option (Grid 11) := box17503_14_gram35_run0Rows.map Grid.ofRows
private theorem box17503_14_gram35_run0_eq : (box17503_14_gram34_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_14_gram35_run0 := by decide +kernel

private theorem box17503_14_gram35_run : box17503_14_gram34_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_14_gram35_run0 :=
  box17503_14_gram35_run0_eq

def box17503_14_gram35 : Tree 11 := .close 2 0x817387a1
private theorem box17503_14_gram35_checked : box17503_14_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram35_run (by decide +kernel)

private def box17503_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram34_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_14_gram36_run0 : Option (Grid 11) := box17503_14_gram36_run0Rows.map Grid.ofRows
private theorem box17503_14_gram36_run0_eq : (box17503_14_gram34_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_14_gram36_run0 := by decide +kernel

private theorem box17503_14_gram36_run : box17503_14_gram34_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_14_gram36_run0 :=
  box17503_14_gram36_run0_eq

def box17503_14_gram36 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_14_gram36_checked : box17503_14_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram36_run (by decide +kernel)

def box17503_14_gram34 : Tree 11 := .split 0 0x0 8 10 (-126695877778564) box17503_14_gram35 box17503_14_gram36
private theorem box17503_14_gram34_checked : box17503_14_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram34_run box17503_14_gram34_left_eq box17503_14_gram34_right_eq box17503_14_gram35_checked box17503_14_gram36_checked

private def box17503_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram33_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram37_run0 : Option (Grid 11) := box17503_14_gram37_run0Rows.map Grid.ofRows
private theorem box17503_14_gram37_run0_eq : (box17503_14_gram33_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram37_run0 := by decide +kernel

private theorem box17503_14_gram37_run : box17503_14_gram33_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram37_run0 :=
  box17503_14_gram37_run0_eq

private def box17503_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram37_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram37_left : Option (Grid 11) := box17503_14_gram37_leftRows.map Grid.ofRows
private theorem box17503_14_gram37_left_eq : splitChild? row17503Orientation.signs box17503_14_gram37_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram37_left := by decide +kernel

private def box17503_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram37_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram37_right : Option (Grid 11) := box17503_14_gram37_rightRows.map Grid.ofRows
private theorem box17503_14_gram37_right_eq : splitChild? row17503Orientation.signs box17503_14_gram37_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram37_right := by decide +kernel

private def box17503_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram37_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_14_gram38_run0 : Option (Grid 11) := box17503_14_gram38_run0Rows.map Grid.ofRows
private theorem box17503_14_gram38_run0_eq : (box17503_14_gram37_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_14_gram38_run0 := by decide +kernel

private theorem box17503_14_gram38_run : box17503_14_gram37_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_14_gram38_run0 :=
  box17503_14_gram38_run0_eq

private def box17503_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram38_run0 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram38_left : Option (Grid 11) := box17503_14_gram38_leftRows.map Grid.ofRows
private theorem box17503_14_gram38_left_eq : splitChild? row17503Orientation.signs box17503_14_gram38_run0 0 0 1 8 (80881412316146) false = box17503_14_gram38_left := by decide +kernel

private def box17503_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram38_run0 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram38_right : Option (Grid 11) := box17503_14_gram38_rightRows.map Grid.ofRows
private theorem box17503_14_gram38_right_eq : splitChild? row17503Orientation.signs box17503_14_gram38_run0 0 0 1 8 (80881412316146) true = box17503_14_gram38_right := by decide +kernel

private def box17503_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram38_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_14_gram39_run0 : Option (Grid 11) := box17503_14_gram39_run0Rows.map Grid.ofRows
private theorem box17503_14_gram39_run0_eq : (box17503_14_gram38_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_14_gram39_run0 := by decide +kernel

private theorem box17503_14_gram39_run : box17503_14_gram38_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_14_gram39_run0 :=
  box17503_14_gram39_run0_eq

def box17503_14_gram39 : Tree 11 := .close 2 0x817387a1
private theorem box17503_14_gram39_checked : box17503_14_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram39_run (by decide +kernel)

private def box17503_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram38_right.bind (run row17503Orientation.signs 5 0x4081904184a187318031))).map Grid.toRows)
private def box17503_14_gram40_run0 : Option (Grid 11) := box17503_14_gram40_run0Rows.map Grid.ofRows
private theorem box17503_14_gram40_run0_eq : (box17503_14_gram38_right.bind (run row17503Orientation.signs 5 0x4081904184a187318031)) = box17503_14_gram40_run0 := by decide +kernel

private theorem box17503_14_gram40_run : box17503_14_gram38_right.bind (run row17503Orientation.signs 5 0x4081904184a187318031) = box17503_14_gram40_run0 :=
  box17503_14_gram40_run0_eq

private def box17503_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram40_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram40_left : Option (Grid 11) := box17503_14_gram40_leftRows.map Grid.ofRows
private theorem box17503_14_gram40_left_eq : splitChild? row17503Orientation.signs box17503_14_gram40_run0 0 0 1 10 (89710961707705) false = box17503_14_gram40_left := by decide +kernel

private def box17503_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram40_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram40_right : Option (Grid 11) := box17503_14_gram40_rightRows.map Grid.ofRows
private theorem box17503_14_gram40_right_eq : splitChild? row17503Orientation.signs box17503_14_gram40_run0 0 0 1 10 (89710961707705) true = box17503_14_gram40_right := by decide +kernel

private def box17503_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram40_left.bind (run row17503Orientation.signs 8 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184908471837083817350a287a184a1a081))).map Grid.toRows)
private def box17503_14_gram41_run0 : Option (Grid 11) := box17503_14_gram41_run0Rows.map Grid.ofRows
private theorem box17503_14_gram41_run0_eq : (box17503_14_gram40_left.bind (run row17503Orientation.signs 8 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184908471837083817350a287a184a1a081)) = box17503_14_gram41_run0 := by decide +kernel

private def box17503_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram41_run0.bind (run row17503Orientation.signs 8 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184))).map Grid.toRows)
private def box17503_14_gram41_run8 : Option (Grid 11) := box17503_14_gram41_run8Rows.map Grid.ofRows
private theorem box17503_14_gram41_run8_eq : (box17503_14_gram41_run0.bind (run row17503Orientation.signs 8 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184)) = box17503_14_gram41_run8 := by decide +kernel

private def box17503_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram41_run8.bind (run row17503Orientation.signs 8 0x721021a99276a2857285918497817031))).map Grid.toRows)
private def box17503_14_gram41_run16 : Option (Grid 11) := box17503_14_gram41_run16Rows.map Grid.ofRows
private theorem box17503_14_gram41_run16_eq : (box17503_14_gram41_run8.bind (run row17503Orientation.signs 8 0x721021a99276a2857285918497817031)) = box17503_14_gram41_run16 := by decide +kernel

private theorem box17503_14_gram41_run : box17503_14_gram40_left.bind (run row17503Orientation.signs 24 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184908471837083817350a287a184a1a081) = box17503_14_gram41_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184908471837083817350a287a184a1a081 box17503_14_gram41_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184 box17503_14_gram41_run8_eq (box17503_14_gram41_run16_eq))

def box17503_14_gram41 : Tree 11 := .close 24 0x721021a99276a285728591849781703184a082a0a980a25075a850a8a0879184908471837083817350a287a184a1a081
private theorem box17503_14_gram41_checked : box17503_14_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram41_run (by decide +kernel)

private def box17503_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram40_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a08770814081873184a0718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram42_run0 : Option (Grid 11) := box17503_14_gram42_run0Rows.map Grid.ofRows
private theorem box17503_14_gram42_run0_eq : (box17503_14_gram40_right.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a08770814081873184a0718387a184a1a081)) = box17503_14_gram42_run0 := by decide +kernel

private def box17503_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram42_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a087))).map Grid.toRows)
private def box17503_14_gram42_run8 : Option (Grid 11) := box17503_14_gram42_run8Rows.map Grid.ofRows
private theorem box17503_14_gram42_run8_eq : (box17503_14_gram42_run0.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a087)) = box17503_14_gram42_run8 := by decide +kernel

private def box17503_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram42_run8.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0))).map Grid.toRows)
private def box17503_14_gram42_run16 : Option (Grid 11) := box17503_14_gram42_run16Rows.map Grid.ofRows
private theorem box17503_14_gram42_run16_eq : (box17503_14_gram42_run8.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0)) = box17503_14_gram42_run16 := by decide +kernel

private def box17503_14_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram42_run16.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a28572859781))).map Grid.toRows)
private def box17503_14_gram42_run24 : Option (Grid 11) := box17503_14_gram42_run24Rows.map Grid.ofRows
private theorem box17503_14_gram42_run24_eq : (box17503_14_gram42_run16.bind (run row17503Orientation.signs 8 0xa921218021308210321021a99276a28572859781)) = box17503_14_gram42_run24 := by decide +kernel

private def box17503_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram42_run24.bind (run row17503Orientation.signs 2 0xa9212180))).map Grid.toRows)
private def box17503_14_gram42_run32 : Option (Grid 11) := box17503_14_gram42_run32Rows.map Grid.ofRows
private theorem box17503_14_gram42_run32_eq : (box17503_14_gram42_run24.bind (run row17503Orientation.signs 2 0xa9212180)) = box17503_14_gram42_run32 := by decide +kernel

private theorem box17503_14_gram42_run : box17503_14_gram40_right.bind (run row17503Orientation.signs 34 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a08770814081873184a0718387a184a1a081) = box17503_14_gram42_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a08770814081873184a0718387a184a1a081 box17503_14_gram42_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a087 box17503_14_gram42_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0 box17503_14_gram42_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa921218021308210321021a99276a28572859781 box17503_14_gram42_run24_eq (box17503_14_gram42_run32_eq))))

def box17503_14_gram42 : Tree 11 := .close 34 0xa921218021308210321021a99276a2857285978182a0a980a285918490849081904184a0824042109184408184a042a075a8a08770814081873184a0718387a184a1a081
private theorem box17503_14_gram42_checked : box17503_14_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram42_run (by decide +kernel)

def box17503_14_gram40 : Tree 11 := .split 5 0x4081904184a187318031 1 10 (89710961707705) box17503_14_gram41 box17503_14_gram42
private theorem box17503_14_gram40_checked : box17503_14_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram40_run box17503_14_gram40_left_eq box17503_14_gram40_right_eq box17503_14_gram41_checked box17503_14_gram42_checked

def box17503_14_gram38 : Tree 11 := .split 1 0x82a5 1 8 (80881412316146) box17503_14_gram39 box17503_14_gram40
private theorem box17503_14_gram38_checked : box17503_14_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram38_run box17503_14_gram38_left_eq box17503_14_gram38_right_eq box17503_14_gram39_checked box17503_14_gram40_checked

private theorem box17503_14_gram43_run : box17503_14_gram37_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram37_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram37_right

private def box17503_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram37_right 0 0 1 8 (80881412316146) false).map Grid.toRows)
private def box17503_14_gram43_left : Option (Grid 11) := box17503_14_gram43_leftRows.map Grid.ofRows
private theorem box17503_14_gram43_left_eq : splitChild? row17503Orientation.signs box17503_14_gram37_right 0 0 1 8 (80881412316146) false = box17503_14_gram43_left := by decide +kernel

private def box17503_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram37_right 0 0 1 8 (80881412316146) true).map Grid.toRows)
private def box17503_14_gram43_right : Option (Grid 11) := box17503_14_gram43_rightRows.map Grid.ofRows
private theorem box17503_14_gram43_right_eq : splitChild? row17503Orientation.signs box17503_14_gram37_right 0 0 1 8 (80881412316146) true = box17503_14_gram43_right := by decide +kernel

private def box17503_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram43_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_14_gram44_run0 : Option (Grid 11) := box17503_14_gram44_run0Rows.map Grid.ofRows
private theorem box17503_14_gram44_run0_eq : (box17503_14_gram43_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_14_gram44_run0 := by decide +kernel

private theorem box17503_14_gram44_run : box17503_14_gram43_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_14_gram44_run0 :=
  box17503_14_gram44_run0_eq

def box17503_14_gram44 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_14_gram44_checked : box17503_14_gram44.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram44_run (by decide +kernel)

private def box17503_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram43_right.bind (run row17503Orientation.signs 4 0x87a3a381a0818031))).map Grid.toRows)
private def box17503_14_gram45_run0 : Option (Grid 11) := box17503_14_gram45_run0Rows.map Grid.ofRows
private theorem box17503_14_gram45_run0_eq : (box17503_14_gram43_right.bind (run row17503Orientation.signs 4 0x87a3a381a0818031)) = box17503_14_gram45_run0 := by decide +kernel

private theorem box17503_14_gram45_run : box17503_14_gram43_right.bind (run row17503Orientation.signs 4 0x87a3a381a0818031) = box17503_14_gram45_run0 :=
  box17503_14_gram45_run0_eq

private def box17503_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram45_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram45_left : Option (Grid 11) := box17503_14_gram45_leftRows.map Grid.ofRows
private theorem box17503_14_gram45_left_eq : splitChild? row17503Orientation.signs box17503_14_gram45_run0 0 0 1 10 (89710961707705) false = box17503_14_gram45_left := by decide +kernel

private def box17503_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram45_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram45_right : Option (Grid 11) := box17503_14_gram45_rightRows.map Grid.ofRows
private theorem box17503_14_gram45_right_eq : splitChild? row17503Orientation.signs box17503_14_gram45_run0 0 0 1 10 (89710961707705) true = box17503_14_gram45_right := by decide +kernel

private def box17503_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram45_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_14_gram46_run0 : Option (Grid 11) := box17503_14_gram46_run0Rows.map Grid.ofRows
private theorem box17503_14_gram46_run0_eq : (box17503_14_gram45_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_14_gram46_run0 := by decide +kernel

private theorem box17503_14_gram46_run : box17503_14_gram45_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_14_gram46_run0 :=
  box17503_14_gram46_run0_eq

def box17503_14_gram46 : Tree 11 := .close 2 0x817387a1
private theorem box17503_14_gram46_checked : box17503_14_gram46.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram46_run (by decide +kernel)

private def box17503_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram45_right.bind (run row17503Orientation.signs 8 0x9276728592a1a981978182a021a0a25075a850a8a0879184708350a287a184a1))).map Grid.toRows)
private def box17503_14_gram47_run0 : Option (Grid 11) := box17503_14_gram47_run0Rows.map Grid.ofRows
private theorem box17503_14_gram47_run0_eq : (box17503_14_gram45_right.bind (run row17503Orientation.signs 8 0x9276728592a1a981978182a021a0a25075a850a8a0879184708350a287a184a1)) = box17503_14_gram47_run0 := by decide +kernel

private def box17503_14_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram47_run0.bind (run row17503Orientation.signs 8 0x9276728592a1a981978182a021a0a250))).map Grid.toRows)
private def box17503_14_gram47_run8 : Option (Grid 11) := box17503_14_gram47_run8Rows.map Grid.ofRows
private theorem box17503_14_gram47_run8_eq : (box17503_14_gram47_run0.bind (run row17503Orientation.signs 8 0x9276728592a1a981978182a021a0a250)) = box17503_14_gram47_run8 := by decide +kernel

private theorem box17503_14_gram47_run : box17503_14_gram45_right.bind (run row17503Orientation.signs 16 0x9276728592a1a981978182a021a0a25075a850a8a0879184708350a287a184a1) = box17503_14_gram47_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9276728592a1a981978182a021a0a25075a850a8a0879184708350a287a184a1 box17503_14_gram47_run0_eq (box17503_14_gram47_run8_eq)

def box17503_14_gram47 : Tree 11 := .close 16 0x9276728592a1a981978182a021a0a25075a850a8a0879184708350a287a184a1
private theorem box17503_14_gram47_checked : box17503_14_gram47.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram47_run (by decide +kernel)

def box17503_14_gram45 : Tree 11 := .split 4 0x87a3a381a0818031 1 10 (89710961707705) box17503_14_gram46 box17503_14_gram47
private theorem box17503_14_gram45_checked : box17503_14_gram45.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram45_run box17503_14_gram45_left_eq box17503_14_gram45_right_eq box17503_14_gram46_checked box17503_14_gram47_checked

def box17503_14_gram43 : Tree 11 := .split 0 0x0 1 8 (80881412316146) box17503_14_gram44 box17503_14_gram45
private theorem box17503_14_gram43_checked : box17503_14_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram43_run box17503_14_gram43_left_eq box17503_14_gram43_right_eq box17503_14_gram44_checked box17503_14_gram45_checked

def box17503_14_gram37 : Tree 11 := .split 1 0xa041 8 10 (-126695877778564) box17503_14_gram38 box17503_14_gram43
private theorem box17503_14_gram37_checked : box17503_14_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram37_run box17503_14_gram37_left_eq box17503_14_gram37_right_eq box17503_14_gram38_checked box17503_14_gram43_checked

def box17503_14_gram33 : Tree 11 := .split 2 0x408184a1 1 10 (77382656350752) box17503_14_gram34 box17503_14_gram37
private theorem box17503_14_gram33_checked : box17503_14_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram33_run box17503_14_gram33_left_eq box17503_14_gram33_right_eq box17503_14_gram34_checked box17503_14_gram37_checked

def box17503_14_gram31 : Tree 11 := .split 0 0x0 1 8 (56924552795319) box17503_14_gram32 box17503_14_gram33
private theorem box17503_14_gram31_checked : box17503_14_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram31_run box17503_14_gram31_left_eq box17503_14_gram31_right_eq box17503_14_gram32_checked box17503_14_gram33_checked

def box17503_14_gram11 : Tree 11 := .split 0 0x0 8 10 (-151352488492470) box17503_14_gram12 box17503_14_gram31
private theorem box17503_14_gram11_checked : box17503_14_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram11_run box17503_14_gram11_left_eq box17503_14_gram11_right_eq box17503_14_gram12_checked box17503_14_gram31_checked

def box17503_14_gram3 : Tree 11 := .split 1 0x8731 1 10 (52726045636846) box17503_14_gram4 box17503_14_gram11
theorem box17503_14_gram3_checked : box17503_14_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram3_run box17503_14_gram3_left_eq box17503_14_gram3_right_eq box17503_14_gram4_checked box17503_14_gram11_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
