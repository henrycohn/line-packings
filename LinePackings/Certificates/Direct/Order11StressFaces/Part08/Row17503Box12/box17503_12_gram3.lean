module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_12_gram3_run0 : Option (Grid 11) := box17503_12_gram3_run0Rows.map Grid.ofRows
private theorem box17503_12_gram3_run0_eq : (box17503_12_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_12_gram3_run0 := by decide +kernel

private theorem box17503_12_gram3_run : box17503_12_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_12_gram3_run0 :=
  box17503_12_gram3_run0_eq

private def box17503_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram3_run0 0 0 1 10 (50680265935300) false).map Grid.toRows)
private def box17503_12_gram3_left : Option (Grid 11) := box17503_12_gram3_leftRows.map Grid.ofRows
private theorem box17503_12_gram3_left_eq : splitChild? row17503Orientation.signs box17503_12_gram3_run0 0 0 1 10 (50680265935300) false = box17503_12_gram3_left := by decide +kernel

private def box17503_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram3_run0 0 0 1 10 (50680265935300) true).map Grid.toRows)
private def box17503_12_gram3_right : Option (Grid 11) := box17503_12_gram3_rightRows.map Grid.ofRows
private theorem box17503_12_gram3_right_eq : splitChild? row17503Orientation.signs box17503_12_gram3_run0 0 0 1 10 (50680265935300) true = box17503_12_gram3_right := by decide +kernel

private theorem box17503_12_gram4_run : box17503_12_gram3_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram3_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram3_left

private def box17503_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram3_left 0 0 8 10 (-151187160479584) false).map Grid.toRows)
private def box17503_12_gram4_left : Option (Grid 11) := box17503_12_gram4_leftRows.map Grid.ofRows
private theorem box17503_12_gram4_left_eq : splitChild? row17503Orientation.signs box17503_12_gram3_left 0 0 8 10 (-151187160479584) false = box17503_12_gram4_left := by decide +kernel

private def box17503_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram3_left 0 0 8 10 (-151187160479584) true).map Grid.toRows)
private def box17503_12_gram4_right : Option (Grid 11) := box17503_12_gram4_rightRows.map Grid.ofRows
private theorem box17503_12_gram4_right_eq : splitChild? row17503Orientation.signs box17503_12_gram3_left 0 0 8 10 (-151187160479584) true = box17503_12_gram4_right := by decide +kernel

private def box17503_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram4_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_12_gram5_run0 : Option (Grid 11) := box17503_12_gram5_run0Rows.map Grid.ofRows
private theorem box17503_12_gram5_run0_eq : (box17503_12_gram4_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285)) = box17503_12_gram5_run0 := by decide +kernel

private def box17503_12_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram5_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram5_run8 : Option (Grid 11) := box17503_12_gram5_run8Rows.map Grid.ofRows
private theorem box17503_12_gram5_run8_eq : (box17503_12_gram5_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram5_run8 := by decide +kernel

private theorem box17503_12_gram5_run : box17503_12_gram4_left.bind (run row17503Orientation.signs 9 0xa28582a5a28582a5a28582a5a28582a5a285) = box17503_12_gram5_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a5a28582a5a28582a5a28582a5a285 box17503_12_gram5_run0_eq (box17503_12_gram5_run8_eq)

private def box17503_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram5_run8 0 0 1 8 (62174699196943) false).map Grid.toRows)
private def box17503_12_gram5_left : Option (Grid 11) := box17503_12_gram5_leftRows.map Grid.ofRows
private theorem box17503_12_gram5_left_eq : splitChild? row17503Orientation.signs box17503_12_gram5_run8 0 0 1 8 (62174699196943) false = box17503_12_gram5_left := by decide +kernel

private def box17503_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram5_run8 0 0 1 8 (62174699196943) true).map Grid.toRows)
private def box17503_12_gram5_right : Option (Grid 11) := box17503_12_gram5_rightRows.map Grid.ofRows
private theorem box17503_12_gram5_right_eq : splitChild? row17503Orientation.signs box17503_12_gram5_run8 0 0 1 8 (62174699196943) true = box17503_12_gram5_right := by decide +kernel

private def box17503_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_12_gram6_run0 : Option (Grid 11) := box17503_12_gram6_run0Rows.map Grid.ofRows
private theorem box17503_12_gram6_run0_eq : (box17503_12_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_12_gram6_run0 := by decide +kernel

private theorem box17503_12_gram6_run : box17503_12_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_12_gram6_run0 :=
  box17503_12_gram6_run0_eq

def box17503_12_gram6 : Tree 11 := .close 2 0x87a18731
private theorem box17503_12_gram6_checked : box17503_12_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram6_run (by decide +kernel)

private def box17503_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram5_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a821218082a5a28582a121808031))).map Grid.toRows)
private def box17503_12_gram7_run0 : Option (Grid 11) := box17503_12_gram7_run0Rows.map Grid.ofRows
private theorem box17503_12_gram7_run0_eq : (box17503_12_gram5_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a821218082a5a28582a121808031)) = box17503_12_gram7_run0 := by decide +kernel

private def box17503_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram7_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_12_gram7_run8 : Option (Grid 11) := box17503_12_gram7_run8Rows.map Grid.ofRows
private theorem box17503_12_gram7_run8_eq : (box17503_12_gram7_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_12_gram7_run8 := by decide +kernel

private theorem box17503_12_gram7_run : box17503_12_gram5_right.bind (run row17503Orientation.signs 13 0x9276976297a192a172a1a981a821218082a5a28582a121808031) = box17503_12_gram7_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a981a821218082a5a28582a121808031 box17503_12_gram7_run0_eq (box17503_12_gram7_run8_eq)

def box17503_12_gram7 : Tree 11 := .close 13 0x9276976297a192a172a1a981a821218082a5a28582a121808031
private theorem box17503_12_gram7_checked : box17503_12_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram7_run (by decide +kernel)

def box17503_12_gram5 : Tree 11 := .split 9 0xa28582a5a28582a5a28582a5a28582a5a285 1 8 (62174699196943) box17503_12_gram6 box17503_12_gram7
private theorem box17503_12_gram5_checked : box17503_12_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram5_run box17503_12_gram5_left_eq box17503_12_gram5_right_eq box17503_12_gram6_checked box17503_12_gram7_checked

private def box17503_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_12_gram8_run0 : Option (Grid 11) := box17503_12_gram8_run0Rows.map Grid.ofRows
private theorem box17503_12_gram8_run0_eq : (box17503_12_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_12_gram8_run0 := by decide +kernel

private theorem box17503_12_gram8_run : box17503_12_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_12_gram8_run0 :=
  box17503_12_gram8_run0_eq

def box17503_12_gram8 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_12_gram8_checked : box17503_12_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram8_run (by decide +kernel)

def box17503_12_gram4 : Tree 11 := .split 0 0x0 8 10 (-151187160479584) box17503_12_gram5 box17503_12_gram8
private theorem box17503_12_gram4_checked : box17503_12_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram4_run box17503_12_gram4_left_eq box17503_12_gram4_right_eq box17503_12_gram5_checked box17503_12_gram8_checked

private theorem box17503_12_gram9_run : box17503_12_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram3_right

private def box17503_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram3_right 0 0 8 10 (-150097408503961) false).map Grid.toRows)
private def box17503_12_gram9_left : Option (Grid 11) := box17503_12_gram9_leftRows.map Grid.ofRows
private theorem box17503_12_gram9_left_eq : splitChild? row17503Orientation.signs box17503_12_gram3_right 0 0 8 10 (-150097408503961) false = box17503_12_gram9_left := by decide +kernel

private def box17503_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram3_right 0 0 8 10 (-150097408503961) true).map Grid.toRows)
private def box17503_12_gram9_right : Option (Grid 11) := box17503_12_gram9_rightRows.map Grid.ofRows
private theorem box17503_12_gram9_right_eq : splitChild? row17503Orientation.signs box17503_12_gram3_right 0 0 8 10 (-150097408503961) true = box17503_12_gram9_right := by decide +kernel

private def box17503_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_12_gram10_run0 : Option (Grid 11) := box17503_12_gram10_run0Rows.map Grid.ofRows
private theorem box17503_12_gram10_run0_eq : (box17503_12_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5)) = box17503_12_gram10_run0 := by decide +kernel

private theorem box17503_12_gram10_run : box17503_12_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5) = box17503_12_gram10_run0 :=
  box17503_12_gram10_run0_eq

private def box17503_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram10_run0 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram10_left : Option (Grid 11) := box17503_12_gram10_leftRows.map Grid.ofRows
private theorem box17503_12_gram10_left_eq : splitChild? row17503Orientation.signs box17503_12_gram10_run0 0 0 1 8 (55018027423748) false = box17503_12_gram10_left := by decide +kernel

private def box17503_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram10_run0 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram10_right : Option (Grid 11) := box17503_12_gram10_rightRows.map Grid.ofRows
private theorem box17503_12_gram10_right_eq : splitChild? row17503Orientation.signs box17503_12_gram10_run0 0 0 1 8 (55018027423748) true = box17503_12_gram10_right := by decide +kernel

private def box17503_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram10_left.bind (run row17503Orientation.signs 8 0x50a2a081a041408184a1708187312180))).map Grid.toRows)
private def box17503_12_gram11_run0 : Option (Grid 11) := box17503_12_gram11_run0Rows.map Grid.ofRows
private theorem box17503_12_gram11_run0_eq : (box17503_12_gram10_left.bind (run row17503Orientation.signs 8 0x50a2a081a041408184a1708187312180)) = box17503_12_gram11_run0 := by decide +kernel

private theorem box17503_12_gram11_run : box17503_12_gram10_left.bind (run row17503Orientation.signs 8 0x50a2a081a041408184a1708187312180) = box17503_12_gram11_run0 :=
  box17503_12_gram11_run0_eq

private def box17503_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram11_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram11_left : Option (Grid 11) := box17503_12_gram11_leftRows.map Grid.ofRows
private theorem box17503_12_gram11_left_eq : splitChild? row17503Orientation.signs box17503_12_gram11_run0 0 0 1 10 (75534551577465) false = box17503_12_gram11_left := by decide +kernel

private def box17503_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram11_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram11_right : Option (Grid 11) := box17503_12_gram11_rightRows.map Grid.ofRows
private theorem box17503_12_gram11_right_eq : splitChild? row17503Orientation.signs box17503_12_gram11_run0 0 0 1 10 (75534551577465) true = box17503_12_gram11_right := by decide +kernel

private def box17503_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram11_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_12_gram12_run0 : Option (Grid 11) := box17503_12_gram12_run0Rows.map Grid.ofRows
private theorem box17503_12_gram12_run0_eq : (box17503_12_gram11_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_12_gram12_run0 := by decide +kernel

private theorem box17503_12_gram12_run : box17503_12_gram11_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_12_gram12_run0 :=
  box17503_12_gram12_run0_eq

def box17503_12_gram12 : Tree 11 := .close 1 0x87a1
private theorem box17503_12_gram12_checked : box17503_12_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram12_run (by decide +kernel)

private def box17503_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram11_right.bind (run row17503Orientation.signs 3 0x42a04210a041))).map Grid.toRows)
private def box17503_12_gram13_run0 : Option (Grid 11) := box17503_12_gram13_run0Rows.map Grid.ofRows
private theorem box17503_12_gram13_run0_eq : (box17503_12_gram11_right.bind (run row17503Orientation.signs 3 0x42a04210a041)) = box17503_12_gram13_run0 := by decide +kernel

private theorem box17503_12_gram13_run : box17503_12_gram11_right.bind (run row17503Orientation.signs 3 0x42a04210a041) = box17503_12_gram13_run0 :=
  box17503_12_gram13_run0_eq

private def box17503_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram13_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram13_left : Option (Grid 11) := box17503_12_gram13_leftRows.map Grid.ofRows
private theorem box17503_12_gram13_left_eq : splitChild? row17503Orientation.signs box17503_12_gram13_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram13_left := by decide +kernel

private def box17503_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram13_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram13_right : Option (Grid 11) := box17503_12_gram13_rightRows.map Grid.ofRows
private theorem box17503_12_gram13_right_eq : splitChild? row17503Orientation.signs box17503_12_gram13_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram13_right := by decide +kernel

private def box17503_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram13_left.bind (run row17503Orientation.signs 8 0x1083805282a1a2812180824050a8a08782a5a28582548173807387a14281408184a0))).map Grid.toRows)
private def box17503_12_gram14_run0 : Option (Grid 11) := box17503_12_gram14_run0Rows.map Grid.ofRows
private theorem box17503_12_gram14_run0_eq : (box17503_12_gram13_left.bind (run row17503Orientation.signs 8 0x1083805282a1a2812180824050a8a08782a5a28582548173807387a14281408184a0)) = box17503_12_gram14_run0 := by decide +kernel

private def box17503_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram14_run0.bind (run row17503Orientation.signs 8 0x1083805282a1a2812180824050a8a08782a5))).map Grid.toRows)
private def box17503_12_gram14_run8 : Option (Grid 11) := box17503_12_gram14_run8Rows.map Grid.ofRows
private theorem box17503_12_gram14_run8_eq : (box17503_12_gram14_run0.bind (run row17503Orientation.signs 8 0x1083805282a1a2812180824050a8a08782a5)) = box17503_12_gram14_run8 := by decide +kernel

private def box17503_12_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram14_run8.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_12_gram14_run16 : Option (Grid 11) := box17503_12_gram14_run16Rows.map Grid.ofRows
private theorem box17503_12_gram14_run16_eq : (box17503_12_gram14_run8.bind (run row17503Orientation.signs 1 0x1083)) = box17503_12_gram14_run16 := by decide +kernel

private theorem box17503_12_gram14_run : box17503_12_gram13_left.bind (run row17503Orientation.signs 17 0x1083805282a1a2812180824050a8a08782a5a28582548173807387a14281408184a0) = box17503_12_gram14_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x1083805282a1a2812180824050a8a08782a5a28582548173807387a14281408184a0 box17503_12_gram14_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x1083805282a1a2812180824050a8a08782a5 box17503_12_gram14_run8_eq (box17503_12_gram14_run16_eq))

def box17503_12_gram14 : Tree 11 := .close 17 0x1083805282a1a2812180824050a8a08782a5a28582548173807387a14281408184a0
private theorem box17503_12_gram14_checked : box17503_12_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram14_run (by decide +kernel)

private def box17503_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram13_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_12_gram15_run0 : Option (Grid 11) := box17503_12_gram15_run0Rows.map Grid.ofRows
private theorem box17503_12_gram15_run0_eq : (box17503_12_gram13_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_12_gram15_run0 := by decide +kernel

private theorem box17503_12_gram15_run : box17503_12_gram13_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_12_gram15_run0 :=
  box17503_12_gram15_run0_eq

def box17503_12_gram15 : Tree 11 := .close 1 0x87a1
private theorem box17503_12_gram15_checked : box17503_12_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram15_run (by decide +kernel)

def box17503_12_gram13 : Tree 11 := .split 3 0x42a04210a041 8 10 (-174951694146126) box17503_12_gram14 box17503_12_gram15
private theorem box17503_12_gram13_checked : box17503_12_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram13_run box17503_12_gram13_left_eq box17503_12_gram13_right_eq box17503_12_gram14_checked box17503_12_gram15_checked

def box17503_12_gram11 : Tree 11 := .split 8 0x50a2a081a041408184a1708187312180 1 10 (75534551577465) box17503_12_gram12 box17503_12_gram13
private theorem box17503_12_gram11_checked : box17503_12_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram11_run box17503_12_gram11_left_eq box17503_12_gram11_right_eq box17503_12_gram12_checked box17503_12_gram13_checked

private def box17503_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_12_gram16_run0 : Option (Grid 11) := box17503_12_gram16_run0Rows.map Grid.ofRows
private theorem box17503_12_gram16_run0_eq : (box17503_12_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_12_gram16_run0 := by decide +kernel

private theorem box17503_12_gram16_run : box17503_12_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_12_gram16_run0 :=
  box17503_12_gram16_run0_eq

private def box17503_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram16_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram16_left : Option (Grid 11) := box17503_12_gram16_leftRows.map Grid.ofRows
private theorem box17503_12_gram16_left_eq : splitChild? row17503Orientation.signs box17503_12_gram16_run0 0 0 1 10 (75534551577465) false = box17503_12_gram16_left := by decide +kernel

private def box17503_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram16_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram16_right : Option (Grid 11) := box17503_12_gram16_rightRows.map Grid.ofRows
private theorem box17503_12_gram16_right_eq : splitChild? row17503Orientation.signs box17503_12_gram16_run0 0 0 1 10 (75534551577465) true = box17503_12_gram16_right := by decide +kernel

private def box17503_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram16_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram17_run0 : Option (Grid 11) := box17503_12_gram17_run0Rows.map Grid.ofRows
private theorem box17503_12_gram17_run0_eq : (box17503_12_gram16_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram17_run0 := by decide +kernel

private theorem box17503_12_gram17_run : box17503_12_gram16_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram17_run0 :=
  box17503_12_gram17_run0_eq

private def box17503_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram17_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram17_left : Option (Grid 11) := box17503_12_gram17_leftRows.map Grid.ofRows
private theorem box17503_12_gram17_left_eq : splitChild? row17503Orientation.signs box17503_12_gram17_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram17_left := by decide +kernel

private def box17503_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram17_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram17_right : Option (Grid 11) := box17503_12_gram17_rightRows.map Grid.ofRows
private theorem box17503_12_gram17_right_eq : splitChild? row17503Orientation.signs box17503_12_gram17_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram17_right := by decide +kernel

private def box17503_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram17_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_12_gram18_run0 : Option (Grid 11) := box17503_12_gram18_run0Rows.map Grid.ofRows
private theorem box17503_12_gram18_run0_eq : (box17503_12_gram17_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram18_run0 := by decide +kernel

private theorem box17503_12_gram18_run : box17503_12_gram17_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram18_run0 :=
  box17503_12_gram18_run0_eq

private def box17503_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram18_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram18_left : Option (Grid 11) := box17503_12_gram18_leftRows.map Grid.ofRows
private theorem box17503_12_gram18_left_eq : splitChild? row17503Orientation.signs box17503_12_gram18_run0 0 0 1 8 (79149352817838) false = box17503_12_gram18_left := by decide +kernel

private def box17503_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram18_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram18_right : Option (Grid 11) := box17503_12_gram18_rightRows.map Grid.ofRows
private theorem box17503_12_gram18_right_eq : splitChild? row17503Orientation.signs box17503_12_gram18_run0 0 0 1 8 (79149352817838) true = box17503_12_gram18_right := by decide +kernel

private def box17503_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram18_left.bind (run row17503Orientation.signs 8 0x10838052504282a142a1a2815480428021808240421050a8817350a287a184a142a1a081408180312180))).map Grid.toRows)
private def box17503_12_gram19_run0 : Option (Grid 11) := box17503_12_gram19_run0Rows.map Grid.ofRows
private theorem box17503_12_gram19_run0_eq : (box17503_12_gram18_left.bind (run row17503Orientation.signs 8 0x10838052504282a142a1a2815480428021808240421050a8817350a287a184a142a1a081408180312180)) = box17503_12_gram19_run0 := by decide +kernel

private def box17503_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram19_run0.bind (run row17503Orientation.signs 8 0x10838052504282a142a1a2815480428021808240421050a88173))).map Grid.toRows)
private def box17503_12_gram19_run8 : Option (Grid 11) := box17503_12_gram19_run8Rows.map Grid.ofRows
private theorem box17503_12_gram19_run8_eq : (box17503_12_gram19_run0.bind (run row17503Orientation.signs 8 0x10838052504282a142a1a2815480428021808240421050a88173)) = box17503_12_gram19_run8 := by decide +kernel

private def box17503_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram19_run8.bind (run row17503Orientation.signs 5 0x10838052504282a142a1))).map Grid.toRows)
private def box17503_12_gram19_run16 : Option (Grid 11) := box17503_12_gram19_run16Rows.map Grid.ofRows
private theorem box17503_12_gram19_run16_eq : (box17503_12_gram19_run8.bind (run row17503Orientation.signs 5 0x10838052504282a142a1)) = box17503_12_gram19_run16 := by decide +kernel

private theorem box17503_12_gram19_run : box17503_12_gram18_left.bind (run row17503Orientation.signs 21 0x10838052504282a142a1a2815480428021808240421050a8817350a287a184a142a1a081408180312180) = box17503_12_gram19_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x10838052504282a142a1a2815480428021808240421050a8817350a287a184a142a1a081408180312180 box17503_12_gram19_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x10838052504282a142a1a2815480428021808240421050a88173 box17503_12_gram19_run8_eq (box17503_12_gram19_run16_eq))

def box17503_12_gram19 : Tree 11 := .close 21 0x10838052504282a142a1a2815480428021808240421050a8817350a287a184a142a1a081408180312180
private theorem box17503_12_gram19_checked : box17503_12_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram19_run (by decide +kernel)

private def box17503_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram18_right.bind (run row17503Orientation.signs 8 0x821021a9927682a5a28597a1728182712180a9849184718387a184a18031))).map Grid.toRows)
private def box17503_12_gram20_run0 : Option (Grid 11) := box17503_12_gram20_run0Rows.map Grid.ofRows
private theorem box17503_12_gram20_run0_eq : (box17503_12_gram18_right.bind (run row17503Orientation.signs 8 0x821021a9927682a5a28597a1728182712180a9849184718387a184a18031)) = box17503_12_gram20_run0 := by decide +kernel

private def box17503_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram20_run0.bind (run row17503Orientation.signs 7 0x821021a9927682a5a28597a17281))).map Grid.toRows)
private def box17503_12_gram20_run8 : Option (Grid 11) := box17503_12_gram20_run8Rows.map Grid.ofRows
private theorem box17503_12_gram20_run8_eq : (box17503_12_gram20_run0.bind (run row17503Orientation.signs 7 0x821021a9927682a5a28597a17281)) = box17503_12_gram20_run8 := by decide +kernel

private theorem box17503_12_gram20_run : box17503_12_gram18_right.bind (run row17503Orientation.signs 15 0x821021a9927682a5a28597a1728182712180a9849184718387a184a18031) = box17503_12_gram20_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x821021a9927682a5a28597a1728182712180a9849184718387a184a18031 box17503_12_gram20_run0_eq (box17503_12_gram20_run8_eq)

def box17503_12_gram20 : Tree 11 := .close 15 0x821021a9927682a5a28597a1728182712180a9849184718387a184a18031
private theorem box17503_12_gram20_checked : box17503_12_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram20_run (by decide +kernel)

def box17503_12_gram18 : Tree 11 := .split 1 0x84a1 1 8 (79149352817838) box17503_12_gram19 box17503_12_gram20
private theorem box17503_12_gram18_checked : box17503_12_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram18_run box17503_12_gram18_left_eq box17503_12_gram18_right_eq box17503_12_gram19_checked box17503_12_gram20_checked

private def box17503_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram17_right.bind (run row17503Orientation.signs 8 0x108380a2a280821021a882a5a285a07382a1a081a37182718031a38771837083817387a1))).map Grid.toRows)
private def box17503_12_gram21_run0 : Option (Grid 11) := box17503_12_gram21_run0Rows.map Grid.ofRows
private theorem box17503_12_gram21_run0_eq : (box17503_12_gram17_right.bind (run row17503Orientation.signs 8 0x108380a2a280821021a882a5a285a07382a1a081a37182718031a38771837083817387a1)) = box17503_12_gram21_run0 := by decide +kernel

private def box17503_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram21_run0.bind (run row17503Orientation.signs 8 0x108380a2a280821021a882a5a285a07382a1a081))).map Grid.toRows)
private def box17503_12_gram21_run8 : Option (Grid 11) := box17503_12_gram21_run8Rows.map Grid.ofRows
private theorem box17503_12_gram21_run8_eq : (box17503_12_gram21_run0.bind (run row17503Orientation.signs 8 0x108380a2a280821021a882a5a285a07382a1a081)) = box17503_12_gram21_run8 := by decide +kernel

private def box17503_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram21_run8.bind (run row17503Orientation.signs 2 0x108380a2))).map Grid.toRows)
private def box17503_12_gram21_run16 : Option (Grid 11) := box17503_12_gram21_run16Rows.map Grid.ofRows
private theorem box17503_12_gram21_run16_eq : (box17503_12_gram21_run8.bind (run row17503Orientation.signs 2 0x108380a2)) = box17503_12_gram21_run16 := by decide +kernel

private theorem box17503_12_gram21_run : box17503_12_gram17_right.bind (run row17503Orientation.signs 18 0x108380a2a280821021a882a5a285a07382a1a081a37182718031a38771837083817387a1) = box17503_12_gram21_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x108380a2a280821021a882a5a285a07382a1a081a37182718031a38771837083817387a1 box17503_12_gram21_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x108380a2a280821021a882a5a285a07382a1a081 box17503_12_gram21_run8_eq (box17503_12_gram21_run16_eq))

def box17503_12_gram21 : Tree 11 := .close 18 0x108380a2a280821021a882a5a285a07382a1a081a37182718031a38771837083817387a1
private theorem box17503_12_gram21_checked : box17503_12_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram21_run (by decide +kernel)

def box17503_12_gram17 : Tree 11 := .split 1 0xa041 8 10 (-174951694146126) box17503_12_gram18 box17503_12_gram21
private theorem box17503_12_gram17_checked : box17503_12_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram17_run box17503_12_gram17_left_eq box17503_12_gram17_right_eq box17503_12_gram18_checked box17503_12_gram21_checked

private def box17503_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram16_right.bind (run row17503Orientation.signs 4 0x4081a041904184a1))).map Grid.toRows)
private def box17503_12_gram22_run0 : Option (Grid 11) := box17503_12_gram22_run0Rows.map Grid.ofRows
private theorem box17503_12_gram22_run0_eq : (box17503_12_gram16_right.bind (run row17503Orientation.signs 4 0x4081a041904184a1)) = box17503_12_gram22_run0 := by decide +kernel

private theorem box17503_12_gram22_run : box17503_12_gram16_right.bind (run row17503Orientation.signs 4 0x4081a041904184a1) = box17503_12_gram22_run0 :=
  box17503_12_gram22_run0_eq

private def box17503_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram22_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram22_left : Option (Grid 11) := box17503_12_gram22_leftRows.map Grid.ofRows
private theorem box17503_12_gram22_left_eq : splitChild? row17503Orientation.signs box17503_12_gram22_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram22_left := by decide +kernel

private def box17503_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram22_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram22_right : Option (Grid 11) := box17503_12_gram22_rightRows.map Grid.ofRows
private theorem box17503_12_gram22_right_eq : splitChild? row17503Orientation.signs box17503_12_gram22_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram22_right := by decide +kernel

private def box17503_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram22_left.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_12_gram23_run0 : Option (Grid 11) := box17503_12_gram23_run0Rows.map Grid.ofRows
private theorem box17503_12_gram23_run0_eq : (box17503_12_gram22_left.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_12_gram23_run0 := by decide +kernel

private theorem box17503_12_gram23_run : box17503_12_gram22_left.bind (run row17503Orientation.signs 1 0x84a0) = box17503_12_gram23_run0 :=
  box17503_12_gram23_run0_eq

private def box17503_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram23_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram23_left : Option (Grid 11) := box17503_12_gram23_leftRows.map Grid.ofRows
private theorem box17503_12_gram23_left_eq : splitChild? row17503Orientation.signs box17503_12_gram23_run0 0 0 1 8 (79149352817838) false = box17503_12_gram23_left := by decide +kernel

private def box17503_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram23_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram23_right : Option (Grid 11) := box17503_12_gram23_rightRows.map Grid.ofRows
private theorem box17503_12_gram23_right_eq : splitChild? row17503Orientation.signs box17503_12_gram23_run0 0 0 1 8 (79149352817838) true = box17503_12_gram23_right := by decide +kernel

private def box17503_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram23_left.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a042802180421087a1a081408180312180))).map Grid.toRows)
private def box17503_12_gram24_run0 : Option (Grid 11) := box17503_12_gram24_run0Rows.map Grid.ofRows
private theorem box17503_12_gram24_run0_eq : (box17503_12_gram23_left.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a042802180421087a1a081408180312180)) = box17503_12_gram24_run0 := by decide +kernel

private def box17503_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram24_run0.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a0))).map Grid.toRows)
private def box17503_12_gram24_run8 : Option (Grid 11) := box17503_12_gram24_run8Rows.map Grid.ofRows
private theorem box17503_12_gram24_run8_eq : (box17503_12_gram24_run0.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a0)) = box17503_12_gram24_run8 := by decide +kernel

private def box17503_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram24_run8.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a182a1a281728142802180))).map Grid.toRows)
private def box17503_12_gram24_run16 : Option (Grid 11) := box17503_12_gram24_run16Rows.map Grid.ofRows
private theorem box17503_12_gram24_run16_eq : (box17503_12_gram24_run8.bind (run row17503Orientation.signs 8 0x42969276648554a286926592958292a182a1a281728142802180)) = box17503_12_gram24_run16 := by decide +kernel

private def box17503_12_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram24_run16.bind (run row17503Orientation.signs 5 0x42969276648554a28692))).map Grid.toRows)
private def box17503_12_gram24_run24 : Option (Grid 11) := box17503_12_gram24_run24Rows.map Grid.ofRows
private theorem box17503_12_gram24_run24_eq : (box17503_12_gram24_run16.bind (run row17503Orientation.signs 5 0x42969276648554a28692)) = box17503_12_gram24_run24 := by decide +kernel

private theorem box17503_12_gram24_run : box17503_12_gram23_left.bind (run row17503Orientation.signs 29 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a042802180421087a1a081408180312180) = box17503_12_gram24_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a042802180421087a1a081408180312180 box17503_12_gram24_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a0 box17503_12_gram24_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x42969276648554a286926592958292a182a1a281728142802180 box17503_12_gram24_run16_eq (box17503_12_gram24_run24_eq)))

def box17503_12_gram24 : Tree 11 := .close 29 0x42969276648554a286926592958292a182a1a28172814280218082a5a285a984918482a18271a24184a042802180421087a1a081408180312180
private theorem box17503_12_gram24_checked : box17503_12_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram24_run (by decide +kernel)

private def box17503_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram23_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0a9802180918474a17481a08140818031))).map Grid.toRows)
private def box17503_12_gram25_run0 : Option (Grid 11) := box17503_12_gram25_run0Rows.map Grid.ofRows
private theorem box17503_12_gram25_run0_eq : (box17503_12_gram23_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0a9802180918474a17481a08140818031)) = box17503_12_gram25_run0 := by decide +kernel

private def box17503_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram25_run0.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0))).map Grid.toRows)
private def box17503_12_gram25_run8 : Option (Grid 11) := box17503_12_gram25_run8Rows.map Grid.ofRows
private theorem box17503_12_gram25_run8_eq : (box17503_12_gram25_run0.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0)) = box17503_12_gram25_run8 := by decide +kernel

private def box17503_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram25_run8.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254))).map Grid.toRows)
private def box17503_12_gram25_run16 : Option (Grid 11) := box17503_12_gram25_run16Rows.map Grid.ofRows
private theorem box17503_12_gram25_run16_eq : (box17503_12_gram25_run8.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254)) = box17503_12_gram25_run16 := by decide +kernel

private def box17503_12_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram25_run16.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a2858254))).map Grid.toRows)
private def box17503_12_gram25_run24 : Option (Grid 11) := box17503_12_gram25_run24Rows.map Grid.ofRows
private theorem box17503_12_gram25_run24_eq : (box17503_12_gram25_run16.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a2858254)) = box17503_12_gram25_run24 := by decide +kernel

private def box17503_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram25_run24.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5))).map Grid.toRows)
private def box17503_12_gram25_run32 : Option (Grid 11) := box17503_12_gram25_run32Rows.map Grid.ofRows
private theorem box17503_12_gram25_run32_eq : (box17503_12_gram25_run24.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a121808240427682a5)) = box17503_12_gram25_run32 := by decide +kernel

private def box17503_12_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram25_run32.bind (run row17503Orientation.signs 2 0x862082a5))).map Grid.toRows)
private def box17503_12_gram25_run40 : Option (Grid 11) := box17503_12_gram25_run40Rows.map Grid.ofRows
private theorem box17503_12_gram25_run40_eq : (box17503_12_gram25_run32.bind (run row17503Orientation.signs 2 0x862082a5)) = box17503_12_gram25_run40 := by decide +kernel

private theorem box17503_12_gram25_run : box17503_12_gram23_right.bind (run row17503Orientation.signs 42 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0a9802180918474a17481a08140818031) = box17503_12_gram25_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0a9802180918474a17481a08140818031 box17503_12_gram25_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0 box17503_12_gram25_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254 box17503_12_gram25_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a2858254 box17503_12_gram25_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x862082a5a2856084869292a121808240427682a5 box17503_12_gram25_run32_eq (box17503_12_gram25_run40_eq)))))

def box17503_12_gram25 : Tree 11 := .close 42 0x862082a5a2856084869292a121808240427682a5a28572a182a064a9729682a5a285825492a1a9804280218082a5a28590848254908184a042804210918490a1a04184a0a9802180918474a17481a08140818031
private theorem box17503_12_gram25_checked : box17503_12_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram25_run (by decide +kernel)

def box17503_12_gram23 : Tree 11 := .split 1 0x84a0 1 8 (79149352817838) box17503_12_gram24 box17503_12_gram25
private theorem box17503_12_gram23_checked : box17503_12_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram23_run box17503_12_gram23_left_eq box17503_12_gram23_right_eq box17503_12_gram24_checked box17503_12_gram25_checked

private theorem box17503_12_gram26_run : box17503_12_gram22_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram22_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram22_right

private def box17503_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram22_right 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram26_left : Option (Grid 11) := box17503_12_gram26_leftRows.map Grid.ofRows
private theorem box17503_12_gram26_left_eq : splitChild? row17503Orientation.signs box17503_12_gram22_right 0 0 1 8 (79149352817838) false = box17503_12_gram26_left := by decide +kernel

private def box17503_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram22_right 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram26_right : Option (Grid 11) := box17503_12_gram26_rightRows.map Grid.ofRows
private theorem box17503_12_gram26_right_eq : splitChild? row17503Orientation.signs box17503_12_gram22_right 0 0 1 8 (79149352817838) true = box17503_12_gram26_right := by decide +kernel

private def box17503_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram26_left.bind (run row17503Orientation.signs 8 0xa8212180812021a882a5a28582a180312180))).map Grid.toRows)
private def box17503_12_gram27_run0 : Option (Grid 11) := box17503_12_gram27_run0Rows.map Grid.ofRows
private theorem box17503_12_gram27_run0_eq : (box17503_12_gram26_left.bind (run row17503Orientation.signs 8 0xa8212180812021a882a5a28582a180312180)) = box17503_12_gram27_run0 := by decide +kernel

private def box17503_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram27_run0.bind (run row17503Orientation.signs 1 0xa821))).map Grid.toRows)
private def box17503_12_gram27_run8 : Option (Grid 11) := box17503_12_gram27_run8Rows.map Grid.ofRows
private theorem box17503_12_gram27_run8_eq : (box17503_12_gram27_run0.bind (run row17503Orientation.signs 1 0xa821)) = box17503_12_gram27_run8 := by decide +kernel

private theorem box17503_12_gram27_run : box17503_12_gram26_left.bind (run row17503Orientation.signs 9 0xa8212180812021a882a5a28582a180312180) = box17503_12_gram27_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa8212180812021a882a5a28582a180312180 box17503_12_gram27_run0_eq (box17503_12_gram27_run8_eq)

def box17503_12_gram27 : Tree 11 := .close 9 0xa8212180812021a882a5a28582a180312180
private theorem box17503_12_gram27_checked : box17503_12_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram27_run (by decide +kernel)

private def box17503_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram26_right.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a9804280421032109184908484a02180a08140818031))).map Grid.toRows)
private def box17503_12_gram28_run0 : Option (Grid 11) := box17503_12_gram28_run0Rows.map Grid.ofRows
private theorem box17503_12_gram28_run0_eq : (box17503_12_gram26_right.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a9804280421032109184908484a02180a08140818031)) = box17503_12_gram28_run0 := by decide +kernel

private def box17503_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram28_run0.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a98042804210))).map Grid.toRows)
private def box17503_12_gram28_run8 : Option (Grid 11) := box17503_12_gram28_run8Rows.map Grid.ofRows
private theorem box17503_12_gram28_run8_eq : (box17503_12_gram28_run0.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a98042804210)) = box17503_12_gram28_run8 := by decide +kernel

private def box17503_12_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram28_run8.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a02180))).map Grid.toRows)
private def box17503_12_gram28_run16 : Option (Grid 11) := box17503_12_gram28_run16Rows.map Grid.ofRows
private theorem box17503_12_gram28_run16_eq : (box17503_12_gram28_run8.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a02180)) = box17503_12_gram28_run16 := by decide +kernel

private def box17503_12_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram28_run16.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0))).map Grid.toRows)
private def box17503_12_gram28_run24 : Option (Grid 11) := box17503_12_gram28_run24Rows.map Grid.ofRows
private theorem box17503_12_gram28_run24_eq : (box17503_12_gram28_run16.bind (run row17503Orientation.signs 8 0x806486926082607292a172a170a1408184a082a021a0)) = box17503_12_gram28_run24 := by decide +kernel

private def box17503_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram28_run24.bind (run row17503Orientation.signs 3 0x806486926082))).map Grid.toRows)
private def box17503_12_gram28_run32 : Option (Grid 11) := box17503_12_gram28_run32Rows.map Grid.ofRows
private theorem box17503_12_gram28_run32_eq : (box17503_12_gram28_run24.bind (run row17503Orientation.signs 3 0x806486926082)) = box17503_12_gram28_run32 := by decide +kernel

private theorem box17503_12_gram28_run : box17503_12_gram26_right.bind (run row17503Orientation.signs 35 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a9804280421032109184908484a02180a08140818031) = box17503_12_gram28_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a9804280421032109184908484a02180a08140818031 box17503_12_gram28_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a98042804210 box17503_12_gram28_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a02180 box17503_12_gram28_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x806486926082607292a172a170a1408184a082a021a0 box17503_12_gram28_run24_eq (box17503_12_gram28_run32_eq))))

def box17503_12_gram28 : Tree 11 := .close 35 0x806486926082607292a172a170a1408184a082a021a0a980729682a5a285a08292a182a0218082a5a28582a1a2418231a9804280421032109184908484a02180a08140818031
private theorem box17503_12_gram28_checked : box17503_12_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram28_run (by decide +kernel)

def box17503_12_gram26 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram27 box17503_12_gram28
private theorem box17503_12_gram26_checked : box17503_12_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram26_run box17503_12_gram26_left_eq box17503_12_gram26_right_eq box17503_12_gram27_checked box17503_12_gram28_checked

def box17503_12_gram22 : Tree 11 := .split 4 0x4081a041904184a1 8 10 (-174951694146126) box17503_12_gram23 box17503_12_gram26
private theorem box17503_12_gram22_checked : box17503_12_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram22_run box17503_12_gram22_left_eq box17503_12_gram22_right_eq box17503_12_gram23_checked box17503_12_gram26_checked

def box17503_12_gram16 : Tree 11 := .split 3 0x408184a18031 1 10 (75534551577465) box17503_12_gram17 box17503_12_gram22
private theorem box17503_12_gram16_checked : box17503_12_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram16_run box17503_12_gram16_left_eq box17503_12_gram16_right_eq box17503_12_gram17_checked box17503_12_gram22_checked

def box17503_12_gram10 : Tree 11 := .split 7 0x82a5a28582a5a28582a5a28582a5 1 8 (55018027423748) box17503_12_gram11 box17503_12_gram16
private theorem box17503_12_gram10_checked : box17503_12_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram10_run box17503_12_gram10_left_eq box17503_12_gram10_right_eq box17503_12_gram11_checked box17503_12_gram16_checked

private theorem box17503_12_gram29_run : box17503_12_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram9_right

private def box17503_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram9_right 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram29_left : Option (Grid 11) := box17503_12_gram29_leftRows.map Grid.ofRows
private theorem box17503_12_gram29_left_eq : splitChild? row17503Orientation.signs box17503_12_gram9_right 0 0 1 8 (55018027423748) false = box17503_12_gram29_left := by decide +kernel

private def box17503_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram9_right 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram29_right : Option (Grid 11) := box17503_12_gram29_rightRows.map Grid.ofRows
private theorem box17503_12_gram29_right_eq : splitChild? row17503Orientation.signs box17503_12_gram9_right 0 0 1 8 (55018027423748) true = box17503_12_gram29_right := by decide +kernel

private def box17503_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram29_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_12_gram30_run0 : Option (Grid 11) := box17503_12_gram30_run0Rows.map Grid.ofRows
private theorem box17503_12_gram30_run0_eq : (box17503_12_gram29_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_12_gram30_run0 := by decide +kernel

private theorem box17503_12_gram30_run : box17503_12_gram29_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_12_gram30_run0 :=
  box17503_12_gram30_run0_eq

def box17503_12_gram30 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_12_gram30_checked : box17503_12_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram30_run (by decide +kernel)

private def box17503_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram29_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_12_gram31_run0 : Option (Grid 11) := box17503_12_gram31_run0Rows.map Grid.ofRows
private theorem box17503_12_gram31_run0_eq : (box17503_12_gram29_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_12_gram31_run0 := by decide +kernel

private theorem box17503_12_gram31_run : box17503_12_gram29_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_12_gram31_run0 :=
  box17503_12_gram31_run0_eq

private def box17503_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram31_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
private def box17503_12_gram31_left : Option (Grid 11) := box17503_12_gram31_leftRows.map Grid.ofRows
private theorem box17503_12_gram31_left_eq : splitChild? row17503Orientation.signs box17503_12_gram31_run0 0 0 1 10 (75534551577465) false = box17503_12_gram31_left := by decide +kernel

private def box17503_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram31_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
private def box17503_12_gram31_right : Option (Grid 11) := box17503_12_gram31_rightRows.map Grid.ofRows
private theorem box17503_12_gram31_right_eq : splitChild? row17503Orientation.signs box17503_12_gram31_run0 0 0 1 10 (75534551577465) true = box17503_12_gram31_right := by decide +kernel

private theorem box17503_12_gram32_run : box17503_12_gram31_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram31_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram31_left

private def box17503_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram31_left 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram32_left : Option (Grid 11) := box17503_12_gram32_leftRows.map Grid.ofRows
private theorem box17503_12_gram32_left_eq : splitChild? row17503Orientation.signs box17503_12_gram31_left 0 0 8 10 (-125243122861796) false = box17503_12_gram32_left := by decide +kernel

private def box17503_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram31_left 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram32_right : Option (Grid 11) := box17503_12_gram32_rightRows.map Grid.ofRows
private theorem box17503_12_gram32_right_eq : splitChild? row17503Orientation.signs box17503_12_gram31_left 0 0 8 10 (-125243122861796) true = box17503_12_gram32_right := by decide +kernel

private def box17503_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram32_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_12_gram33_run0 : Option (Grid 11) := box17503_12_gram33_run0Rows.map Grid.ofRows
private theorem box17503_12_gram33_run0_eq : (box17503_12_gram32_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_12_gram33_run0 := by decide +kernel

private theorem box17503_12_gram33_run : box17503_12_gram32_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_12_gram33_run0 :=
  box17503_12_gram33_run0_eq

def box17503_12_gram33 : Tree 11 := .close 2 0x817387a1
private theorem box17503_12_gram33_checked : box17503_12_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram33_run (by decide +kernel)

private def box17503_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram32_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram34_run0 : Option (Grid 11) := box17503_12_gram34_run0Rows.map Grid.ofRows
private theorem box17503_12_gram34_run0_eq : (box17503_12_gram32_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram34_run0 := by decide +kernel

private theorem box17503_12_gram34_run : box17503_12_gram32_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram34_run0 :=
  box17503_12_gram34_run0_eq

def box17503_12_gram34 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram34_checked : box17503_12_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram34_run (by decide +kernel)

def box17503_12_gram32 : Tree 11 := .split 0 0x0 8 10 (-125243122861796) box17503_12_gram33 box17503_12_gram34
private theorem box17503_12_gram32_checked : box17503_12_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram32_run box17503_12_gram32_left_eq box17503_12_gram32_right_eq box17503_12_gram33_checked box17503_12_gram34_checked

private def box17503_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram31_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram35_run0 : Option (Grid 11) := box17503_12_gram35_run0Rows.map Grid.ofRows
private theorem box17503_12_gram35_run0_eq : (box17503_12_gram31_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram35_run0 := by decide +kernel

private theorem box17503_12_gram35_run : box17503_12_gram31_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram35_run0 :=
  box17503_12_gram35_run0_eq

private def box17503_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram35_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram35_left : Option (Grid 11) := box17503_12_gram35_leftRows.map Grid.ofRows
private theorem box17503_12_gram35_left_eq : splitChild? row17503Orientation.signs box17503_12_gram35_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram35_left := by decide +kernel

private def box17503_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram35_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram35_right : Option (Grid 11) := box17503_12_gram35_rightRows.map Grid.ofRows
private theorem box17503_12_gram35_right_eq : splitChild? row17503Orientation.signs box17503_12_gram35_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram35_right := by decide +kernel

private def box17503_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram35_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_12_gram36_run0 : Option (Grid 11) := box17503_12_gram36_run0Rows.map Grid.ofRows
private theorem box17503_12_gram36_run0_eq : (box17503_12_gram35_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_12_gram36_run0 := by decide +kernel

private theorem box17503_12_gram36_run : box17503_12_gram35_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_12_gram36_run0 :=
  box17503_12_gram36_run0_eq

private def box17503_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram36_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram36_left : Option (Grid 11) := box17503_12_gram36_leftRows.map Grid.ofRows
private theorem box17503_12_gram36_left_eq : splitChild? row17503Orientation.signs box17503_12_gram36_run0 0 0 1 8 (79149352817838) false = box17503_12_gram36_left := by decide +kernel

private def box17503_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram36_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram36_right : Option (Grid 11) := box17503_12_gram36_rightRows.map Grid.ofRows
private theorem box17503_12_gram36_right_eq : splitChild? row17503Orientation.signs box17503_12_gram36_run0 0 0 1 8 (79149352817838) true = box17503_12_gram36_right := by decide +kernel

private def box17503_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram36_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_12_gram37_run0 : Option (Grid 11) := box17503_12_gram37_run0Rows.map Grid.ofRows
private theorem box17503_12_gram37_run0_eq : (box17503_12_gram36_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_12_gram37_run0 := by decide +kernel

private theorem box17503_12_gram37_run : box17503_12_gram36_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_12_gram37_run0 :=
  box17503_12_gram37_run0_eq

def box17503_12_gram37 : Tree 11 := .close 2 0x87a18731
private theorem box17503_12_gram37_checked : box17503_12_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram37_run (by decide +kernel)

private def box17503_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram36_right.bind (run row17503Orientation.signs 5 0x408184a084a1a0818031))).map Grid.toRows)
private def box17503_12_gram38_run0 : Option (Grid 11) := box17503_12_gram38_run0Rows.map Grid.ofRows
private theorem box17503_12_gram38_run0_eq : (box17503_12_gram36_right.bind (run row17503Orientation.signs 5 0x408184a084a1a0818031)) = box17503_12_gram38_run0 := by decide +kernel

private theorem box17503_12_gram38_run : box17503_12_gram36_right.bind (run row17503Orientation.signs 5 0x408184a084a1a0818031) = box17503_12_gram38_run0 :=
  box17503_12_gram38_run0_eq

private def box17503_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram38_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram38_left : Option (Grid 11) := box17503_12_gram38_leftRows.map Grid.ofRows
private theorem box17503_12_gram38_left_eq : splitChild? row17503Orientation.signs box17503_12_gram38_run0 0 0 1 10 (87961694398547) false = box17503_12_gram38_left := by decide +kernel

private def box17503_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram38_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram38_right : Option (Grid 11) := box17503_12_gram38_rightRows.map Grid.ofRows
private theorem box17503_12_gram38_right_eq : splitChild? row17503Orientation.signs box17503_12_gram38_run0 0 0 1 10 (87961694398547) true = box17503_12_gram38_right := by decide +kernel

private def box17503_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram38_left.bind (run row17503Orientation.signs 8 0x8052803182a050a8a087a2857083817350a287a182a1a081))).map Grid.toRows)
private def box17503_12_gram39_run0 : Option (Grid 11) := box17503_12_gram39_run0Rows.map Grid.ofRows
private theorem box17503_12_gram39_run0_eq : (box17503_12_gram38_left.bind (run row17503Orientation.signs 8 0x8052803182a050a8a087a2857083817350a287a182a1a081)) = box17503_12_gram39_run0 := by decide +kernel

private def box17503_12_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram39_run0.bind (run row17503Orientation.signs 4 0x8052803182a050a8))).map Grid.toRows)
private def box17503_12_gram39_run8 : Option (Grid 11) := box17503_12_gram39_run8Rows.map Grid.ofRows
private theorem box17503_12_gram39_run8_eq : (box17503_12_gram39_run0.bind (run row17503Orientation.signs 4 0x8052803182a050a8)) = box17503_12_gram39_run8 := by decide +kernel

private theorem box17503_12_gram39_run : box17503_12_gram38_left.bind (run row17503Orientation.signs 12 0x8052803182a050a8a087a2857083817350a287a182a1a081) = box17503_12_gram39_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8052803182a050a8a087a2857083817350a287a182a1a081 box17503_12_gram39_run0_eq (box17503_12_gram39_run8_eq)

def box17503_12_gram39 : Tree 11 := .close 12 0x8052803182a050a8a087a2857083817350a287a182a1a081
private theorem box17503_12_gram39_checked : box17503_12_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram39_run (by decide +kernel)

private def box17503_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram38_right.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731703184a075a851a8a0877183708387a1))).map Grid.toRows)
private def box17503_12_gram40_run0 : Option (Grid 11) := box17503_12_gram40_run0Rows.map Grid.ofRows
private theorem box17503_12_gram40_run0_eq : (box17503_12_gram38_right.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731703184a075a851a8a0877183708387a1)) = box17503_12_gram40_run0 := by decide +kernel

private def box17503_12_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram40_run0.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731))).map Grid.toRows)
private def box17503_12_gram40_run8 : Option (Grid 11) := box17503_12_gram40_run8Rows.map Grid.ofRows
private theorem box17503_12_gram40_run8_eq : (box17503_12_gram40_run0.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731)) = box17503_12_gram40_run8 := by decide +kernel

private def box17503_12_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram40_run8.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0))).map Grid.toRows)
private def box17503_12_gram40_run16 : Option (Grid 11) := box17503_12_gram40_run16Rows.map Grid.ofRows
private theorem box17503_12_gram40_run16_eq : (box17503_12_gram40_run8.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0)) = box17503_12_gram40_run16 := by decide +kernel

private def box17503_12_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram40_run16.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184))).map Grid.toRows)
private def box17503_12_gram40_run24 : Option (Grid 11) := box17503_12_gram40_run24Rows.map Grid.ofRows
private theorem box17503_12_gram40_run24_eq : (box17503_12_gram40_run16.bind (run row17503Orientation.signs 8 0x92a1a291a281a921a980218021308210321021a99276a28572859184)) = box17503_12_gram40_run24 := by decide +kernel

private def box17503_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram40_run24.bind (run row17503Orientation.signs 6 0x92a1a291a281a921a9802180))).map Grid.toRows)
private def box17503_12_gram40_run32 : Option (Grid 11) := box17503_12_gram40_run32Rows.map Grid.ofRows
private theorem box17503_12_gram40_run32_eq : (box17503_12_gram40_run24.bind (run row17503Orientation.signs 6 0x92a1a291a281a921a9802180)) = box17503_12_gram40_run32 := by decide +kernel

private theorem box17503_12_gram40_run : box17503_12_gram38_right.bind (run row17503Orientation.signs 38 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731703184a075a851a8a0877183708387a1) = box17503_12_gram40_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731703184a075a851a8a0877183708387a1 box17503_12_gram40_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731 box17503_12_gram40_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0 box17503_12_gram40_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x92a1a291a281a921a980218021308210321021a99276a28572859184 box17503_12_gram40_run24_eq (box17503_12_gram40_run32_eq))))

def box17503_12_gram40 : Tree 11 := .close 38 0x92a1a291a281a921a980218021308210321021a99276a28572859184908475a182a19781a251904184a021a0a9805187a08791849084408190418731703184a075a851a8a0877183708387a1
private theorem box17503_12_gram40_checked : box17503_12_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram40_run (by decide +kernel)

def box17503_12_gram38 : Tree 11 := .split 5 0x408184a084a1a0818031 1 10 (87961694398547) box17503_12_gram39 box17503_12_gram40
private theorem box17503_12_gram38_checked : box17503_12_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram38_run box17503_12_gram38_left_eq box17503_12_gram38_right_eq box17503_12_gram39_checked box17503_12_gram40_checked

def box17503_12_gram36 : Tree 11 := .split 2 0x82a5a285 1 8 (79149352817838) box17503_12_gram37 box17503_12_gram38
private theorem box17503_12_gram36_checked : box17503_12_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram36_run box17503_12_gram36_left_eq box17503_12_gram36_right_eq box17503_12_gram37_checked box17503_12_gram38_checked

private theorem box17503_12_gram41_run : box17503_12_gram35_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram35_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram35_right

private def box17503_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram35_right 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram41_left : Option (Grid 11) := box17503_12_gram41_leftRows.map Grid.ofRows
private theorem box17503_12_gram41_left_eq : splitChild? row17503Orientation.signs box17503_12_gram35_right 0 0 1 8 (79149352817838) false = box17503_12_gram41_left := by decide +kernel

private def box17503_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram35_right 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram41_right : Option (Grid 11) := box17503_12_gram41_rightRows.map Grid.ofRows
private theorem box17503_12_gram41_right_eq : splitChild? row17503Orientation.signs box17503_12_gram35_right 0 0 1 8 (79149352817838) true = box17503_12_gram41_right := by decide +kernel

private def box17503_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram41_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_12_gram42_run0 : Option (Grid 11) := box17503_12_gram42_run0Rows.map Grid.ofRows
private theorem box17503_12_gram42_run0_eq : (box17503_12_gram41_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_12_gram42_run0 := by decide +kernel

private theorem box17503_12_gram42_run : box17503_12_gram41_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_12_gram42_run0 :=
  box17503_12_gram42_run0_eq

def box17503_12_gram42 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_12_gram42_checked : box17503_12_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram42_run (by decide +kernel)

private def box17503_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram41_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_12_gram43_run0 : Option (Grid 11) := box17503_12_gram43_run0Rows.map Grid.ofRows
private theorem box17503_12_gram43_run0_eq : (box17503_12_gram41_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_12_gram43_run0 := by decide +kernel

private theorem box17503_12_gram43_run : box17503_12_gram41_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_12_gram43_run0 :=
  box17503_12_gram43_run0_eq

def box17503_12_gram43 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_12_gram43_checked : box17503_12_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram43_run (by decide +kernel)

def box17503_12_gram41 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram42 box17503_12_gram43
private theorem box17503_12_gram41_checked : box17503_12_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram41_run box17503_12_gram41_left_eq box17503_12_gram41_right_eq box17503_12_gram42_checked box17503_12_gram43_checked

def box17503_12_gram35 : Tree 11 := .split 1 0xa041 8 10 (-125243122861796) box17503_12_gram36 box17503_12_gram41
private theorem box17503_12_gram35_checked : box17503_12_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram35_run box17503_12_gram35_left_eq box17503_12_gram35_right_eq box17503_12_gram36_checked box17503_12_gram41_checked

def box17503_12_gram31 : Tree 11 := .split 2 0x408184a1 1 10 (75534551577465) box17503_12_gram32 box17503_12_gram35
private theorem box17503_12_gram31_checked : box17503_12_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram31_run box17503_12_gram31_left_eq box17503_12_gram31_right_eq box17503_12_gram32_checked box17503_12_gram35_checked

def box17503_12_gram29 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram30 box17503_12_gram31
private theorem box17503_12_gram29_checked : box17503_12_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram29_run box17503_12_gram29_left_eq box17503_12_gram29_right_eq box17503_12_gram30_checked box17503_12_gram31_checked

def box17503_12_gram9 : Tree 11 := .split 0 0x0 8 10 (-150097408503961) box17503_12_gram10 box17503_12_gram29
private theorem box17503_12_gram9_checked : box17503_12_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram9_run box17503_12_gram9_left_eq box17503_12_gram9_right_eq box17503_12_gram10_checked box17503_12_gram29_checked

def box17503_12_gram3 : Tree 11 := .split 1 0x8731 1 10 (50680265935300) box17503_12_gram4 box17503_12_gram9
theorem box17503_12_gram3_checked : box17503_12_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram3_run box17503_12_gram3_left_eq box17503_12_gram3_right_eq box17503_12_gram4_checked box17503_12_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
