module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_13_gram3_run0 : Option (Grid 11) := box17503_13_gram3_run0Rows.map Grid.ofRows
private theorem box17503_13_gram3_run0_eq : (box17503_13_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_13_gram3_run0 := by decide +kernel

private theorem box17503_13_gram3_run : box17503_13_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_13_gram3_run0 :=
  box17503_13_gram3_run0_eq

private def box17503_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram3_run0 0 0 1 10 (51702171059239) false).map Grid.toRows)
private def box17503_13_gram3_left : Option (Grid 11) := box17503_13_gram3_leftRows.map Grid.ofRows
private theorem box17503_13_gram3_left_eq : splitChild? row17503Orientation.signs box17503_13_gram3_run0 0 0 1 10 (51702171059239) false = box17503_13_gram3_left := by decide +kernel

private def box17503_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram3_run0 0 0 1 10 (51702171059239) true).map Grid.toRows)
private def box17503_13_gram3_right : Option (Grid 11) := box17503_13_gram3_rightRows.map Grid.ofRows
private theorem box17503_13_gram3_right_eq : splitChild? row17503Orientation.signs box17503_13_gram3_run0 0 0 1 10 (51702171059239) true = box17503_13_gram3_right := by decide +kernel

private def box17503_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram3_left.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_13_gram4_run0 : Option (Grid 11) := box17503_13_gram4_run0Rows.map Grid.ofRows
private theorem box17503_13_gram4_run0_eq : (box17503_13_gram3_left.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_13_gram4_run0 := by decide +kernel

private theorem box17503_13_gram4_run : box17503_13_gram3_left.bind (run row17503Orientation.signs 1 0x42a1) = box17503_13_gram4_run0 :=
  box17503_13_gram4_run0_eq

private def box17503_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram4_run0 0 0 8 10 (-150724620255938) false).map Grid.toRows)
private def box17503_13_gram4_left : Option (Grid 11) := box17503_13_gram4_leftRows.map Grid.ofRows
private theorem box17503_13_gram4_left_eq : splitChild? row17503Orientation.signs box17503_13_gram4_run0 0 0 8 10 (-150724620255938) false = box17503_13_gram4_left := by decide +kernel

private def box17503_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram4_run0 0 0 8 10 (-150724620255938) true).map Grid.toRows)
private def box17503_13_gram4_right : Option (Grid 11) := box17503_13_gram4_rightRows.map Grid.ofRows
private theorem box17503_13_gram4_right_eq : splitChild? row17503Orientation.signs box17503_13_gram4_run0 0 0 8 10 (-150724620255938) true = box17503_13_gram4_right := by decide +kernel

private def box17503_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram4_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_13_gram5_run0 : Option (Grid 11) := box17503_13_gram5_run0Rows.map Grid.ofRows
private theorem box17503_13_gram5_run0_eq : (box17503_13_gram4_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram5_run0 := by decide +kernel

private theorem box17503_13_gram5_run : box17503_13_gram4_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_13_gram5_run0 :=
  box17503_13_gram5_run0_eq

private def box17503_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram5_run0 0 0 1 8 (60220638856315) false).map Grid.toRows)
private def box17503_13_gram5_left : Option (Grid 11) := box17503_13_gram5_leftRows.map Grid.ofRows
private theorem box17503_13_gram5_left_eq : splitChild? row17503Orientation.signs box17503_13_gram5_run0 0 0 1 8 (60220638856315) false = box17503_13_gram5_left := by decide +kernel

private def box17503_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram5_run0 0 0 1 8 (60220638856315) true).map Grid.toRows)
private def box17503_13_gram5_right : Option (Grid 11) := box17503_13_gram5_rightRows.map Grid.ofRows
private theorem box17503_13_gram5_right_eq : splitChild? row17503Orientation.signs box17503_13_gram5_run0 0 0 1 8 (60220638856315) true = box17503_13_gram5_right := by decide +kernel

private def box17503_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_13_gram6_run0 : Option (Grid 11) := box17503_13_gram6_run0Rows.map Grid.ofRows
private theorem box17503_13_gram6_run0_eq : (box17503_13_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_13_gram6_run0 := by decide +kernel

private theorem box17503_13_gram6_run : box17503_13_gram5_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_13_gram6_run0 :=
  box17503_13_gram6_run0_eq

def box17503_13_gram6 : Tree 11 := .close 2 0x87a18731
private theorem box17503_13_gram6_checked : box17503_13_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram6_run (by decide +kernel)

private def box17503_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram5_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281218082a5a28582a182a5a28597a18240421091a4a98484a140818031))).map Grid.toRows)
private def box17503_13_gram7_run0 : Option (Grid 11) := box17503_13_gram7_run0Rows.map Grid.ofRows
private theorem box17503_13_gram7_run0_eq : (box17503_13_gram5_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281218082a5a28582a182a5a28597a18240421091a4a98484a140818031)) = box17503_13_gram7_run0 := by decide +kernel

private def box17503_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram7_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281218082a5a28582a182a5a285))).map Grid.toRows)
private def box17503_13_gram7_run8 : Option (Grid 11) := box17503_13_gram7_run8Rows.map Grid.ofRows
private theorem box17503_13_gram7_run8_eq : (box17503_13_gram7_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a281218082a5a28582a182a5a285)) = box17503_13_gram7_run8 := by decide +kernel

private def box17503_13_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram7_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_13_gram7_run16 : Option (Grid 11) := box17503_13_gram7_run16Rows.map Grid.ofRows
private theorem box17503_13_gram7_run16_eq : (box17503_13_gram7_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_13_gram7_run16 := by decide +kernel

private theorem box17503_13_gram7_run : box17503_13_gram5_right.bind (run row17503Orientation.signs 20 0x21a77296a28592a182a1a281218082a5a28582a182a5a28597a18240421091a4a98484a140818031) = box17503_13_gram7_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592a182a1a281218082a5a28582a182a5a28597a18240421091a4a98484a140818031 box17503_13_gram7_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a182a1a281218082a5a28582a182a5a285 box17503_13_gram7_run8_eq (box17503_13_gram7_run16_eq))

def box17503_13_gram7 : Tree 11 := .close 20 0x21a77296a28592a182a1a281218082a5a28582a182a5a28597a18240421091a4a98484a140818031
private theorem box17503_13_gram7_checked : box17503_13_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram7_run (by decide +kernel)

def box17503_13_gram5 : Tree 11 := .split 1 0x84a1 1 8 (60220638856315) box17503_13_gram6 box17503_13_gram7
private theorem box17503_13_gram5_checked : box17503_13_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram5_run box17503_13_gram5_left_eq box17503_13_gram5_right_eq box17503_13_gram6_checked box17503_13_gram7_checked

private def box17503_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_13_gram8_run0 : Option (Grid 11) := box17503_13_gram8_run0Rows.map Grid.ofRows
private theorem box17503_13_gram8_run0_eq : (box17503_13_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_13_gram8_run0 := by decide +kernel

private theorem box17503_13_gram8_run : box17503_13_gram4_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_13_gram8_run0 :=
  box17503_13_gram8_run0_eq

def box17503_13_gram8 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_13_gram8_checked : box17503_13_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram8_run (by decide +kernel)

def box17503_13_gram4 : Tree 11 := .split 1 0x42a1 8 10 (-150724620255938) box17503_13_gram5 box17503_13_gram8
private theorem box17503_13_gram4_checked : box17503_13_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram4_run box17503_13_gram4_left_eq box17503_13_gram4_right_eq box17503_13_gram5_checked box17503_13_gram8_checked

private theorem box17503_13_gram9_run : box17503_13_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram3_right

private def box17503_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram3_right 0 0 8 10 (-150724620255938) false).map Grid.toRows)
private def box17503_13_gram9_left : Option (Grid 11) := box17503_13_gram9_leftRows.map Grid.ofRows
private theorem box17503_13_gram9_left_eq : splitChild? row17503Orientation.signs box17503_13_gram3_right 0 0 8 10 (-150724620255938) false = box17503_13_gram9_left := by decide +kernel

private def box17503_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram3_right 0 0 8 10 (-150724620255938) true).map Grid.toRows)
private def box17503_13_gram9_right : Option (Grid 11) := box17503_13_gram9_rightRows.map Grid.ofRows
private theorem box17503_13_gram9_right_eq : splitChild? row17503Orientation.signs box17503_13_gram3_right 0 0 8 10 (-150724620255938) true = box17503_13_gram9_right := by decide +kernel

private def box17503_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_13_gram10_run0 : Option (Grid 11) := box17503_13_gram10_run0Rows.map Grid.ofRows
private theorem box17503_13_gram10_run0_eq : (box17503_13_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5)) = box17503_13_gram10_run0 := by decide +kernel

private theorem box17503_13_gram10_run : box17503_13_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5) = box17503_13_gram10_run0 :=
  box17503_13_gram10_run0_eq

private def box17503_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram10_run0 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram10_left : Option (Grid 11) := box17503_13_gram10_leftRows.map Grid.ofRows
private theorem box17503_13_gram10_left_eq : splitChild? row17503Orientation.signs box17503_13_gram10_run0 0 0 1 8 (55969914769670) false = box17503_13_gram10_left := by decide +kernel

private def box17503_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram10_run0 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram10_right : Option (Grid 11) := box17503_13_gram10_rightRows.map Grid.ofRows
private theorem box17503_13_gram10_right_eq : splitChild? row17503Orientation.signs box17503_13_gram10_run0 0 0 1 8 (55969914769670) true = box17503_13_gram10_right := by decide +kernel

private def box17503_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram10_left.bind (run row17503Orientation.signs 7 0xa081a041408184a1708187312180))).map Grid.toRows)
private def box17503_13_gram11_run0 : Option (Grid 11) := box17503_13_gram11_run0Rows.map Grid.ofRows
private theorem box17503_13_gram11_run0_eq : (box17503_13_gram10_left.bind (run row17503Orientation.signs 7 0xa081a041408184a1708187312180)) = box17503_13_gram11_run0 := by decide +kernel

private theorem box17503_13_gram11_run : box17503_13_gram10_left.bind (run row17503Orientation.signs 7 0xa081a041408184a1708187312180) = box17503_13_gram11_run0 :=
  box17503_13_gram11_run0_eq

private def box17503_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram11_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram11_left : Option (Grid 11) := box17503_13_gram11_leftRows.map Grid.ofRows
private theorem box17503_13_gram11_left_eq : splitChild? row17503Orientation.signs box17503_13_gram11_run0 0 0 1 10 (76457783358413) false = box17503_13_gram11_left := by decide +kernel

private def box17503_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram11_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram11_right : Option (Grid 11) := box17503_13_gram11_rightRows.map Grid.ofRows
private theorem box17503_13_gram11_right_eq : splitChild? row17503Orientation.signs box17503_13_gram11_run0 0 0 1 10 (76457783358413) true = box17503_13_gram11_right := by decide +kernel

private def box17503_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram11_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_13_gram12_run0 : Option (Grid 11) := box17503_13_gram12_run0Rows.map Grid.ofRows
private theorem box17503_13_gram12_run0_eq : (box17503_13_gram11_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_13_gram12_run0 := by decide +kernel

private theorem box17503_13_gram12_run : box17503_13_gram11_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_13_gram12_run0 :=
  box17503_13_gram12_run0_eq

def box17503_13_gram12 : Tree 11 := .close 1 0x87a1
private theorem box17503_13_gram12_checked : box17503_13_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram12_run (by decide +kernel)

private def box17503_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram11_right.bind (run row17503Orientation.signs 5 0x42a04210408184a1a041))).map Grid.toRows)
private def box17503_13_gram13_run0 : Option (Grid 11) := box17503_13_gram13_run0Rows.map Grid.ofRows
private theorem box17503_13_gram13_run0_eq : (box17503_13_gram11_right.bind (run row17503Orientation.signs 5 0x42a04210408184a1a041)) = box17503_13_gram13_run0 := by decide +kernel

private theorem box17503_13_gram13_run : box17503_13_gram11_right.bind (run row17503Orientation.signs 5 0x42a04210408184a1a041) = box17503_13_gram13_run0 :=
  box17503_13_gram13_run0_eq

private def box17503_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram13_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram13_left : Option (Grid 11) := box17503_13_gram13_leftRows.map Grid.ofRows
private theorem box17503_13_gram13_left_eq : splitChild? row17503Orientation.signs box17503_13_gram13_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram13_left := by decide +kernel

private def box17503_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram13_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram13_right : Option (Grid 11) := box17503_13_gram13_rightRows.map Grid.ofRows
private theorem box17503_13_gram13_right_eq : splitChild? row17503Orientation.signs box17503_13_gram13_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram13_right := by decide +kernel

private def box17503_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram13_left.bind (run row17503Orientation.signs 8 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285825471838173807387a14281408184a0))).map Grid.toRows)
private def box17503_13_gram14_run0 : Option (Grid 11) := box17503_13_gram14_run0Rows.map Grid.ofRows
private theorem box17503_13_gram14_run0_eq : (box17503_13_gram13_left.bind (run row17503Orientation.signs 8 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285825471838173807387a14281408184a0)) = box17503_13_gram14_run0 := by decide +kernel

private def box17503_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram14_run0.bind (run row17503Orientation.signs 8 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285))).map Grid.toRows)
private def box17503_13_gram14_run8 : Option (Grid 11) := box17503_13_gram14_run8Rows.map Grid.ofRows
private theorem box17503_13_gram14_run8_eq : (box17503_13_gram14_run0.bind (run row17503Orientation.signs 8 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285)) = box17503_13_gram14_run8 := by decide +kernel

private def box17503_13_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram14_run8.bind (run row17503Orientation.signs 8 0x20855084807354a250a282a1a281a08187317031))).map Grid.toRows)
private def box17503_13_gram14_run16 : Option (Grid 11) := box17503_13_gram14_run16Rows.map Grid.ofRows
private theorem box17503_13_gram14_run16_eq : (box17503_13_gram14_run8.bind (run row17503Orientation.signs 8 0x20855084807354a250a282a1a281a08187317031)) = box17503_13_gram14_run16 := by decide +kernel

private def box17503_13_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram14_run16.bind (run row17503Orientation.signs 2 0x20855084))).map Grid.toRows)
private def box17503_13_gram14_run24 : Option (Grid 11) := box17503_13_gram14_run24Rows.map Grid.ofRows
private theorem box17503_13_gram14_run24_eq : (box17503_13_gram14_run16.bind (run row17503Orientation.signs 2 0x20855084)) = box17503_13_gram14_run24 := by decide +kernel

private theorem box17503_13_gram14_run : box17503_13_gram13_left.bind (run row17503Orientation.signs 26 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285825471838173807387a14281408184a0) = box17503_13_gram14_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285825471838173807387a14281408184a0 box17503_13_gram14_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285 box17503_13_gram14_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x20855084807354a250a282a1a281a08187317031 box17503_13_gram14_run16_eq (box17503_13_gram14_run24_eq)))

def box17503_13_gram14 : Tree 11 := .close 26 0x20855084807354a250a282a1a281a0818731703184a042a0428021808240a08782a5a285825471838173807387a14281408184a0
private theorem box17503_13_gram14_checked : box17503_13_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram14_run (by decide +kernel)

private def box17503_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram13_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_13_gram15_run0 : Option (Grid 11) := box17503_13_gram15_run0Rows.map Grid.ofRows
private theorem box17503_13_gram15_run0_eq : (box17503_13_gram13_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_13_gram15_run0 := by decide +kernel

private theorem box17503_13_gram15_run : box17503_13_gram13_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_13_gram15_run0 :=
  box17503_13_gram15_run0_eq

def box17503_13_gram15 : Tree 11 := .close 1 0x87a1
private theorem box17503_13_gram15_checked : box17503_13_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram15_run (by decide +kernel)

def box17503_13_gram13 : Tree 11 := .split 5 0x42a04210408184a1a041 8 10 (-175480232555113) box17503_13_gram14 box17503_13_gram15
private theorem box17503_13_gram13_checked : box17503_13_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram13_run box17503_13_gram13_left_eq box17503_13_gram13_right_eq box17503_13_gram14_checked box17503_13_gram15_checked

def box17503_13_gram11 : Tree 11 := .split 7 0xa081a041408184a1708187312180 1 10 (76457783358413) box17503_13_gram12 box17503_13_gram13
private theorem box17503_13_gram11_checked : box17503_13_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram11_run box17503_13_gram11_left_eq box17503_13_gram11_right_eq box17503_13_gram12_checked box17503_13_gram13_checked

private def box17503_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_13_gram16_run0 : Option (Grid 11) := box17503_13_gram16_run0Rows.map Grid.ofRows
private theorem box17503_13_gram16_run0_eq : (box17503_13_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_13_gram16_run0 := by decide +kernel

private theorem box17503_13_gram16_run : box17503_13_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_13_gram16_run0 :=
  box17503_13_gram16_run0_eq

private def box17503_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram16_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram16_left : Option (Grid 11) := box17503_13_gram16_leftRows.map Grid.ofRows
private theorem box17503_13_gram16_left_eq : splitChild? row17503Orientation.signs box17503_13_gram16_run0 0 0 1 10 (76457783358413) false = box17503_13_gram16_left := by decide +kernel

private def box17503_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram16_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram16_right : Option (Grid 11) := box17503_13_gram16_rightRows.map Grid.ofRows
private theorem box17503_13_gram16_right_eq : splitChild? row17503Orientation.signs box17503_13_gram16_run0 0 0 1 10 (76457783358413) true = box17503_13_gram16_right := by decide +kernel

private def box17503_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram16_left.bind (run row17503Orientation.signs 2 0xa0419041))).map Grid.toRows)
private def box17503_13_gram17_run0 : Option (Grid 11) := box17503_13_gram17_run0Rows.map Grid.ofRows
private theorem box17503_13_gram17_run0_eq : (box17503_13_gram16_left.bind (run row17503Orientation.signs 2 0xa0419041)) = box17503_13_gram17_run0 := by decide +kernel

private theorem box17503_13_gram17_run : box17503_13_gram16_left.bind (run row17503Orientation.signs 2 0xa0419041) = box17503_13_gram17_run0 :=
  box17503_13_gram17_run0_eq

private def box17503_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram17_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram17_left : Option (Grid 11) := box17503_13_gram17_leftRows.map Grid.ofRows
private theorem box17503_13_gram17_left_eq : splitChild? row17503Orientation.signs box17503_13_gram17_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram17_left := by decide +kernel

private def box17503_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram17_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram17_right : Option (Grid 11) := box17503_13_gram17_rightRows.map Grid.ofRows
private theorem box17503_13_gram17_right_eq : splitChild? row17503Orientation.signs box17503_13_gram17_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram17_right := by decide +kernel

private theorem box17503_13_gram18_run : box17503_13_gram17_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram17_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram17_left

private def box17503_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram17_left 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram18_left : Option (Grid 11) := box17503_13_gram18_leftRows.map Grid.ofRows
private theorem box17503_13_gram18_left_eq : splitChild? row17503Orientation.signs box17503_13_gram17_left 0 0 1 8 (80014236450439) false = box17503_13_gram18_left := by decide +kernel

private def box17503_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram17_left 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram18_right : Option (Grid 11) := box17503_13_gram18_rightRows.map Grid.ofRows
private theorem box17503_13_gram18_right_eq : splitChild? row17503Orientation.signs box17503_13_gram17_left 0 0 1 8 (80014236450439) true = box17503_13_gram18_right := by decide +kernel

private def box17503_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram18_left.bind (run row17503Orientation.signs 8 0x927697a192a1a281728182712180a984718387a184a18031))).map Grid.toRows)
private def box17503_13_gram19_run0 : Option (Grid 11) := box17503_13_gram19_run0Rows.map Grid.ofRows
private theorem box17503_13_gram19_run0_eq : (box17503_13_gram18_left.bind (run row17503Orientation.signs 8 0x927697a192a1a281728182712180a984718387a184a18031)) = box17503_13_gram19_run0 := by decide +kernel

private def box17503_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram19_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a281))).map Grid.toRows)
private def box17503_13_gram19_run8 : Option (Grid 11) := box17503_13_gram19_run8Rows.map Grid.ofRows
private theorem box17503_13_gram19_run8_eq : (box17503_13_gram19_run0.bind (run row17503Orientation.signs 4 0x927697a192a1a281)) = box17503_13_gram19_run8 := by decide +kernel

private theorem box17503_13_gram19_run : box17503_13_gram18_left.bind (run row17503Orientation.signs 12 0x927697a192a1a281728182712180a984718387a184a18031) = box17503_13_gram19_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a281728182712180a984718387a184a18031 box17503_13_gram19_run0_eq (box17503_13_gram19_run8_eq)

def box17503_13_gram19 : Tree 11 := .close 12 0x927697a192a1a281728182712180a984718387a184a18031
private theorem box17503_13_gram19_checked : box17503_13_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram19_run (by decide +kernel)

private def box17503_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram18_right.bind (run row17503Orientation.signs 8 0x8120821021a9927682a5a285a98497a17281827184a0a980218091849084718387a184a1a08140818031))).map Grid.toRows)
private def box17503_13_gram20_run0 : Option (Grid 11) := box17503_13_gram20_run0Rows.map Grid.ofRows
private theorem box17503_13_gram20_run0_eq : (box17503_13_gram18_right.bind (run row17503Orientation.signs 8 0x8120821021a9927682a5a285a98497a17281827184a0a980218091849084718387a184a1a08140818031)) = box17503_13_gram20_run0 := by decide +kernel

private def box17503_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram20_run0.bind (run row17503Orientation.signs 8 0x8120821021a9927682a5a285a98497a17281827184a0a9802180))).map Grid.toRows)
private def box17503_13_gram20_run8 : Option (Grid 11) := box17503_13_gram20_run8Rows.map Grid.ofRows
private theorem box17503_13_gram20_run8_eq : (box17503_13_gram20_run0.bind (run row17503Orientation.signs 8 0x8120821021a9927682a5a285a98497a17281827184a0a9802180)) = box17503_13_gram20_run8 := by decide +kernel

private def box17503_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram20_run8.bind (run row17503Orientation.signs 5 0x8120821021a9927682a5))).map Grid.toRows)
private def box17503_13_gram20_run16 : Option (Grid 11) := box17503_13_gram20_run16Rows.map Grid.ofRows
private theorem box17503_13_gram20_run16_eq : (box17503_13_gram20_run8.bind (run row17503Orientation.signs 5 0x8120821021a9927682a5)) = box17503_13_gram20_run16 := by decide +kernel

private theorem box17503_13_gram20_run : box17503_13_gram18_right.bind (run row17503Orientation.signs 21 0x8120821021a9927682a5a285a98497a17281827184a0a980218091849084718387a184a1a08140818031) = box17503_13_gram20_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8120821021a9927682a5a285a98497a17281827184a0a980218091849084718387a184a1a08140818031 box17503_13_gram20_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8120821021a9927682a5a285a98497a17281827184a0a9802180 box17503_13_gram20_run8_eq (box17503_13_gram20_run16_eq))

def box17503_13_gram20 : Tree 11 := .close 21 0x8120821021a9927682a5a285a98497a17281827184a0a980218091849084718387a184a1a08140818031
private theorem box17503_13_gram20_checked : box17503_13_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram20_run (by decide +kernel)

def box17503_13_gram18 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram19 box17503_13_gram20
private theorem box17503_13_gram18_checked : box17503_13_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram18_run box17503_13_gram18_left_eq box17503_13_gram18_right_eq box17503_13_gram19_checked box17503_13_gram20_checked

private def box17503_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram17_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281a37180317031a38771837083817387a1))).map Grid.toRows)
private def box17503_13_gram21_run0 : Option (Grid 11) := box17503_13_gram21_run0Rows.map Grid.ofRows
private theorem box17503_13_gram21_run0_eq : (box17503_13_gram17_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281a37180317031a38771837083817387a1)) = box17503_13_gram21_run0 := by decide +kernel

private def box17503_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram21_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281))).map Grid.toRows)
private def box17503_13_gram21_run8 : Option (Grid 11) := box17503_13_gram21_run8Rows.map Grid.ofRows
private theorem box17503_13_gram21_run8_eq : (box17503_13_gram21_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281)) = box17503_13_gram21_run8 := by decide +kernel

private def box17503_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram21_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a2817281))).map Grid.toRows)
private def box17503_13_gram21_run16 : Option (Grid 11) := box17503_13_gram21_run16Rows.map Grid.ofRows
private theorem box17503_13_gram21_run16_eq : (box17503_13_gram21_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a2817281)) = box17503_13_gram21_run16 := by decide +kernel

private def box17503_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram21_run16.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_13_gram21_run24 : Option (Grid 11) := box17503_13_gram21_run24Rows.map Grid.ofRows
private theorem box17503_13_gram21_run24_eq : (box17503_13_gram21_run16.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_13_gram21_run24 := by decide +kernel

private theorem box17503_13_gram21_run : box17503_13_gram17_right.bind (run row17503Orientation.signs 26 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281a37180317031a38771837083817387a1) = box17503_13_gram21_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281a37180317031a38771837083817387a1 box17503_13_gram21_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281 box17503_13_gram21_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a28597a192a182a1a2817281 box17503_13_gram21_run16_eq (box17503_13_gram21_run24_eq)))

def box17503_13_gram21 : Tree 11 := .close 26 0x21a72187729682a5a28597a192a182a1a28172818271a980218082709084a07384a17281a37180317031a38771837083817387a1
private theorem box17503_13_gram21_checked : box17503_13_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram21_run (by decide +kernel)

def box17503_13_gram17 : Tree 11 := .split 2 0xa0419041 8 10 (-175480232555113) box17503_13_gram18 box17503_13_gram21
private theorem box17503_13_gram17_checked : box17503_13_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram17_run box17503_13_gram17_left_eq box17503_13_gram17_right_eq box17503_13_gram18_checked box17503_13_gram21_checked

private def box17503_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram16_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_13_gram22_run0 : Option (Grid 11) := box17503_13_gram22_run0Rows.map Grid.ofRows
private theorem box17503_13_gram22_run0_eq : (box17503_13_gram16_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_13_gram22_run0 := by decide +kernel

private theorem box17503_13_gram22_run : box17503_13_gram16_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_13_gram22_run0 :=
  box17503_13_gram22_run0_eq

private def box17503_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram22_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram22_left : Option (Grid 11) := box17503_13_gram22_leftRows.map Grid.ofRows
private theorem box17503_13_gram22_left_eq : splitChild? row17503Orientation.signs box17503_13_gram22_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram22_left := by decide +kernel

private def box17503_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram22_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram22_right : Option (Grid 11) := box17503_13_gram22_rightRows.map Grid.ofRows
private theorem box17503_13_gram22_right_eq : splitChild? row17503Orientation.signs box17503_13_gram22_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram22_right := by decide +kernel

private def box17503_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram22_left.bind (run row17503Orientation.signs 2 0xa98484a0))).map Grid.toRows)
private def box17503_13_gram23_run0 : Option (Grid 11) := box17503_13_gram23_run0Rows.map Grid.ofRows
private theorem box17503_13_gram23_run0_eq : (box17503_13_gram22_left.bind (run row17503Orientation.signs 2 0xa98484a0)) = box17503_13_gram23_run0 := by decide +kernel

private theorem box17503_13_gram23_run : box17503_13_gram22_left.bind (run row17503Orientation.signs 2 0xa98484a0) = box17503_13_gram23_run0 :=
  box17503_13_gram23_run0_eq

private def box17503_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram23_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram23_left : Option (Grid 11) := box17503_13_gram23_leftRows.map Grid.ofRows
private theorem box17503_13_gram23_left_eq : splitChild? row17503Orientation.signs box17503_13_gram23_run0 0 0 1 8 (80014236450439) false = box17503_13_gram23_left := by decide +kernel

private def box17503_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram23_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram23_right : Option (Grid 11) := box17503_13_gram23_rightRows.map Grid.ofRows
private theorem box17503_13_gram23_right_eq : splitChild? row17503Orientation.signs box17503_13_gram23_run0 0 0 1 8 (80014236450439) true = box17503_13_gram23_right := by decide +kernel

private def box17503_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram23_left.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a98491848254748184a04280421087a1a081408180312180))).map Grid.toRows)
private def box17503_13_gram24_run0 : Option (Grid 11) := box17503_13_gram24_run0Rows.map Grid.ofRows
private theorem box17503_13_gram24_run0_eq : (box17503_13_gram23_left.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a98491848254748184a04280421087a1a081408180312180)) = box17503_13_gram24_run0 := by decide +kernel

private def box17503_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram24_run0.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a984918482547481))).map Grid.toRows)
private def box17503_13_gram24_run8 : Option (Grid 11) := box17503_13_gram24_run8Rows.map Grid.ofRows
private theorem box17503_13_gram24_run8_eq : (box17503_13_gram24_run0.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a984918482547481)) = box17503_13_gram24_run8 := by decide +kernel

private def box17503_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram24_run8.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420))).map Grid.toRows)
private def box17503_13_gram24_run16 : Option (Grid 11) := box17503_13_gram24_run16Rows.map Grid.ofRows
private theorem box17503_13_gram24_run16_eq : (box17503_13_gram24_run8.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420)) = box17503_13_gram24_run16 := by decide +kernel

private def box17503_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram24_run16.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084))).map Grid.toRows)
private def box17503_13_gram24_run24 : Option (Grid 11) := box17503_13_gram24_run24Rows.map Grid.ofRows
private theorem box17503_13_gram24_run24_eq : (box17503_13_gram24_run16.bind (run row17503Orientation.signs 8 0x8692864292a182a14280218064209276427682a5a2856084)) = box17503_13_gram24_run24 := by decide +kernel

private def box17503_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram24_run24.bind (run row17503Orientation.signs 4 0x8692864292a182a1))).map Grid.toRows)
private def box17503_13_gram24_run32 : Option (Grid 11) := box17503_13_gram24_run32Rows.map Grid.ofRows
private theorem box17503_13_gram24_run32_eq : (box17503_13_gram24_run24.bind (run row17503Orientation.signs 4 0x8692864292a182a1)) = box17503_13_gram24_run32 := by decide +kernel

private theorem box17503_13_gram24_run : box17503_13_gram23_left.bind (run row17503Orientation.signs 36 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a98491848254748184a04280421087a1a081408180312180) = box17503_13_gram24_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a98491848254748184a04280421087a1a081408180312180 box17503_13_gram24_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a984918482547481 box17503_13_gram24_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420 box17503_13_gram24_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8692864292a182a14280218064209276427682a5a2856084 box17503_13_gram24_run24_eq (box17503_13_gram24_run32_eq))))

def box17503_13_gram24 : Tree 11 := .close 36 0x8692864292a182a14280218064209276427682a5a2856084869292a182a1a2817281428021806420729682a5a28592a4a98491848254748184a04280421087a1a081408180312180
private theorem box17503_13_gram24_checked : box17503_13_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram24_run (by decide +kernel)

private def box17503_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram23_right.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a041904184a02180918474a17481a08140818031))).map Grid.toRows)
private def box17503_13_gram25_run0 : Option (Grid 11) := box17503_13_gram25_run0Rows.map Grid.ofRows
private theorem box17503_13_gram25_run0_eq : (box17503_13_gram23_right.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a041904184a02180918474a17481a08140818031)) = box17503_13_gram25_run0 := by decide +kernel

private def box17503_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram25_run0.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a0419041))).map Grid.toRows)
private def box17503_13_gram25_run8 : Option (Grid 11) := box17503_13_gram25_run8Rows.map Grid.ofRows
private theorem box17503_13_gram25_run8_eq : (box17503_13_gram25_run0.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a0419041)) = box17503_13_gram25_run8 := by decide +kernel

private def box17503_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram25_run8.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254))).map Grid.toRows)
private def box17503_13_gram25_run16 : Option (Grid 11) := box17503_13_gram25_run16Rows.map Grid.ofRows
private theorem box17503_13_gram25_run16_eq : (box17503_13_gram25_run8.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254)) = box17503_13_gram25_run16 := by decide +kernel

private def box17503_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram25_run16.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a285))).map Grid.toRows)
private def box17503_13_gram25_run24 : Option (Grid 11) := box17503_13_gram25_run24Rows.map Grid.ofRows
private theorem box17503_13_gram25_run24_eq : (box17503_13_gram25_run16.bind (run row17503Orientation.signs 8 0x429664828240427682a5a28572a182a0218064a97296a285)) = box17503_13_gram25_run24 := by decide +kernel

private def box17503_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram25_run24.bind (run row17503Orientation.signs 4 0x4296648282404276))).map Grid.toRows)
private def box17503_13_gram25_run32 : Option (Grid 11) := box17503_13_gram25_run32Rows.map Grid.ofRows
private theorem box17503_13_gram25_run32_eq : (box17503_13_gram25_run24.bind (run row17503Orientation.signs 4 0x4296648282404276)) = box17503_13_gram25_run32 := by decide +kernel

private theorem box17503_13_gram25_run : box17503_13_gram23_right.bind (run row17503Orientation.signs 36 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a041904184a02180918474a17481a08140818031) = box17503_13_gram25_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a041904184a02180918474a17481a08140818031 box17503_13_gram25_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a0419041 box17503_13_gram25_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254 box17503_13_gram25_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x429664828240427682a5a28572a182a0218064a97296a285 box17503_13_gram25_run24_eq (box17503_13_gram25_run32_eq))))

def box17503_13_gram25 : Tree 11 := .close 36 0x429664828240427682a5a28572a182a0218064a97296a28592a48254a980428082a5a28590848254908184a042804210918490a1a041904184a02180918474a17481a08140818031
private theorem box17503_13_gram25_checked : box17503_13_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram25_run (by decide +kernel)

def box17503_13_gram23 : Tree 11 := .split 2 0xa98484a0 1 8 (80014236450439) box17503_13_gram24 box17503_13_gram25
private theorem box17503_13_gram23_checked : box17503_13_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram23_run box17503_13_gram23_left_eq box17503_13_gram23_right_eq box17503_13_gram24_checked box17503_13_gram25_checked

private theorem box17503_13_gram26_run : box17503_13_gram22_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram22_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram22_right

private def box17503_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram22_right 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram26_left : Option (Grid 11) := box17503_13_gram26_leftRows.map Grid.ofRows
private theorem box17503_13_gram26_left_eq : splitChild? row17503Orientation.signs box17503_13_gram22_right 0 0 1 8 (80014236450439) false = box17503_13_gram26_left := by decide +kernel

private def box17503_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram22_right 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram26_right : Option (Grid 11) := box17503_13_gram26_rightRows.map Grid.ofRows
private theorem box17503_13_gram26_right_eq : splitChild? row17503Orientation.signs box17503_13_gram22_right 0 0 1 8 (80014236450439) true = box17503_13_gram26_right := by decide +kernel

private def box17503_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram26_left.bind (run row17503Orientation.signs 8 0xa85282a1a281a82121808120821021a882a5a28582a180312180))).map Grid.toRows)
private def box17503_13_gram27_run0 : Option (Grid 11) := box17503_13_gram27_run0Rows.map Grid.ofRows
private theorem box17503_13_gram27_run0_eq : (box17503_13_gram26_left.bind (run row17503Orientation.signs 8 0xa85282a1a281a82121808120821021a882a5a28582a180312180)) = box17503_13_gram27_run0 := by decide +kernel

private def box17503_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram27_run0.bind (run row17503Orientation.signs 5 0xa85282a1a281a8212180))).map Grid.toRows)
private def box17503_13_gram27_run8 : Option (Grid 11) := box17503_13_gram27_run8Rows.map Grid.ofRows
private theorem box17503_13_gram27_run8_eq : (box17503_13_gram27_run0.bind (run row17503Orientation.signs 5 0xa85282a1a281a8212180)) = box17503_13_gram27_run8 := by decide +kernel

private theorem box17503_13_gram27_run : box17503_13_gram26_left.bind (run row17503Orientation.signs 13 0xa85282a1a281a82121808120821021a882a5a28582a180312180) = box17503_13_gram27_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa85282a1a281a82121808120821021a882a5a28582a180312180 box17503_13_gram27_run0_eq (box17503_13_gram27_run8_eq)

def box17503_13_gram27 : Tree 11 := .close 13 0xa85282a1a281a82121808120821021a882a5a28582a180312180
private theorem box17503_13_gram27_checked : box17503_13_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram27_run (by decide +kernel)

private def box17503_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram26_right.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a9804280421091849084904184a0218050a8a08140818031))).map Grid.toRows)
private def box17503_13_gram28_run0 : Option (Grid 11) := box17503_13_gram28_run0Rows.map Grid.ofRows
private theorem box17503_13_gram28_run0_eq : (box17503_13_gram26_right.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a9804280421091849084904184a0218050a8a08140818031)) = box17503_13_gram28_run0 := by decide +kernel

private def box17503_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram28_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a980428042109184))).map Grid.toRows)
private def box17503_13_gram28_run8 : Option (Grid 11) := box17503_13_gram28_run8Rows.map Grid.ofRows
private theorem box17503_13_gram28_run8_eq : (box17503_13_gram28_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a980428042109184)) = box17503_13_gram28_run8 := by decide +kernel

private def box17503_13_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram28_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1))).map Grid.toRows)
private def box17503_13_gram28_run16 : Option (Grid 11) := box17503_13_gram28_run16Rows.map Grid.ofRows
private theorem box17503_13_gram28_run16_eq : (box17503_13_gram28_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1)) = box17503_13_gram28_run16 := by decide +kernel

private def box17503_13_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram28_run16.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082))).map Grid.toRows)
private def box17503_13_gram28_run24 : Option (Grid 11) := box17503_13_gram28_run24Rows.map Grid.ofRows
private theorem box17503_13_gram28_run24_eq : (box17503_13_gram28_run16.bind (run row17503Orientation.signs 8 0x806486926082605292a1408184a082a021a09276869265829182a082)) = box17503_13_gram28_run24 := by decide +kernel

private def box17503_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram28_run24.bind (run row17503Orientation.signs 6 0x806486926082605292a14081))).map Grid.toRows)
private def box17503_13_gram28_run32 : Option (Grid 11) := box17503_13_gram28_run32Rows.map Grid.ofRows
private theorem box17503_13_gram28_run32_eq : (box17503_13_gram28_run24.bind (run row17503Orientation.signs 6 0x806486926082605292a14081)) = box17503_13_gram28_run32 := by decide +kernel

private theorem box17503_13_gram28_run : box17503_13_gram26_right.bind (run row17503Orientation.signs 38 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a9804280421091849084904184a0218050a8a08140818031) = box17503_13_gram28_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a9804280421091849084904184a0218050a8a08140818031 box17503_13_gram28_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a980428042109184 box17503_13_gram28_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1 box17503_13_gram28_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x806486926082605292a1408184a082a021a09276869265829182a082 box17503_13_gram28_run24_eq (box17503_13_gram28_run32_eq))))

def box17503_13_gram28 : Tree 11 := .close 38 0x806486926082605292a1408184a082a021a09276869265829182a082508292a172a182a0218082a5a28582a1218082a5a2858254a9804280421091849084904184a0218050a8a08140818031
private theorem box17503_13_gram28_checked : box17503_13_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram28_run (by decide +kernel)

def box17503_13_gram26 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram27 box17503_13_gram28
private theorem box17503_13_gram26_checked : box17503_13_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram26_run box17503_13_gram26_left_eq box17503_13_gram26_right_eq box17503_13_gram27_checked box17503_13_gram28_checked

def box17503_13_gram22 : Tree 11 := .split 3 0xa041408184a1 8 10 (-175480232555113) box17503_13_gram23 box17503_13_gram26
private theorem box17503_13_gram22_checked : box17503_13_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram22_run box17503_13_gram22_left_eq box17503_13_gram22_right_eq box17503_13_gram23_checked box17503_13_gram26_checked

def box17503_13_gram16 : Tree 11 := .split 3 0x408184a18031 1 10 (76457783358413) box17503_13_gram17 box17503_13_gram22
private theorem box17503_13_gram16_checked : box17503_13_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram16_run box17503_13_gram16_left_eq box17503_13_gram16_right_eq box17503_13_gram17_checked box17503_13_gram22_checked

def box17503_13_gram10 : Tree 11 := .split 7 0x82a5a28582a5a28582a5a28582a5 1 8 (55969914769670) box17503_13_gram11 box17503_13_gram16
private theorem box17503_13_gram10_checked : box17503_13_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram10_run box17503_13_gram10_left_eq box17503_13_gram10_right_eq box17503_13_gram11_checked box17503_13_gram16_checked

private theorem box17503_13_gram29_run : box17503_13_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram9_right

private def box17503_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram9_right 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram29_left : Option (Grid 11) := box17503_13_gram29_leftRows.map Grid.ofRows
private theorem box17503_13_gram29_left_eq : splitChild? row17503Orientation.signs box17503_13_gram9_right 0 0 1 8 (55969914769670) false = box17503_13_gram29_left := by decide +kernel

private def box17503_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram9_right 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram29_right : Option (Grid 11) := box17503_13_gram29_rightRows.map Grid.ofRows
private theorem box17503_13_gram29_right_eq : splitChild? row17503Orientation.signs box17503_13_gram9_right 0 0 1 8 (55969914769670) true = box17503_13_gram29_right := by decide +kernel

private def box17503_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram29_left.bind (run row17503Orientation.signs 4 0x807687a1a8718731))).map Grid.toRows)
private def box17503_13_gram30_run0 : Option (Grid 11) := box17503_13_gram30_run0Rows.map Grid.ofRows
private theorem box17503_13_gram30_run0_eq : (box17503_13_gram29_left.bind (run row17503Orientation.signs 4 0x807687a1a8718731)) = box17503_13_gram30_run0 := by decide +kernel

private theorem box17503_13_gram30_run : box17503_13_gram29_left.bind (run row17503Orientation.signs 4 0x807687a1a8718731) = box17503_13_gram30_run0 :=
  box17503_13_gram30_run0_eq

def box17503_13_gram30 : Tree 11 := .close 4 0x807687a1a8718731
private theorem box17503_13_gram30_checked : box17503_13_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram30_run (by decide +kernel)

private def box17503_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram29_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_13_gram31_run0 : Option (Grid 11) := box17503_13_gram31_run0Rows.map Grid.ofRows
private theorem box17503_13_gram31_run0_eq : (box17503_13_gram29_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_13_gram31_run0 := by decide +kernel

private theorem box17503_13_gram31_run : box17503_13_gram29_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_13_gram31_run0 :=
  box17503_13_gram31_run0_eq

private def box17503_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram31_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram31_left : Option (Grid 11) := box17503_13_gram31_leftRows.map Grid.ofRows
private theorem box17503_13_gram31_left_eq : splitChild? row17503Orientation.signs box17503_13_gram31_run0 0 0 1 10 (76457783358413) false = box17503_13_gram31_left := by decide +kernel

private def box17503_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram31_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram31_right : Option (Grid 11) := box17503_13_gram31_rightRows.map Grid.ofRows
private theorem box17503_13_gram31_right_eq : splitChild? row17503Orientation.signs box17503_13_gram31_run0 0 0 1 10 (76457783358413) true = box17503_13_gram31_right := by decide +kernel

private theorem box17503_13_gram32_run : box17503_13_gram31_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram31_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram31_left

private def box17503_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram31_left 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram32_left : Option (Grid 11) := box17503_13_gram32_leftRows.map Grid.ofRows
private theorem box17503_13_gram32_left_eq : splitChild? row17503Orientation.signs box17503_13_gram31_left 0 0 8 10 (-125969007956764) false = box17503_13_gram32_left := by decide +kernel

private def box17503_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram31_left 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram32_right : Option (Grid 11) := box17503_13_gram32_rightRows.map Grid.ofRows
private theorem box17503_13_gram32_right_eq : splitChild? row17503Orientation.signs box17503_13_gram31_left 0 0 8 10 (-125969007956764) true = box17503_13_gram32_right := by decide +kernel

private def box17503_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram32_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_13_gram33_run0 : Option (Grid 11) := box17503_13_gram33_run0Rows.map Grid.ofRows
private theorem box17503_13_gram33_run0_eq : (box17503_13_gram32_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_13_gram33_run0 := by decide +kernel

private theorem box17503_13_gram33_run : box17503_13_gram32_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_13_gram33_run0 :=
  box17503_13_gram33_run0_eq

def box17503_13_gram33 : Tree 11 := .close 2 0x817387a1
private theorem box17503_13_gram33_checked : box17503_13_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram33_run (by decide +kernel)

private def box17503_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram32_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram34_run0 : Option (Grid 11) := box17503_13_gram34_run0Rows.map Grid.ofRows
private theorem box17503_13_gram34_run0_eq : (box17503_13_gram32_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram34_run0 := by decide +kernel

private theorem box17503_13_gram34_run : box17503_13_gram32_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram34_run0 :=
  box17503_13_gram34_run0_eq

def box17503_13_gram34 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram34_checked : box17503_13_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram34_run (by decide +kernel)

def box17503_13_gram32 : Tree 11 := .split 0 0x0 8 10 (-125969007956764) box17503_13_gram33 box17503_13_gram34
private theorem box17503_13_gram32_checked : box17503_13_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram32_run box17503_13_gram32_left_eq box17503_13_gram32_right_eq box17503_13_gram33_checked box17503_13_gram34_checked

private def box17503_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram31_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram35_run0 : Option (Grid 11) := box17503_13_gram35_run0Rows.map Grid.ofRows
private theorem box17503_13_gram35_run0_eq : (box17503_13_gram31_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram35_run0 := by decide +kernel

private theorem box17503_13_gram35_run : box17503_13_gram31_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram35_run0 :=
  box17503_13_gram35_run0_eq

private def box17503_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram35_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram35_left : Option (Grid 11) := box17503_13_gram35_leftRows.map Grid.ofRows
private theorem box17503_13_gram35_left_eq : splitChild? row17503Orientation.signs box17503_13_gram35_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram35_left := by decide +kernel

private def box17503_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram35_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram35_right : Option (Grid 11) := box17503_13_gram35_rightRows.map Grid.ofRows
private theorem box17503_13_gram35_right_eq : splitChild? row17503Orientation.signs box17503_13_gram35_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram35_right := by decide +kernel

private def box17503_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram35_left.bind (run row17503Orientation.signs 2 0x518382a5))).map Grid.toRows)
private def box17503_13_gram36_run0 : Option (Grid 11) := box17503_13_gram36_run0Rows.map Grid.ofRows
private theorem box17503_13_gram36_run0_eq : (box17503_13_gram35_left.bind (run row17503Orientation.signs 2 0x518382a5)) = box17503_13_gram36_run0 := by decide +kernel

private theorem box17503_13_gram36_run : box17503_13_gram35_left.bind (run row17503Orientation.signs 2 0x518382a5) = box17503_13_gram36_run0 :=
  box17503_13_gram36_run0_eq

private def box17503_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram36_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram36_left : Option (Grid 11) := box17503_13_gram36_leftRows.map Grid.ofRows
private theorem box17503_13_gram36_left_eq : splitChild? row17503Orientation.signs box17503_13_gram36_run0 0 0 1 8 (80014236450439) false = box17503_13_gram36_left := by decide +kernel

private def box17503_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram36_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram36_right : Option (Grid 11) := box17503_13_gram36_rightRows.map Grid.ofRows
private theorem box17503_13_gram36_right_eq : splitChild? row17503Orientation.signs box17503_13_gram36_run0 0 0 1 8 (80014236450439) true = box17503_13_gram36_right := by decide +kernel

private def box17503_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram36_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_13_gram37_run0 : Option (Grid 11) := box17503_13_gram37_run0Rows.map Grid.ofRows
private theorem box17503_13_gram37_run0_eq : (box17503_13_gram36_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_13_gram37_run0 := by decide +kernel

private theorem box17503_13_gram37_run : box17503_13_gram36_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_13_gram37_run0 :=
  box17503_13_gram37_run0_eq

def box17503_13_gram37 : Tree 11 := .close 2 0x817387a1
private theorem box17503_13_gram37_checked : box17503_13_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram37_run (by decide +kernel)

private def box17503_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram36_right.bind (run row17503Orientation.signs 2 0x75a88031))).map Grid.toRows)
private def box17503_13_gram38_run0 : Option (Grid 11) := box17503_13_gram38_run0Rows.map Grid.ofRows
private theorem box17503_13_gram38_run0_eq : (box17503_13_gram36_right.bind (run row17503Orientation.signs 2 0x75a88031)) = box17503_13_gram38_run0 := by decide +kernel

private theorem box17503_13_gram38_run : box17503_13_gram36_right.bind (run row17503Orientation.signs 2 0x75a88031) = box17503_13_gram38_run0 :=
  box17503_13_gram38_run0_eq

private def box17503_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram38_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram38_left : Option (Grid 11) := box17503_13_gram38_leftRows.map Grid.ofRows
private theorem box17503_13_gram38_left_eq : splitChild? row17503Orientation.signs box17503_13_gram38_run0 0 0 1 10 (88835589508000) false = box17503_13_gram38_left := by decide +kernel

private def box17503_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram38_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram38_right : Option (Grid 11) := box17503_13_gram38_rightRows.map Grid.ofRows
private theorem box17503_13_gram38_right_eq : splitChild? row17503Orientation.signs box17503_13_gram38_run0 0 0 1 10 (88835589508000) true = box17503_13_gram38_right := by decide +kernel

private def box17503_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram38_left.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a02180a250215050a85187a0877083817350a287a1a081))).map Grid.toRows)
private def box17503_13_gram39_run0 : Option (Grid 11) := box17503_13_gram39_run0Rows.map Grid.ofRows
private theorem box17503_13_gram39_run0_eq : (box17503_13_gram38_left.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a02180a250215050a85187a0877083817350a287a1a081)) = box17503_13_gram39_run0 := by decide +kernel

private def box17503_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram39_run0.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a02180a2502150))).map Grid.toRows)
private def box17503_13_gram39_run8 : Option (Grid 11) := box17503_13_gram39_run8Rows.map Grid.ofRows
private theorem box17503_13_gram39_run8_eq : (box17503_13_gram39_run0.bind (run row17503Orientation.signs 8 0x1083805282a1a28182a02180a2502150)) = box17503_13_gram39_run8 := by decide +kernel

private theorem box17503_13_gram39_run : box17503_13_gram38_left.bind (run row17503Orientation.signs 16 0x1083805282a1a28182a02180a250215050a85187a0877083817350a287a1a081) = box17503_13_gram39_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x1083805282a1a28182a02180a250215050a85187a0877083817350a287a1a081 box17503_13_gram39_run0_eq (box17503_13_gram39_run8_eq)

def box17503_13_gram39 : Tree 11 := .close 16 0x1083805282a1a28182a02180a250215050a85187a0877083817350a287a1a081
private theorem box17503_13_gram39_checked : box17503_13_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram39_run (by decide +kernel)

private def box17503_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram38_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a08740818731703184a042a0a0877183708387a184a1a081))).map Grid.toRows)
private def box17503_13_gram40_run0 : Option (Grid 11) := box17503_13_gram40_run0Rows.map Grid.ofRows
private theorem box17503_13_gram40_run0_eq : (box17503_13_gram38_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a08740818731703184a042a0a0877183708387a184a1a081)) = box17503_13_gram40_run0 := by decide +kernel

private def box17503_13_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram40_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a087408187317031))).map Grid.toRows)
private def box17503_13_gram40_run8 : Option (Grid 11) := box17503_13_gram40_run8Rows.map Grid.ofRows
private theorem box17503_13_gram40_run8_eq : (box17503_13_gram40_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a087408187317031)) = box17503_13_gram40_run8 := by decide +kernel

private def box17503_13_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram40_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1978182a0a98082405187a285918490849041))).map Grid.toRows)
private def box17503_13_gram40_run16 : Option (Grid 11) := box17503_13_gram40_run16Rows.map Grid.ofRows
private theorem box17503_13_gram40_run16_eq : (box17503_13_gram40_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285728575a1978182a0a98082405187a285918490849041)) = box17503_13_gram40_run16 := by decide +kernel

private def box17503_13_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram40_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a285728575a19781))).map Grid.toRows)
private def box17503_13_gram40_run24 : Option (Grid 11) := box17503_13_gram40_run24Rows.map Grid.ofRows
private theorem box17503_13_gram40_run24_eq : (box17503_13_gram40_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a285728575a19781)) = box17503_13_gram40_run24 := by decide +kernel

private theorem box17503_13_gram40_run : box17503_13_gram38_right.bind (run row17503Orientation.signs 31 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a08740818731703184a042a0a0877183708387a184a1a081) = box17503_13_gram40_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a08740818731703184a042a0a0877183708387a184a1a081 box17503_13_gram40_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a087408187317031 box17503_13_gram40_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a285728575a1978182a0a98082405187a285918490849041 box17503_13_gram40_run16_eq (box17503_13_gram40_run24_eq)))

def box17503_13_gram40 : Tree 11 := .close 31 0xa21021a99276a285728575a1978182a0a98082405187a28591849084904184a08240421075a8a08740818731703184a042a0a0877183708387a184a1a081
private theorem box17503_13_gram40_checked : box17503_13_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram40_run (by decide +kernel)

def box17503_13_gram38 : Tree 11 := .split 2 0x75a88031 1 10 (88835589508000) box17503_13_gram39 box17503_13_gram40
private theorem box17503_13_gram38_checked : box17503_13_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram38_run box17503_13_gram38_left_eq box17503_13_gram38_right_eq box17503_13_gram39_checked box17503_13_gram40_checked

def box17503_13_gram36 : Tree 11 := .split 2 0x518382a5 1 8 (80014236450439) box17503_13_gram37 box17503_13_gram38
private theorem box17503_13_gram36_checked : box17503_13_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram36_run box17503_13_gram36_left_eq box17503_13_gram36_right_eq box17503_13_gram37_checked box17503_13_gram38_checked

private theorem box17503_13_gram41_run : box17503_13_gram35_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram35_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram35_right

private def box17503_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram35_right 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram41_left : Option (Grid 11) := box17503_13_gram41_leftRows.map Grid.ofRows
private theorem box17503_13_gram41_left_eq : splitChild? row17503Orientation.signs box17503_13_gram35_right 0 0 1 8 (80014236450439) false = box17503_13_gram41_left := by decide +kernel

private def box17503_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram35_right 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram41_right : Option (Grid 11) := box17503_13_gram41_rightRows.map Grid.ofRows
private theorem box17503_13_gram41_right_eq : splitChild? row17503Orientation.signs box17503_13_gram35_right 0 0 1 8 (80014236450439) true = box17503_13_gram41_right := by decide +kernel

private def box17503_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram41_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram42_run0 : Option (Grid 11) := box17503_13_gram42_run0Rows.map Grid.ofRows
private theorem box17503_13_gram42_run0_eq : (box17503_13_gram41_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram42_run0 := by decide +kernel

private theorem box17503_13_gram42_run : box17503_13_gram41_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram42_run0 :=
  box17503_13_gram42_run0_eq

def box17503_13_gram42 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram42_checked : box17503_13_gram42.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram42_run (by decide +kernel)

private def box17503_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram41_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_13_gram43_run0 : Option (Grid 11) := box17503_13_gram43_run0Rows.map Grid.ofRows
private theorem box17503_13_gram43_run0_eq : (box17503_13_gram41_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_13_gram43_run0 := by decide +kernel

private theorem box17503_13_gram43_run : box17503_13_gram41_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_13_gram43_run0 :=
  box17503_13_gram43_run0_eq

def box17503_13_gram43 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_13_gram43_checked : box17503_13_gram43.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram43_run (by decide +kernel)

def box17503_13_gram41 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram42 box17503_13_gram43
private theorem box17503_13_gram41_checked : box17503_13_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram41_run box17503_13_gram41_left_eq box17503_13_gram41_right_eq box17503_13_gram42_checked box17503_13_gram43_checked

def box17503_13_gram35 : Tree 11 := .split 1 0xa041 8 10 (-125969007956764) box17503_13_gram36 box17503_13_gram41
private theorem box17503_13_gram35_checked : box17503_13_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram35_run box17503_13_gram35_left_eq box17503_13_gram35_right_eq box17503_13_gram36_checked box17503_13_gram41_checked

def box17503_13_gram31 : Tree 11 := .split 2 0x408184a1 1 10 (76457783358413) box17503_13_gram32 box17503_13_gram35
private theorem box17503_13_gram31_checked : box17503_13_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram31_run box17503_13_gram31_left_eq box17503_13_gram31_right_eq box17503_13_gram32_checked box17503_13_gram35_checked

def box17503_13_gram29 : Tree 11 := .split 0 0x0 1 8 (55969914769670) box17503_13_gram30 box17503_13_gram31
private theorem box17503_13_gram29_checked : box17503_13_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram29_run box17503_13_gram29_left_eq box17503_13_gram29_right_eq box17503_13_gram30_checked box17503_13_gram31_checked

def box17503_13_gram9 : Tree 11 := .split 0 0x0 8 10 (-150724620255938) box17503_13_gram10 box17503_13_gram29
private theorem box17503_13_gram9_checked : box17503_13_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram9_run box17503_13_gram9_left_eq box17503_13_gram9_right_eq box17503_13_gram10_checked box17503_13_gram29_checked

def box17503_13_gram3 : Tree 11 := .split 1 0x8731 1 10 (51702171059239) box17503_13_gram4 box17503_13_gram9
theorem box17503_13_gram3_checked : box17503_13_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram3_run box17503_13_gram3_left_eq box17503_13_gram3_right_eq box17503_13_gram4_checked box17503_13_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
