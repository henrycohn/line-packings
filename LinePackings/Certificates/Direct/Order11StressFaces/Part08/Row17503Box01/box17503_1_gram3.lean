module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_1_gram3_run0 : Option (Grid 11) := box17503_1_gram3_run0Rows.map Grid.ofRows
private theorem box17503_1_gram3_run0_eq : (box17503_1_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_1_gram3_run0 := by decide +kernel

private theorem box17503_1_gram3_run : box17503_1_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_1_gram3_run0 :=
  box17503_1_gram3_run0_eq

private def box17503_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram3_run0 0 0 1 10 (39569293513950) false).map Grid.toRows)
private def box17503_1_gram3_left : Option (Grid 11) := box17503_1_gram3_leftRows.map Grid.ofRows
private theorem box17503_1_gram3_left_eq : splitChild? row17503Orientation.signs box17503_1_gram3_run0 0 0 1 10 (39569293513950) false = box17503_1_gram3_left := by decide +kernel

private def box17503_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram3_run0 0 0 1 10 (39569293513950) true).map Grid.toRows)
private def box17503_1_gram3_right : Option (Grid 11) := box17503_1_gram3_rightRows.map Grid.ofRows
private theorem box17503_1_gram3_right_eq : splitChild? row17503Orientation.signs box17503_1_gram3_run0 0 0 1 10 (39569293513950) true = box17503_1_gram3_right := by decide +kernel

private def box17503_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram3_left.bind (run row17503Orientation.signs 8 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081a041a0737081408181a784a1a871a371))).map Grid.toRows)
private def box17503_1_gram4_run0 : Option (Grid 11) := box17503_1_gram4_run0Rows.map Grid.ofRows
private theorem box17503_1_gram4_run0_eq : (box17503_1_gram3_left.bind (run row17503Orientation.signs 8 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081a041a0737081408181a784a1a871a371)) = box17503_1_gram4_run0 := by decide +kernel

private def box17503_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram4_run0.bind (run row17503Orientation.signs 8 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081))).map Grid.toRows)
private def box17503_1_gram4_run8 : Option (Grid 11) := box17503_1_gram4_run8Rows.map Grid.ofRows
private theorem box17503_1_gram4_run8_eq : (box17503_1_gram4_run0.bind (run row17503Orientation.signs 8 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081)) = box17503_1_gram4_run8 := by decide +kernel

private def box17503_1_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram4_run8.bind (run row17503Orientation.signs 8 0x81a7a875718387a175a151a0a8105183a07370a1))).map Grid.toRows)
private def box17503_1_gram4_run16 : Option (Grid 11) := box17503_1_gram4_run16Rows.map Grid.ofRows
private theorem box17503_1_gram4_run16_eq : (box17503_1_gram4_run8.bind (run row17503Orientation.signs 8 0x81a7a875718387a175a151a0a8105183a07370a1)) = box17503_1_gram4_run16 := by decide +kernel

private def box17503_1_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram4_run16.bind (run row17503Orientation.signs 2 0x81a7a875))).map Grid.toRows)
private def box17503_1_gram4_run24 : Option (Grid 11) := box17503_1_gram4_run24Rows.map Grid.ofRows
private theorem box17503_1_gram4_run24_eq : (box17503_1_gram4_run16.bind (run row17503Orientation.signs 2 0x81a7a875)) = box17503_1_gram4_run24 := by decide +kernel

private theorem box17503_1_gram4_run : box17503_1_gram3_left.bind (run row17503Orientation.signs 26 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081a041a0737081408181a784a1a871a371) = box17503_1_gram4_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081a041a0737081408181a784a1a871a371 box17503_1_gram4_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081 box17503_1_gram4_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x81a7a875718387a175a151a0a8105183a07370a1 box17503_1_gram4_run16_eq (box17503_1_gram4_run24_eq)))

def box17503_1_gram4 : Tree 11 := .close 26 0x81a7a875718387a175a151a0a8105183a07370a1a31053a8a073a310a073a31050a2a081a041a0737081408181a784a1a871a371
private theorem box17503_1_gram4_checked : box17503_1_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram4_run (by decide +kernel)

private theorem box17503_1_gram5_run : box17503_1_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram3_right

private def box17503_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram3_right 0 0 8 10 (-143241407212878) false).map Grid.toRows)
private def box17503_1_gram5_left : Option (Grid 11) := box17503_1_gram5_leftRows.map Grid.ofRows
private theorem box17503_1_gram5_left_eq : splitChild? row17503Orientation.signs box17503_1_gram3_right 0 0 8 10 (-143241407212878) false = box17503_1_gram5_left := by decide +kernel

private def box17503_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram3_right 0 0 8 10 (-143241407212878) true).map Grid.toRows)
private def box17503_1_gram5_right : Option (Grid 11) := box17503_1_gram5_rightRows.map Grid.ofRows
private theorem box17503_1_gram5_right_eq : splitChild? row17503Orientation.signs box17503_1_gram3_right 0 0 8 10 (-143241407212878) true = box17503_1_gram5_right := by decide +kernel

private def box17503_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram5_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285))).map Grid.toRows)
private def box17503_1_gram6_run0 : Option (Grid 11) := box17503_1_gram6_run0Rows.map Grid.ofRows
private theorem box17503_1_gram6_run0_eq : (box17503_1_gram5_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285)) = box17503_1_gram6_run0 := by decide +kernel

private theorem box17503_1_gram6_run : box17503_1_gram5_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285) = box17503_1_gram6_run0 :=
  box17503_1_gram6_run0_eq

private def box17503_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram6_run0 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram6_left : Option (Grid 11) := box17503_1_gram6_leftRows.map Grid.ofRows
private theorem box17503_1_gram6_left_eq : splitChild? row17503Orientation.signs box17503_1_gram6_run0 0 0 1 8 (44730220579950) false = box17503_1_gram6_left := by decide +kernel

private def box17503_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram6_run0 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram6_right : Option (Grid 11) := box17503_1_gram6_rightRows.map Grid.ofRows
private theorem box17503_1_gram6_right_eq : splitChild? row17503Orientation.signs box17503_1_gram6_run0 0 0 1 8 (44730220579950) true = box17503_1_gram6_right := by decide +kernel

private def box17503_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram6_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_1_gram7_run0 : Option (Grid 11) := box17503_1_gram7_run0Rows.map Grid.ofRows
private theorem box17503_1_gram7_run0_eq : (box17503_1_gram6_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_1_gram7_run0 := by decide +kernel

private theorem box17503_1_gram7_run : box17503_1_gram6_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_1_gram7_run0 :=
  box17503_1_gram7_run0_eq

def box17503_1_gram7 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_1_gram7_checked : box17503_1_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram7_run (by decide +kernel)

private def box17503_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram6_right.bind (run row17503Orientation.signs 5 0x42104081218084a18031))).map Grid.toRows)
private def box17503_1_gram8_run0 : Option (Grid 11) := box17503_1_gram8_run0Rows.map Grid.ofRows
private theorem box17503_1_gram8_run0_eq : (box17503_1_gram6_right.bind (run row17503Orientation.signs 5 0x42104081218084a18031)) = box17503_1_gram8_run0 := by decide +kernel

private theorem box17503_1_gram8_run : box17503_1_gram6_right.bind (run row17503Orientation.signs 5 0x42104081218084a18031) = box17503_1_gram8_run0 :=
  box17503_1_gram8_run0_eq

private def box17503_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram8_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram8_left : Option (Grid 11) := box17503_1_gram8_leftRows.map Grid.ofRows
private theorem box17503_1_gram8_left_eq : splitChild? row17503Orientation.signs box17503_1_gram8_run0 0 0 1 10 (65487321938682) false = box17503_1_gram8_left := by decide +kernel

private def box17503_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram8_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram8_right : Option (Grid 11) := box17503_1_gram8_rightRows.map Grid.ofRows
private theorem box17503_1_gram8_right_eq : splitChild? row17503Orientation.signs box17503_1_gram8_run0 0 0 1 10 (65487321938682) true = box17503_1_gram8_right := by decide +kernel

private def box17503_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram8_left.bind (run row17503Orientation.signs 8 0x81a2a85282a1218082a5a28582a1a24142804281408184a1))).map Grid.toRows)
private def box17503_1_gram9_run0 : Option (Grid 11) := box17503_1_gram9_run0Rows.map Grid.ofRows
private theorem box17503_1_gram9_run0_eq : (box17503_1_gram8_left.bind (run row17503Orientation.signs 8 0x81a2a85282a1218082a5a28582a1a24142804281408184a1)) = box17503_1_gram9_run0 := by decide +kernel

private def box17503_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram9_run0.bind (run row17503Orientation.signs 4 0x81a2a85282a12180))).map Grid.toRows)
private def box17503_1_gram9_run8 : Option (Grid 11) := box17503_1_gram9_run8Rows.map Grid.ofRows
private theorem box17503_1_gram9_run8_eq : (box17503_1_gram9_run0.bind (run row17503Orientation.signs 4 0x81a2a85282a12180)) = box17503_1_gram9_run8 := by decide +kernel

private theorem box17503_1_gram9_run : box17503_1_gram8_left.bind (run row17503Orientation.signs 12 0x81a2a85282a1218082a5a28582a1a24142804281408184a1) = box17503_1_gram9_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x81a2a85282a1218082a5a28582a1a24142804281408184a1 box17503_1_gram9_run0_eq (box17503_1_gram9_run8_eq)

def box17503_1_gram9 : Tree 11 := .close 12 0x81a2a85282a1218082a5a28582a1a24142804281408184a1
private theorem box17503_1_gram9_checked : box17503_1_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram9_run (by decide +kernel)

private def box17503_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram8_right.bind (run row17503Orientation.signs 5 0x408184a042a1a081a041))).map Grid.toRows)
private def box17503_1_gram10_run0 : Option (Grid 11) := box17503_1_gram10_run0Rows.map Grid.ofRows
private theorem box17503_1_gram10_run0_eq : (box17503_1_gram8_right.bind (run row17503Orientation.signs 5 0x408184a042a1a081a041)) = box17503_1_gram10_run0 := by decide +kernel

private theorem box17503_1_gram10_run : box17503_1_gram8_right.bind (run row17503Orientation.signs 5 0x408184a042a1a081a041) = box17503_1_gram10_run0 :=
  box17503_1_gram10_run0_eq

private def box17503_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram10_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram10_left : Option (Grid 11) := box17503_1_gram10_leftRows.map Grid.ofRows
private theorem box17503_1_gram10_left_eq : splitChild? row17503Orientation.signs box17503_1_gram10_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram10_left := by decide +kernel

private def box17503_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram10_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram10_right : Option (Grid 11) := box17503_1_gram10_rightRows.map Grid.ofRows
private theorem box17503_1_gram10_right_eq : splitChild? row17503Orientation.signs box17503_1_gram10_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram10_right := by decide +kernel

private def box17503_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram10_left.bind (run row17503Orientation.signs 8 0x218782a587a1a271729697a492a471a474a1428071a4a984748184a0))).map Grid.toRows)
private def box17503_1_gram11_run0 : Option (Grid 11) := box17503_1_gram11_run0Rows.map Grid.ofRows
private theorem box17503_1_gram11_run0_eq : (box17503_1_gram10_left.bind (run row17503Orientation.signs 8 0x218782a587a1a271729697a492a471a474a1428071a4a984748184a0)) = box17503_1_gram11_run0 := by decide +kernel

private def box17503_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram11_run0.bind (run row17503Orientation.signs 6 0x218782a587a1a271729697a4))).map Grid.toRows)
private def box17503_1_gram11_run8 : Option (Grid 11) := box17503_1_gram11_run8Rows.map Grid.ofRows
private theorem box17503_1_gram11_run8_eq : (box17503_1_gram11_run0.bind (run row17503Orientation.signs 6 0x218782a587a1a271729697a4)) = box17503_1_gram11_run8 := by decide +kernel

private theorem box17503_1_gram11_run : box17503_1_gram10_left.bind (run row17503Orientation.signs 14 0x218782a587a1a271729697a492a471a474a1428071a4a984748184a0) = box17503_1_gram11_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x218782a587a1a271729697a492a471a474a1428071a4a984748184a0 box17503_1_gram11_run0_eq (box17503_1_gram11_run8_eq)

def box17503_1_gram11 : Tree 11 := .close 14 0x218782a587a1a271729697a492a471a474a1428071a4a984748184a0
private theorem box17503_1_gram11_checked : box17503_1_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram11_run (by decide +kernel)

private def box17503_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram10_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1))).map Grid.toRows)
private def box17503_1_gram12_run0 : Option (Grid 11) := box17503_1_gram12_run0Rows.map Grid.ofRows
private theorem box17503_1_gram12_run0_eq : (box17503_1_gram10_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1)) = box17503_1_gram12_run0 := by decide +kernel

private theorem box17503_1_gram12_run : box17503_1_gram10_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1) = box17503_1_gram12_run0 :=
  box17503_1_gram12_run0_eq

def box17503_1_gram12 : Tree 11 := .close 8 0x312032a821a8a38782a5a28587a182a1
private theorem box17503_1_gram12_checked : box17503_1_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram12_run (by decide +kernel)

def box17503_1_gram10 : Tree 11 := .split 5 0x408184a042a1a081a041 8 10 (-169159435637610) box17503_1_gram11 box17503_1_gram12
private theorem box17503_1_gram10_checked : box17503_1_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram10_run box17503_1_gram10_left_eq box17503_1_gram10_right_eq box17503_1_gram11_checked box17503_1_gram12_checked

def box17503_1_gram8 : Tree 11 := .split 5 0x42104081218084a18031 1 10 (65487321938682) box17503_1_gram9 box17503_1_gram10
private theorem box17503_1_gram8_checked : box17503_1_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram8_run box17503_1_gram8_left_eq box17503_1_gram8_right_eq box17503_1_gram9_checked box17503_1_gram10_checked

def box17503_1_gram6 : Tree 11 := .split 4 0x82a5a28582a5a285 1 8 (44730220579950) box17503_1_gram7 box17503_1_gram8
private theorem box17503_1_gram6_checked : box17503_1_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram6_run box17503_1_gram6_left_eq box17503_1_gram6_right_eq box17503_1_gram7_checked box17503_1_gram8_checked

private theorem box17503_1_gram13_run : box17503_1_gram5_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram5_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram5_right

private def box17503_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram5_right 0 0 1 8 (59641908422731) false).map Grid.toRows)
private def box17503_1_gram13_left : Option (Grid 11) := box17503_1_gram13_leftRows.map Grid.ofRows
private theorem box17503_1_gram13_left_eq : splitChild? row17503Orientation.signs box17503_1_gram5_right 0 0 1 8 (59641908422731) false = box17503_1_gram13_left := by decide +kernel

private def box17503_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram5_right 0 0 1 8 (59641908422731) true).map Grid.toRows)
private def box17503_1_gram13_right : Option (Grid 11) := box17503_1_gram13_rightRows.map Grid.ofRows
private theorem box17503_1_gram13_right_eq : splitChild? row17503Orientation.signs box17503_1_gram5_right 0 0 1 8 (59641908422731) true = box17503_1_gram13_right := by decide +kernel

private def box17503_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram13_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_1_gram14_run0 : Option (Grid 11) := box17503_1_gram14_run0Rows.map Grid.ofRows
private theorem box17503_1_gram14_run0_eq : (box17503_1_gram13_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_1_gram14_run0 := by decide +kernel

private theorem box17503_1_gram14_run : box17503_1_gram13_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_1_gram14_run0 :=
  box17503_1_gram14_run0_eq

def box17503_1_gram14 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_1_gram14_checked : box17503_1_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram14_run (by decide +kernel)

private theorem box17503_1_gram15_run : box17503_1_gram13_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram13_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram13_right

private def box17503_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram13_right 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram15_left : Option (Grid 11) := box17503_1_gram15_leftRows.map Grid.ofRows
private theorem box17503_1_gram15_left_eq : splitChild? row17503Orientation.signs box17503_1_gram13_right 0 0 1 10 (65487321938682) false = box17503_1_gram15_left := by decide +kernel

private def box17503_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram13_right 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram15_right : Option (Grid 11) := box17503_1_gram15_rightRows.map Grid.ofRows
private theorem box17503_1_gram15_right_eq : splitChild? row17503Orientation.signs box17503_1_gram13_right 0 0 1 10 (65487321938682) true = box17503_1_gram15_right := by decide +kernel

private def box17503_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram15_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_1_gram16_run0 : Option (Grid 11) := box17503_1_gram16_run0Rows.map Grid.ofRows
private theorem box17503_1_gram16_run0_eq : (box17503_1_gram15_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_1_gram16_run0 := by decide +kernel

private theorem box17503_1_gram16_run : box17503_1_gram15_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_1_gram16_run0 :=
  box17503_1_gram16_run0_eq

def box17503_1_gram16 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_1_gram16_checked : box17503_1_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram16_run (by decide +kernel)

private theorem box17503_1_gram17_run : box17503_1_gram15_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram15_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram15_right

private def box17503_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram15_right 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram17_left : Option (Grid 11) := box17503_1_gram17_leftRows.map Grid.ofRows
private theorem box17503_1_gram17_left_eq : splitChild? row17503Orientation.signs box17503_1_gram15_right 0 0 8 10 (-117323378788146) false = box17503_1_gram17_left := by decide +kernel

private def box17503_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram15_right 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram17_right : Option (Grid 11) := box17503_1_gram17_rightRows.map Grid.ofRows
private theorem box17503_1_gram17_right_eq : splitChild? row17503Orientation.signs box17503_1_gram15_right 0 0 8 10 (-117323378788146) true = box17503_1_gram17_right := by decide +kernel

private def box17503_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram17_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_1_gram18_run0 : Option (Grid 11) := box17503_1_gram18_run0Rows.map Grid.ofRows
private theorem box17503_1_gram18_run0_eq : (box17503_1_gram17_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_1_gram18_run0 := by decide +kernel

private theorem box17503_1_gram18_run : box17503_1_gram17_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_1_gram18_run0 :=
  box17503_1_gram18_run0_eq

def box17503_1_gram18 : Tree 11 := .close 2 0x817387a1
private theorem box17503_1_gram18_checked : box17503_1_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram18_run (by decide +kernel)

private def box17503_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram17_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram19_run0 : Option (Grid 11) := box17503_1_gram19_run0Rows.map Grid.ofRows
private theorem box17503_1_gram19_run0_eq : (box17503_1_gram17_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram19_run0 := by decide +kernel

private theorem box17503_1_gram19_run : box17503_1_gram17_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram19_run0 :=
  box17503_1_gram19_run0_eq

def box17503_1_gram19 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram19_checked : box17503_1_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram19_run (by decide +kernel)

def box17503_1_gram17 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram18 box17503_1_gram19
private theorem box17503_1_gram17_checked : box17503_1_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram17_run box17503_1_gram17_left_eq box17503_1_gram17_right_eq box17503_1_gram18_checked box17503_1_gram19_checked

def box17503_1_gram15 : Tree 11 := .split 0 0x0 1 10 (65487321938682) box17503_1_gram16 box17503_1_gram17
private theorem box17503_1_gram15_checked : box17503_1_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram15_run box17503_1_gram15_left_eq box17503_1_gram15_right_eq box17503_1_gram16_checked box17503_1_gram17_checked

def box17503_1_gram13 : Tree 11 := .split 0 0x0 1 8 (59641908422731) box17503_1_gram14 box17503_1_gram15
private theorem box17503_1_gram13_checked : box17503_1_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram13_run box17503_1_gram13_left_eq box17503_1_gram13_right_eq box17503_1_gram14_checked box17503_1_gram15_checked

def box17503_1_gram5 : Tree 11 := .split 0 0x0 8 10 (-143241407212878) box17503_1_gram6 box17503_1_gram13
private theorem box17503_1_gram5_checked : box17503_1_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram5_run box17503_1_gram5_left_eq box17503_1_gram5_right_eq box17503_1_gram6_checked box17503_1_gram13_checked

def box17503_1_gram3 : Tree 11 := .split 1 0x8731 1 10 (39569293513950) box17503_1_gram4 box17503_1_gram5
theorem box17503_1_gram3_checked : box17503_1_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram3_run box17503_1_gram3_left_eq box17503_1_gram3_right_eq box17503_1_gram4_checked box17503_1_gram5_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
