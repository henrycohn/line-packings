module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04.Bounds

/-! # Gram checks for row 27719 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_4_gram6_run : box27719_4_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram0_right

private def box27719_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram0_right 0 0 1 6 (114066519206825) false).map Grid.toRows)
private def box27719_4_gram6_left : Option (Grid 12) := box27719_4_gram6_leftRows.map Grid.ofRows
private theorem box27719_4_gram6_left_eq : splitChild? row27719Orientation.signs box27719_4_gram0_right 0 0 1 6 (114066519206825) false = box27719_4_gram6_left := by decide +kernel

private def box27719_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram0_right 0 0 1 6 (114066519206825) true).map Grid.toRows)
private def box27719_4_gram6_right : Option (Grid 12) := box27719_4_gram6_rightRows.map Grid.ofRows
private theorem box27719_4_gram6_right_eq : splitChild? row27719Orientation.signs box27719_4_gram0_right 0 0 1 6 (114066519206825) true = box27719_4_gram6_right := by decide +kernel

private def box27719_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram6_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_4_gram7_run0 : Option (Grid 12) := box27719_4_gram7_run0Rows.map Grid.ofRows
private theorem box27719_4_gram7_run0_eq : (box27719_4_gram6_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_4_gram7_run0 := by decide +kernel

private theorem box27719_4_gram7_run : box27719_4_gram6_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_4_gram7_run0 :=
  box27719_4_gram7_run0_eq

private def box27719_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram7_run0 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27719_4_gram7_left : Option (Grid 12) := box27719_4_gram7_leftRows.map Grid.ofRows
private theorem box27719_4_gram7_left_eq : splitChild? row27719Orientation.signs box27719_4_gram7_run0 0 0 0 6 (158702531986860) false = box27719_4_gram7_left := by decide +kernel

private def box27719_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram7_run0 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27719_4_gram7_right : Option (Grid 12) := box27719_4_gram7_rightRows.map Grid.ofRows
private theorem box27719_4_gram7_right_eq : splitChild? row27719Orientation.signs box27719_4_gram7_run0 0 0 0 6 (158702531986860) true = box27719_4_gram7_right := by decide +kernel

private def box27719_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram7_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_4_gram8_run0 : Option (Grid 12) := box27719_4_gram8_run0Rows.map Grid.ofRows
private theorem box27719_4_gram8_run0_eq : (box27719_4_gram7_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_4_gram8_run0 := by decide +kernel

private theorem box27719_4_gram8_run : box27719_4_gram7_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_4_gram8_run0 :=
  box27719_4_gram8_run0_eq

private def box27719_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram8_run0 0 0 1 6 (68282247473649) false).map Grid.toRows)
private def box27719_4_gram8_left : Option (Grid 12) := box27719_4_gram8_leftRows.map Grid.ofRows
private theorem box27719_4_gram8_left_eq : splitChild? row27719Orientation.signs box27719_4_gram8_run0 0 0 1 6 (68282247473649) false = box27719_4_gram8_left := by decide +kernel

private def box27719_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram8_run0 0 0 1 6 (68282247473649) true).map Grid.toRows)
private def box27719_4_gram8_right : Option (Grid 12) := box27719_4_gram8_rightRows.map Grid.ofRows
private theorem box27719_4_gram8_right_eq : splitChild? row27719Orientation.signs box27719_4_gram8_run0 0 0 1 6 (68282247473649) true = box27719_4_gram8_right := by decide +kernel

private def box27719_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram8_left.bind (run row27719Orientation.signs 8 0xa983a051a386a186a165ba6150616310))).map Grid.toRows)
private def box27719_4_gram9_run0 : Option (Grid 12) := box27719_4_gram9_run0Rows.map Grid.ofRows
private theorem box27719_4_gram9_run0_eq : (box27719_4_gram8_left.bind (run row27719Orientation.signs 8 0xa983a051a386a186a165ba6150616310)) = box27719_4_gram9_run0 := by decide +kernel

private theorem box27719_4_gram9_run : box27719_4_gram8_left.bind (run row27719Orientation.signs 8 0xa983a051a386a186a165ba6150616310) = box27719_4_gram9_run0 :=
  box27719_4_gram9_run0_eq

private def box27719_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram9_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27719_4_gram9_left : Option (Grid 12) := box27719_4_gram9_leftRows.map Grid.ofRows
private theorem box27719_4_gram9_left_eq : splitChild? row27719Orientation.signs box27719_4_gram9_run0 0 0 0 6 (135236266643701) false = box27719_4_gram9_left := by decide +kernel

private def box27719_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram9_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27719_4_gram9_right : Option (Grid 12) := box27719_4_gram9_rightRows.map Grid.ofRows
private theorem box27719_4_gram9_right_eq : splitChild? row27719Orientation.signs box27719_4_gram9_run0 0 0 0 6 (135236266643701) true = box27719_4_gram9_right := by decide +kernel

private def box27719_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram9_left.bind (run row27719Orientation.signs 9 0x106363b9b3a8b3a5ba6596a3a65396a06310))).map Grid.toRows)
private def box27719_4_gram10_run0 : Option (Grid 12) := box27719_4_gram10_run0Rows.map Grid.ofRows
private theorem box27719_4_gram10_run0_eq : (box27719_4_gram9_left.bind (run row27719Orientation.signs 9 0x106363b9b3a8b3a5ba6596a3a65396a06310)) = box27719_4_gram10_run0 := by decide +kernel

private theorem box27719_4_gram10_run : box27719_4_gram9_left.bind (run row27719Orientation.signs 9 0x106363b9b3a8b3a5ba6596a3a65396a06310) = box27719_4_gram10_run0 :=
  box27719_4_gram10_run0_eq

def box27719_4_gram10 : Tree 12 := .close 9 0x106363b9b3a8b3a5ba6596a3a65396a06310
private theorem box27719_4_gram10_checked : box27719_4_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram10_run (by decide +kernel)

private def box27719_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram9_right.bind (run row27719Orientation.signs 29 0xb42042a7a490a940a953a472a9b0a3b842a7a2b5a983a051b321a4b042b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310))).map Grid.toRows)
private def box27719_4_gram11_run0 : Option (Grid 12) := box27719_4_gram11_run0Rows.map Grid.ofRows
private theorem box27719_4_gram11_run0_eq : (box27719_4_gram9_right.bind (run row27719Orientation.signs 29 0xb42042a7a490a940a953a472a9b0a3b842a7a2b5a983a051b321a4b042b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310)) = box27719_4_gram11_run0 := by decide +kernel

private theorem box27719_4_gram11_run : box27719_4_gram9_right.bind (run row27719Orientation.signs 29 0xb42042a7a490a940a953a472a9b0a3b842a7a2b5a983a051b321a4b042b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310) = box27719_4_gram11_run0 :=
  box27719_4_gram11_run0_eq

def box27719_4_gram11 : Tree 12 := .close 29 0xb42042a7a490a940a953a472a9b0a3b842a7a2b5a983a051b321a4b042b0b4903210b3a852b6a386ba65a653b062b2615261b061506121606310
private theorem box27719_4_gram11_checked : box27719_4_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram11_run (by decide +kernel)

def box27719_4_gram9 : Tree 12 := .split 8 0xa983a051a386a186a165ba6150616310 0 6 (135236266643701) box27719_4_gram10 box27719_4_gram11
private theorem box27719_4_gram9_checked : box27719_4_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram9_run box27719_4_gram9_left_eq box27719_4_gram9_right_eq box27719_4_gram10_checked box27719_4_gram11_checked

private def box27719_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram8_right.bind (run row27719Orientation.signs 6 0x84b986b16451b490b165b061))).map Grid.toRows)
private def box27719_4_gram12_run0 : Option (Grid 12) := box27719_4_gram12_run0Rows.map Grid.ofRows
private theorem box27719_4_gram12_run0_eq : (box27719_4_gram8_right.bind (run row27719Orientation.signs 6 0x84b986b16451b490b165b061)) = box27719_4_gram12_run0 := by decide +kernel

private theorem box27719_4_gram12_run : box27719_4_gram8_right.bind (run row27719Orientation.signs 6 0x84b986b16451b490b165b061) = box27719_4_gram12_run0 :=
  box27719_4_gram12_run0_eq

private def box27719_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram12_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27719_4_gram12_left : Option (Grid 12) := box27719_4_gram12_leftRows.map Grid.ofRows
private theorem box27719_4_gram12_left_eq : splitChild? row27719Orientation.signs box27719_4_gram12_run0 0 0 0 6 (135236266643701) false = box27719_4_gram12_left := by decide +kernel

private def box27719_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram12_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27719_4_gram12_right : Option (Grid 12) := box27719_4_gram12_rightRows.map Grid.ofRows
private theorem box27719_4_gram12_right_eq : splitChild? row27719Orientation.signs box27719_4_gram12_run0 0 0 0 6 (135236266643701) true = box27719_4_gram12_right := by decide +kernel

private def box27719_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram12_left.bind (run row27719Orientation.signs 21 0x631063b9b3a8b3656083ba639653b361806163b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310))).map Grid.toRows)
private def box27719_4_gram13_run0 : Option (Grid 12) := box27719_4_gram13_run0Rows.map Grid.ofRows
private theorem box27719_4_gram13_run0_eq : (box27719_4_gram12_left.bind (run row27719Orientation.signs 21 0x631063b9b3a8b3656083ba639653b361806163b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310)) = box27719_4_gram13_run0 := by decide +kernel

private theorem box27719_4_gram13_run : box27719_4_gram12_left.bind (run row27719Orientation.signs 21 0x631063b9b3a8b3656083ba639653b361806163b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310) = box27719_4_gram13_run0 :=
  box27719_4_gram13_run0_eq

def box27719_4_gram13 : Tree 12 := .close 21 0x631063b9b3a8b3656083ba639653b361806163b9a3b8b3a8b3a5ba6596a3a983ba61a386a186a6536310
private theorem box27719_4_gram13_checked : box27719_4_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram13_run (by decide +kernel)

private def box27719_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram12_right.bind (run row27719Orientation.signs 5 0x84b1b490a386b0616310))).map Grid.toRows)
private def box27719_4_gram14_run0 : Option (Grid 12) := box27719_4_gram14_run0Rows.map Grid.ofRows
private theorem box27719_4_gram14_run0_eq : (box27719_4_gram12_right.bind (run row27719Orientation.signs 5 0x84b1b490a386b0616310)) = box27719_4_gram14_run0 := by decide +kernel

private theorem box27719_4_gram14_run : box27719_4_gram12_right.bind (run row27719Orientation.signs 5 0x84b1b490a386b0616310) = box27719_4_gram14_run0 :=
  box27719_4_gram14_run0_eq

private def box27719_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram14_run0 0 0 1 6 (91174383340237) false).map Grid.toRows)
private def box27719_4_gram14_left : Option (Grid 12) := box27719_4_gram14_leftRows.map Grid.ofRows
private theorem box27719_4_gram14_left_eq : splitChild? row27719Orientation.signs box27719_4_gram14_run0 0 0 1 6 (91174383340237) false = box27719_4_gram14_left := by decide +kernel

private def box27719_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram14_run0 0 0 1 6 (91174383340237) true).map Grid.toRows)
private def box27719_4_gram14_right : Option (Grid 12) := box27719_4_gram14_rightRows.map Grid.ofRows
private theorem box27719_4_gram14_right_eq : splitChild? row27719Orientation.signs box27719_4_gram14_run0 0 0 1 6 (91174383340237) true = box27719_4_gram14_right := by decide +kernel

private def box27719_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram14_left.bind (run row27719Orientation.signs 20 0x604264b142b1b49042a7a486a2b5ba65b1655263a65386b164b16481ba61b2615261b06121606310))).map Grid.toRows)
private def box27719_4_gram15_run0 : Option (Grid 12) := box27719_4_gram15_run0Rows.map Grid.ofRows
private theorem box27719_4_gram15_run0_eq : (box27719_4_gram14_left.bind (run row27719Orientation.signs 20 0x604264b142b1b49042a7a486a2b5ba65b1655263a65386b164b16481ba61b2615261b06121606310)) = box27719_4_gram15_run0 := by decide +kernel

private theorem box27719_4_gram15_run : box27719_4_gram14_left.bind (run row27719Orientation.signs 20 0x604264b142b1b49042a7a486a2b5ba65b1655263a65386b164b16481ba61b2615261b06121606310) = box27719_4_gram15_run0 :=
  box27719_4_gram15_run0_eq

def box27719_4_gram15 : Tree 12 := .close 20 0x604264b142b1b49042a7a486a2b5ba65b1655263a65386b164b16481ba61b2615261b06121606310
private theorem box27719_4_gram15_checked : box27719_4_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram15_run (by decide +kernel)

private def box27719_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram14_right.bind (run row27719Orientation.signs 15 0x604264b1b42142a7a486b165a25386b142b16481b2615261326121606310))).map Grid.toRows)
private def box27719_4_gram16_run0 : Option (Grid 12) := box27719_4_gram16_run0Rows.map Grid.ofRows
private theorem box27719_4_gram16_run0_eq : (box27719_4_gram14_right.bind (run row27719Orientation.signs 15 0x604264b1b42142a7a486b165a25386b142b16481b2615261326121606310)) = box27719_4_gram16_run0 := by decide +kernel

private theorem box27719_4_gram16_run : box27719_4_gram14_right.bind (run row27719Orientation.signs 15 0x604264b1b42142a7a486b165a25386b142b16481b2615261326121606310) = box27719_4_gram16_run0 :=
  box27719_4_gram16_run0_eq

def box27719_4_gram16 : Tree 12 := .close 15 0x604264b1b42142a7a486b165a25386b142b16481b2615261326121606310
private theorem box27719_4_gram16_checked : box27719_4_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram16_run (by decide +kernel)

def box27719_4_gram14 : Tree 12 := .split 5 0x84b1b490a386b0616310 1 6 (91174383340237) box27719_4_gram15 box27719_4_gram16
private theorem box27719_4_gram14_checked : box27719_4_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram14_run box27719_4_gram14_left_eq box27719_4_gram14_right_eq box27719_4_gram15_checked box27719_4_gram16_checked

def box27719_4_gram12 : Tree 12 := .split 6 0x84b986b16451b490b165b061 0 6 (135236266643701) box27719_4_gram13 box27719_4_gram14
private theorem box27719_4_gram12_checked : box27719_4_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram12_run box27719_4_gram12_left_eq box27719_4_gram12_right_eq box27719_4_gram13_checked box27719_4_gram14_checked

def box27719_4_gram8 : Tree 12 := .split 1 0xb065 1 6 (68282247473649) box27719_4_gram9 box27719_4_gram12
private theorem box27719_4_gram8_checked : box27719_4_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram8_run box27719_4_gram8_left_eq box27719_4_gram8_right_eq box27719_4_gram9_checked box27719_4_gram12_checked

private def box27719_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram7_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_4_gram17_run0 : Option (Grid 12) := box27719_4_gram17_run0Rows.map Grid.ofRows
private theorem box27719_4_gram17_run0_eq : (box27719_4_gram7_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_4_gram17_run0 := by decide +kernel

private theorem box27719_4_gram17_run : box27719_4_gram7_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_4_gram17_run0 :=
  box27719_4_gram17_run0_eq

private def box27719_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram17_run0 0 0 1 6 (69580132827071) false).map Grid.toRows)
private def box27719_4_gram17_left : Option (Grid 12) := box27719_4_gram17_leftRows.map Grid.ofRows
private theorem box27719_4_gram17_left_eq : splitChild? row27719Orientation.signs box27719_4_gram17_run0 0 0 1 6 (69580132827071) false = box27719_4_gram17_left := by decide +kernel

private def box27719_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram17_run0 0 0 1 6 (69580132827071) true).map Grid.toRows)
private def box27719_4_gram17_right : Option (Grid 12) := box27719_4_gram17_rightRows.map Grid.ofRows
private theorem box27719_4_gram17_right_eq : splitChild? row27719Orientation.signs box27719_4_gram17_run0 0 0 1 6 (69580132827071) true = box27719_4_gram17_right := by decide +kernel

private def box27719_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram17_left.bind (run row27719Orientation.signs 15 0x602121b0b26121b0b261a05121b082b6a165b065b261b061506163512160))).map Grid.toRows)
private def box27719_4_gram18_run0 : Option (Grid 12) := box27719_4_gram18_run0Rows.map Grid.ofRows
private theorem box27719_4_gram18_run0_eq : (box27719_4_gram17_left.bind (run row27719Orientation.signs 15 0x602121b0b26121b0b261a05121b082b6a165b065b261b061506163512160)) = box27719_4_gram18_run0 := by decide +kernel

private theorem box27719_4_gram18_run : box27719_4_gram17_left.bind (run row27719Orientation.signs 15 0x602121b0b26121b0b261a05121b082b6a165b065b261b061506163512160) = box27719_4_gram18_run0 :=
  box27719_4_gram18_run0_eq

private def box27719_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram18_run0 0 0 0 6 (181022549601810) false).map Grid.toRows)
private def box27719_4_gram18_left : Option (Grid 12) := box27719_4_gram18_leftRows.map Grid.ofRows
private theorem box27719_4_gram18_left_eq : splitChild? row27719Orientation.signs box27719_4_gram18_run0 0 0 0 6 (181022549601810) false = box27719_4_gram18_left := by decide +kernel

private def box27719_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram18_run0 0 0 0 6 (181022549601810) true).map Grid.toRows)
private def box27719_4_gram18_right : Option (Grid 12) := box27719_4_gram18_rightRows.map Grid.ofRows
private theorem box27719_4_gram18_right_eq : splitChild? row27719Orientation.signs box27719_4_gram18_run0 0 0 0 6 (181022549601810) true = box27719_4_gram18_right := by decide +kernel

private theorem box27719_4_gram19_run : box27719_4_gram18_left.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram18_left :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram18_left

private def box27719_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram18_left 0 0 1 6 (47336939637194) false).map Grid.toRows)
private def box27719_4_gram19_left : Option (Grid 12) := box27719_4_gram19_leftRows.map Grid.ofRows
private theorem box27719_4_gram19_left_eq : splitChild? row27719Orientation.signs box27719_4_gram18_left 0 0 1 6 (47336939637194) false = box27719_4_gram19_left := by decide +kernel

private def box27719_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram18_left 0 0 1 6 (47336939637194) true).map Grid.toRows)
private def box27719_4_gram19_right : Option (Grid 12) := box27719_4_gram19_rightRows.map Grid.ofRows
private theorem box27719_4_gram19_right_eq : splitChild? row27719Orientation.signs box27719_4_gram18_left 0 0 1 6 (47336939637194) true = box27719_4_gram19_right := by decide +kernel

private def box27719_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram19_left.bind (run row27719Orientation.signs 17 0x42a7a2b5ba65a6535261a4b042b0b490531052b6b065a065ba61b261506163512160))).map Grid.toRows)
private def box27719_4_gram20_run0 : Option (Grid 12) := box27719_4_gram20_run0Rows.map Grid.ofRows
private theorem box27719_4_gram20_run0_eq : (box27719_4_gram19_left.bind (run row27719Orientation.signs 17 0x42a7a2b5ba65a6535261a4b042b0b490531052b6b065a065ba61b261506163512160)) = box27719_4_gram20_run0 := by decide +kernel

private theorem box27719_4_gram20_run : box27719_4_gram19_left.bind (run row27719Orientation.signs 17 0x42a7a2b5ba65a6535261a4b042b0b490531052b6b065a065ba61b261506163512160) = box27719_4_gram20_run0 :=
  box27719_4_gram20_run0_eq

def box27719_4_gram20 : Tree 12 := .close 17 0x42a7a2b5ba65a6535261a4b042b0b490531052b6b065a065ba61b261506163512160
private theorem box27719_4_gram20_checked : box27719_4_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram20_run (by decide +kernel)

private def box27719_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram19_right.bind (run row27719Orientation.signs 25 0xb24121b042a7a28382b1b261a4b021b0b4903210a386816386b1b061a05121b0a186b165b065b2613261b061506121606310))).map Grid.toRows)
private def box27719_4_gram21_run0 : Option (Grid 12) := box27719_4_gram21_run0Rows.map Grid.ofRows
private theorem box27719_4_gram21_run0_eq : (box27719_4_gram19_right.bind (run row27719Orientation.signs 25 0xb24121b042a7a28382b1b261a4b021b0b4903210a386816386b1b061a05121b0a186b165b065b2613261b061506121606310)) = box27719_4_gram21_run0 := by decide +kernel

private theorem box27719_4_gram21_run : box27719_4_gram19_right.bind (run row27719Orientation.signs 25 0xb24121b042a7a28382b1b261a4b021b0b4903210a386816386b1b061a05121b0a186b165b065b2613261b061506121606310) = box27719_4_gram21_run0 :=
  box27719_4_gram21_run0_eq

def box27719_4_gram21 : Tree 12 := .close 25 0xb24121b042a7a28382b1b261a4b021b0b4903210a386816386b1b061a05121b0a186b165b065b2613261b061506121606310
private theorem box27719_4_gram21_checked : box27719_4_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram21_run (by decide +kernel)

def box27719_4_gram19 : Tree 12 := .split 0 0x0 1 6 (47336939637194) box27719_4_gram20 box27719_4_gram21
private theorem box27719_4_gram19_checked : box27719_4_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram19_run box27719_4_gram19_left_eq box27719_4_gram19_right_eq box27719_4_gram20_checked box27719_4_gram21_checked

private def box27719_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram18_right.bind (run row27719Orientation.signs 27 0xb490b42042a7a28382b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310))).map Grid.toRows)
private def box27719_4_gram22_run0 : Option (Grid 12) := box27719_4_gram22_run0Rows.map Grid.ofRows
private theorem box27719_4_gram22_run0_eq : (box27719_4_gram18_right.bind (run row27719Orientation.signs 27 0xb490b42042a7a28382b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310)) = box27719_4_gram22_run0 := by decide +kernel

private theorem box27719_4_gram22_run : box27719_4_gram18_right.bind (run row27719Orientation.signs 27 0xb490b42042a7a28382b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310) = box27719_4_gram22_run0 :=
  box27719_4_gram22_run0_eq

def box27719_4_gram22 : Tree 12 := .close 27 0xb490b42042a7a28382b140b1b2613261b0616021a4b021b0b49063103210a386b165b065816386b1b261b06150616021216061206310
private theorem box27719_4_gram22_checked : box27719_4_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram22_run (by decide +kernel)

def box27719_4_gram18 : Tree 12 := .split 15 0x602121b0b26121b0b261a05121b082b6a165b065b261b061506163512160 0 6 (181022549601810) box27719_4_gram19 box27719_4_gram22
private theorem box27719_4_gram18_checked : box27719_4_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram18_run box27719_4_gram18_left_eq box27719_4_gram18_right_eq box27719_4_gram19_checked box27719_4_gram22_checked

private def box27719_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram17_right.bind (run row27719Orientation.signs 5 0x86b184b1b165b0655061))).map Grid.toRows)
private def box27719_4_gram23_run0 : Option (Grid 12) := box27719_4_gram23_run0Rows.map Grid.ofRows
private theorem box27719_4_gram23_run0_eq : (box27719_4_gram17_right.bind (run row27719Orientation.signs 5 0x86b184b1b165b0655061)) = box27719_4_gram23_run0 := by decide +kernel

private theorem box27719_4_gram23_run : box27719_4_gram17_right.bind (run row27719Orientation.signs 5 0x86b184b1b165b0655061) = box27719_4_gram23_run0 :=
  box27719_4_gram23_run0_eq

private def box27719_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram23_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27719_4_gram23_left : Option (Grid 12) := box27719_4_gram23_leftRows.map Grid.ofRows
private theorem box27719_4_gram23_left_eq : splitChild? row27719Orientation.signs box27719_4_gram23_run0 0 0 0 6 (182168797330018) false = box27719_4_gram23_left := by decide +kernel

private def box27719_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram23_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27719_4_gram23_right : Option (Grid 12) := box27719_4_gram23_rightRows.map Grid.ofRows
private theorem box27719_4_gram23_right_eq : splitChild? row27719Orientation.signs box27719_4_gram23_run0 0 0 0 6 (182168797330018) true = box27719_4_gram23_right := by decide +kernel

private def box27719_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram23_left.bind (run row27719Orientation.signs 13 0x84b164b1648184b964b242b0b4903210a386b261b06121606310))).map Grid.toRows)
private def box27719_4_gram24_run0 : Option (Grid 12) := box27719_4_gram24_run0Rows.map Grid.ofRows
private theorem box27719_4_gram24_run0_eq : (box27719_4_gram23_left.bind (run row27719Orientation.signs 13 0x84b164b1648184b964b242b0b4903210a386b261b06121606310)) = box27719_4_gram24_run0 := by decide +kernel

private theorem box27719_4_gram24_run : box27719_4_gram23_left.bind (run row27719Orientation.signs 13 0x84b164b1648184b964b242b0b4903210a386b261b06121606310) = box27719_4_gram24_run0 :=
  box27719_4_gram24_run0_eq

private def box27719_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram24_run0 0 0 1 6 (91823326016948) false).map Grid.toRows)
private def box27719_4_gram24_left : Option (Grid 12) := box27719_4_gram24_leftRows.map Grid.ofRows
private theorem box27719_4_gram24_left_eq : splitChild? row27719Orientation.signs box27719_4_gram24_run0 0 0 1 6 (91823326016948) false = box27719_4_gram24_left := by decide +kernel

private def box27719_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram24_run0 0 0 1 6 (91823326016948) true).map Grid.toRows)
private def box27719_4_gram24_right : Option (Grid 12) := box27719_4_gram24_rightRows.map Grid.ofRows
private theorem box27719_4_gram24_right_eq : splitChild? row27719Orientation.signs box27719_4_gram24_run0 0 0 1 6 (91823326016948) true = box27719_4_gram24_right := by decide +kernel

private def box27719_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram24_left.bind (run row27719Orientation.signs 14 0x42a7a486a25386b184b164b142b1b2615261b4903210b165b0612160))).map Grid.toRows)
private def box27719_4_gram25_run0 : Option (Grid 12) := box27719_4_gram25_run0Rows.map Grid.ofRows
private theorem box27719_4_gram25_run0_eq : (box27719_4_gram24_left.bind (run row27719Orientation.signs 14 0x42a7a486a25386b184b164b142b1b2615261b4903210b165b0612160)) = box27719_4_gram25_run0 := by decide +kernel

private theorem box27719_4_gram25_run : box27719_4_gram24_left.bind (run row27719Orientation.signs 14 0x42a7a486a25386b184b164b142b1b2615261b4903210b165b0612160) = box27719_4_gram25_run0 :=
  box27719_4_gram25_run0_eq

def box27719_4_gram25 : Tree 12 := .close 14 0x42a7a486a25386b184b164b142b1b2615261b4903210b165b0612160
private theorem box27719_4_gram25_checked : box27719_4_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram25_run (by decide +kernel)

private def box27719_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram24_right.bind (run row27719Orientation.signs 11 0xb241b490b24042a7a486b165a25364815261b0612160))).map Grid.toRows)
private def box27719_4_gram26_run0 : Option (Grid 12) := box27719_4_gram26_run0Rows.map Grid.ofRows
private theorem box27719_4_gram26_run0_eq : (box27719_4_gram24_right.bind (run row27719Orientation.signs 11 0xb241b490b24042a7a486b165a25364815261b0612160)) = box27719_4_gram26_run0 := by decide +kernel

private theorem box27719_4_gram26_run : box27719_4_gram24_right.bind (run row27719Orientation.signs 11 0xb241b490b24042a7a486b165a25364815261b0612160) = box27719_4_gram26_run0 :=
  box27719_4_gram26_run0_eq

def box27719_4_gram26 : Tree 12 := .close 11 0xb241b490b24042a7a486b165a25364815261b0612160
private theorem box27719_4_gram26_checked : box27719_4_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram26_run (by decide +kernel)

def box27719_4_gram24 : Tree 12 := .split 13 0x84b164b1648184b964b242b0b4903210a386b261b06121606310 1 6 (91823326016948) box27719_4_gram25 box27719_4_gram26
private theorem box27719_4_gram24_checked : box27719_4_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram24_run box27719_4_gram24_left_eq box27719_4_gram24_right_eq box27719_4_gram25_checked box27719_4_gram26_checked

private theorem box27719_4_gram27_run : box27719_4_gram23_right.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram23_right :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram23_right

private def box27719_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram23_right 0 0 1 6 (91823326016948) false).map Grid.toRows)
private def box27719_4_gram27_left : Option (Grid 12) := box27719_4_gram27_leftRows.map Grid.ofRows
private theorem box27719_4_gram27_left_eq : splitChild? row27719Orientation.signs box27719_4_gram23_right 0 0 1 6 (91823326016948) false = box27719_4_gram27_left := by decide +kernel

private def box27719_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram23_right 0 0 1 6 (91823326016948) true).map Grid.toRows)
private def box27719_4_gram27_right : Option (Grid 12) := box27719_4_gram27_rightRows.map Grid.ofRows
private theorem box27719_4_gram27_right_eq : splitChild? row27719Orientation.signs box27719_4_gram23_right 0 0 1 6 (91823326016948) true = box27719_4_gram27_right := by decide +kernel

private def box27719_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram27_left.bind (run row27719Orientation.signs 32 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1a051632121b0b490a4903210a386a186b493a983a263816386b143b1b2615261b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310))).map Grid.toRows)
private def box27719_4_gram28_run0 : Option (Grid 12) := box27719_4_gram28_run0Rows.map Grid.ofRows
private theorem box27719_4_gram28_run0_eq : (box27719_4_gram27_left.bind (run row27719Orientation.signs 32 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1a051632121b0b490a4903210a386a186b493a983a263816386b143b1b2615261b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310)) = box27719_4_gram28_run0 := by decide +kernel

private def box27719_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram28_run0.bind (run row27719Orientation.signs 13 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1))).map Grid.toRows)
private def box27719_4_gram28_run32 : Option (Grid 12) := box27719_4_gram28_run32Rows.map Grid.ofRows
private theorem box27719_4_gram28_run32_eq : (box27719_4_gram28_run0.bind (run row27719Orientation.signs 13 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1)) = box27719_4_gram28_run32 := by decide +kernel

private theorem box27719_4_gram28_run : box27719_4_gram27_left.bind (run row27719Orientation.signs 45 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1a051632121b0b490a4903210a386a186b493a983a263816386b143b1b2615261b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310) = box27719_4_gram28_run32 :=
  run_from_eq row27719Orientation.signs 32 13 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1a051632121b0b490a4903210a386a186b493a983a263816386b143b1b2615261b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310 box27719_4_gram28_run0_eq (box27719_4_gram28_run32_eq)

def box27719_4_gram28 : Tree 12 := .close 45 0x21a5a274a4725261a251a490a94042a7a263a953a47242b140b1a051632121b0b490a4903210a386a186b493a983a263816386b143b1b2615261b061a051b32121b03210a386a186b165816386b1b2613261b061506121606310
private theorem box27719_4_gram28_checked : box27719_4_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram28_run (by decide +kernel)

private def box27719_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram27_right.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b1b261321084b96451b4905490a386b165b061506121606310))).map Grid.toRows)
private def box27719_4_gram29_run0 : Option (Grid 12) := box27719_4_gram29_run0Rows.map Grid.ofRows
private theorem box27719_4_gram29_run0_eq : (box27719_4_gram27_right.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b1b261321084b96451b4905490a386b165b061506121606310)) = box27719_4_gram29_run0 := by decide +kernel

private theorem box27719_4_gram29_run : box27719_4_gram27_right.bind (run row27719Orientation.signs 18 0x42a7a486a26384b164b142b1b261321084b96451b4905490a386b165b061506121606310) = box27719_4_gram29_run0 :=
  box27719_4_gram29_run0_eq

def box27719_4_gram29 : Tree 12 := .close 18 0x42a7a486a26384b164b142b1b261321084b96451b4905490a386b165b061506121606310
private theorem box27719_4_gram29_checked : box27719_4_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram29_run (by decide +kernel)

def box27719_4_gram27 : Tree 12 := .split 0 0x0 1 6 (91823326016948) box27719_4_gram28 box27719_4_gram29
private theorem box27719_4_gram27_checked : box27719_4_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram27_run box27719_4_gram27_left_eq box27719_4_gram27_right_eq box27719_4_gram28_checked box27719_4_gram29_checked

def box27719_4_gram23 : Tree 12 := .split 5 0x86b184b1b165b0655061 0 6 (182168797330018) box27719_4_gram24 box27719_4_gram27
private theorem box27719_4_gram23_checked : box27719_4_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram23_run box27719_4_gram23_left_eq box27719_4_gram23_right_eq box27719_4_gram24_checked box27719_4_gram27_checked

def box27719_4_gram17 : Tree 12 := .split 1 0x6120 1 6 (69580132827071) box27719_4_gram18 box27719_4_gram23
private theorem box27719_4_gram17_checked : box27719_4_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram17_run box27719_4_gram17_left_eq box27719_4_gram17_right_eq box27719_4_gram18_checked box27719_4_gram23_checked

def box27719_4_gram7 : Tree 12 := .split 1 0x5061 0 6 (158702531986860) box27719_4_gram8 box27719_4_gram17
private theorem box27719_4_gram7_checked : box27719_4_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram7_run box27719_4_gram7_left_eq box27719_4_gram7_right_eq box27719_4_gram8_checked box27719_4_gram17_checked

private theorem box27719_4_gram30_run : box27719_4_gram6_right.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram6_right :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram6_right

private def box27719_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram6_right 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27719_4_gram30_left : Option (Grid 12) := box27719_4_gram30_leftRows.map Grid.ofRows
private theorem box27719_4_gram30_left_eq : splitChild? row27719Orientation.signs box27719_4_gram6_right 0 0 0 6 (158702531986860) false = box27719_4_gram30_left := by decide +kernel

private def box27719_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram6_right 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27719_4_gram30_right : Option (Grid 12) := box27719_4_gram30_rightRows.map Grid.ofRows
private theorem box27719_4_gram30_right_eq : splitChild? row27719Orientation.signs box27719_4_gram6_right 0 0 0 6 (158702531986860) true = box27719_4_gram30_right := by decide +kernel

private theorem box27719_4_gram31_run : box27719_4_gram30_left.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram30_left :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram30_left

private def box27719_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram30_left 0 0 1 6 (159850790940001) false).map Grid.toRows)
private def box27719_4_gram31_left : Option (Grid 12) := box27719_4_gram31_leftRows.map Grid.ofRows
private theorem box27719_4_gram31_left_eq : splitChild? row27719Orientation.signs box27719_4_gram30_left 0 0 1 6 (159850790940001) false = box27719_4_gram31_left := by decide +kernel

private def box27719_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram30_left 0 0 1 6 (159850790940001) true).map Grid.toRows)
private def box27719_4_gram31_right : Option (Grid 12) := box27719_4_gram31_rightRows.map Grid.ofRows
private theorem box27719_4_gram31_right_eq : splitChild? row27719Orientation.signs box27719_4_gram30_left 0 0 1 6 (159850790940001) true = box27719_4_gram31_right := by decide +kernel

private def box27719_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram31_left.bind (run row27719Orientation.signs 14 0xa486648184b164b16451b49084b9b061b4905490b165b06580615061))).map Grid.toRows)
private def box27719_4_gram32_run0 : Option (Grid 12) := box27719_4_gram32_run0Rows.map Grid.ofRows
private theorem box27719_4_gram32_run0_eq : (box27719_4_gram31_left.bind (run row27719Orientation.signs 14 0xa486648184b164b16451b49084b9b061b4905490b165b06580615061)) = box27719_4_gram32_run0 := by decide +kernel

private theorem box27719_4_gram32_run : box27719_4_gram31_left.bind (run row27719Orientation.signs 14 0xa486648184b164b16451b49084b9b061b4905490b165b06580615061) = box27719_4_gram32_run0 :=
  box27719_4_gram32_run0_eq

private def box27719_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram32_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27719_4_gram32_left : Option (Grid 12) := box27719_4_gram32_leftRows.map Grid.ofRows
private theorem box27719_4_gram32_left_eq : splitChild? row27719Orientation.signs box27719_4_gram32_run0 0 0 0 6 (135236266643701) false = box27719_4_gram32_left := by decide +kernel

private def box27719_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram32_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27719_4_gram32_right : Option (Grid 12) := box27719_4_gram32_rightRows.map Grid.ofRows
private theorem box27719_4_gram32_right_eq : splitChild? row27719Orientation.signs box27719_4_gram32_run0 0 0 0 6 (135236266643701) true = box27719_4_gram32_right := by decide +kernel

private def box27719_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram32_left.bind (run row27719Orientation.signs 19 0x84a6a47676424260642042a7a486a26384b164b1b490426064103210a38640b1b06121606310))).map Grid.toRows)
private def box27719_4_gram33_run0 : Option (Grid 12) := box27719_4_gram33_run0Rows.map Grid.ofRows
private theorem box27719_4_gram33_run0_eq : (box27719_4_gram32_left.bind (run row27719Orientation.signs 19 0x84a6a47676424260642042a7a486a26384b164b1b490426064103210a38640b1b06121606310)) = box27719_4_gram33_run0 := by decide +kernel

private theorem box27719_4_gram33_run : box27719_4_gram32_left.bind (run row27719Orientation.signs 19 0x84a6a47676424260642042a7a486a26384b164b1b490426064103210a38640b1b06121606310) = box27719_4_gram33_run0 :=
  box27719_4_gram33_run0_eq

def box27719_4_gram33 : Tree 12 := .close 19 0x84a6a47676424260642042a7a486a26384b164b1b490426064103210a38640b1b06121606310
private theorem box27719_4_gram33_checked : box27719_4_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram33_run (by decide +kernel)

private def box27719_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram32_right.bind (run row27719Orientation.signs 24 0x6041642042a7a2634062321042a7a48621b484b164b142b1b49042a7b083a263b2613250a386b365b265526021606310))).map Grid.toRows)
private def box27719_4_gram34_run0 : Option (Grid 12) := box27719_4_gram34_run0Rows.map Grid.ofRows
private theorem box27719_4_gram34_run0_eq : (box27719_4_gram32_right.bind (run row27719Orientation.signs 24 0x6041642042a7a2634062321042a7a48621b484b164b142b1b49042a7b083a263b2613250a386b365b265526021606310)) = box27719_4_gram34_run0 := by decide +kernel

private theorem box27719_4_gram34_run : box27719_4_gram32_right.bind (run row27719Orientation.signs 24 0x6041642042a7a2634062321042a7a48621b484b164b142b1b49042a7b083a263b2613250a386b365b265526021606310) = box27719_4_gram34_run0 :=
  box27719_4_gram34_run0_eq

def box27719_4_gram34 : Tree 12 := .close 24 0x6041642042a7a2634062321042a7a48621b484b164b142b1b49042a7b083a263b2613250a386b365b265526021606310
private theorem box27719_4_gram34_checked : box27719_4_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram34_run (by decide +kernel)

def box27719_4_gram32 : Tree 12 := .split 14 0xa486648184b164b16451b49084b9b061b4905490b165b06580615061 0 6 (135236266643701) box27719_4_gram33 box27719_4_gram34
private theorem box27719_4_gram32_checked : box27719_4_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram32_run box27719_4_gram32_left_eq box27719_4_gram32_right_eq box27719_4_gram33_checked box27719_4_gram34_checked

private def box27719_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram31_right.bind (run row27719Orientation.signs 32 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a2633250b2402130642042a7a486b265a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310))).map Grid.toRows)
private def box27719_4_gram35_run0 : Option (Grid 12) := box27719_4_gram35_run0Rows.map Grid.ofRows
private theorem box27719_4_gram35_run0_eq : (box27719_4_gram31_right.bind (run row27719Orientation.signs 32 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a2633250b2402130642042a7a486b265a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310)) = box27719_4_gram35_run0 := by decide +kernel

private def box27719_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram35_run0.bind (run row27719Orientation.signs 21 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a263))).map Grid.toRows)
private def box27719_4_gram35_run32 : Option (Grid 12) := box27719_4_gram35_run32Rows.map Grid.ofRows
private theorem box27719_4_gram35_run32_eq : (box27719_4_gram35_run0.bind (run row27719Orientation.signs 21 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a263)) = box27719_4_gram35_run32 := by decide +kernel

private theorem box27719_4_gram35_run : box27719_4_gram31_right.bind (run row27719Orientation.signs 53 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a2633250b2402130642042a7a486b265a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310) = box27719_4_gram35_run32 :=
  run_from_eq row27719Orientation.signs 32 21 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a2633250b2402130642042a7a486b265a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310 box27719_4_gram35_run0_eq (box27719_4_gram35_run32_eq)

def box27719_4_gram35 : Tree 12 := .close 53 0x43212130321042a743a621b4b264a263a47264514251b240213054206320321042a752b6a48621b4a2633250b2402130642042a7a486b265a26352633250642042a7a486a263526384b16451b490325084b9526354b1b041b49054903210a386b165b065506121606310
private theorem box27719_4_gram35_checked : box27719_4_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram35_run (by decide +kernel)

def box27719_4_gram31 : Tree 12 := .split 0 0x0 1 6 (159850790940001) box27719_4_gram32 box27719_4_gram35
private theorem box27719_4_gram31_checked : box27719_4_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram31_run box27719_4_gram31_left_eq box27719_4_gram31_right_eq box27719_4_gram32_checked box27719_4_gram35_checked

private theorem box27719_4_gram36_run : box27719_4_gram30_right.bind (run row27719Orientation.signs 0 0x0) = box27719_4_gram30_right :=
  run_from_zero row27719Orientation.signs 0 box27719_4_gram30_right

private def box27719_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram30_right 0 0 1 6 (159850790940001) false).map Grid.toRows)
private def box27719_4_gram36_left : Option (Grid 12) := box27719_4_gram36_leftRows.map Grid.ofRows
private theorem box27719_4_gram36_left_eq : splitChild? row27719Orientation.signs box27719_4_gram30_right 0 0 1 6 (159850790940001) false = box27719_4_gram36_left := by decide +kernel

private def box27719_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram30_right 0 0 1 6 (159850790940001) true).map Grid.toRows)
private def box27719_4_gram36_right : Option (Grid 12) := box27719_4_gram36_rightRows.map Grid.ofRows
private theorem box27719_4_gram36_right_eq : splitChild? row27719Orientation.signs box27719_4_gram30_right 0 0 1 6 (159850790940001) true = box27719_4_gram36_right := by decide +kernel

private def box27719_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram36_left.bind (run row27719Orientation.signs 5 0x54b1b265b16552612160))).map Grid.toRows)
private def box27719_4_gram37_run0 : Option (Grid 12) := box27719_4_gram37_run0Rows.map Grid.ofRows
private theorem box27719_4_gram37_run0_eq : (box27719_4_gram36_left.bind (run row27719Orientation.signs 5 0x54b1b265b16552612160)) = box27719_4_gram37_run0 := by decide +kernel

private theorem box27719_4_gram37_run : box27719_4_gram36_left.bind (run row27719Orientation.signs 5 0x54b1b265b16552612160) = box27719_4_gram37_run0 :=
  box27719_4_gram37_run0_eq

private def box27719_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram37_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27719_4_gram37_left : Option (Grid 12) := box27719_4_gram37_leftRows.map Grid.ofRows
private theorem box27719_4_gram37_left_eq : splitChild? row27719Orientation.signs box27719_4_gram37_run0 0 0 0 6 (182168797330018) false = box27719_4_gram37_left := by decide +kernel

private def box27719_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram37_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27719_4_gram37_right : Option (Grid 12) := box27719_4_gram37_rightRows.map Grid.ofRows
private theorem box27719_4_gram37_right_eq : splitChild? row27719Orientation.signs box27719_4_gram37_run0 0 0 0 6 (182168797330018) true = box27719_4_gram37_right := by decide +kernel

private def box27719_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram37_left.bind (run row27719Orientation.signs 15 0x526384b1325084b95263b490b061645154903250a386b065506121606310))).map Grid.toRows)
private def box27719_4_gram38_run0 : Option (Grid 12) := box27719_4_gram38_run0Rows.map Grid.ofRows
private theorem box27719_4_gram38_run0_eq : (box27719_4_gram37_left.bind (run row27719Orientation.signs 15 0x526384b1325084b95263b490b061645154903250a386b065506121606310)) = box27719_4_gram38_run0 := by decide +kernel

private theorem box27719_4_gram38_run : box27719_4_gram37_left.bind (run row27719Orientation.signs 15 0x526384b1325084b95263b490b061645154903250a386b065506121606310) = box27719_4_gram38_run0 :=
  box27719_4_gram38_run0_eq

private def box27719_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram38_run0 0 0 1 6 (136958655073413) false).map Grid.toRows)
private def box27719_4_gram38_left : Option (Grid 12) := box27719_4_gram38_leftRows.map Grid.ofRows
private theorem box27719_4_gram38_left_eq : splitChild? row27719Orientation.signs box27719_4_gram38_run0 0 0 1 6 (136958655073413) false = box27719_4_gram38_left := by decide +kernel

private def box27719_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram38_run0 0 0 1 6 (136958655073413) true).map Grid.toRows)
private def box27719_4_gram38_right : Option (Grid 12) := box27719_4_gram38_rightRows.map Grid.ofRows
private theorem box27719_4_gram38_right_eq : splitChild? row27719Orientation.signs box27719_4_gram38_run0 0 0 1 6 (136958655073413) true = box27719_4_gram38_right := by decide +kernel

private def box27719_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram38_left.bind (run row27719Orientation.signs 13 0xb241b490b24042a7a486b165a25364b16481b2615261b0612160))).map Grid.toRows)
private def box27719_4_gram39_run0 : Option (Grid 12) := box27719_4_gram39_run0Rows.map Grid.ofRows
private theorem box27719_4_gram39_run0_eq : (box27719_4_gram38_left.bind (run row27719Orientation.signs 13 0xb241b490b24042a7a486b165a25364b16481b2615261b0612160)) = box27719_4_gram39_run0 := by decide +kernel

private theorem box27719_4_gram39_run : box27719_4_gram38_left.bind (run row27719Orientation.signs 13 0xb241b490b24042a7a486b165a25364b16481b2615261b0612160) = box27719_4_gram39_run0 :=
  box27719_4_gram39_run0_eq

def box27719_4_gram39 : Tree 12 := .close 13 0xb241b490b24042a7a486b165a25364b16481b2615261b0612160
private theorem box27719_4_gram39_checked : box27719_4_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram39_run (by decide +kernel)

private def box27719_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram38_right.bind (run row27719Orientation.signs 15 0xb241b421b490b24042a7a486b165a26342b16481b261b061645132506310))).map Grid.toRows)
private def box27719_4_gram40_run0 : Option (Grid 12) := box27719_4_gram40_run0Rows.map Grid.ofRows
private theorem box27719_4_gram40_run0_eq : (box27719_4_gram38_right.bind (run row27719Orientation.signs 15 0xb241b421b490b24042a7a486b165a26342b16481b261b061645132506310)) = box27719_4_gram40_run0 := by decide +kernel

private theorem box27719_4_gram40_run : box27719_4_gram38_right.bind (run row27719Orientation.signs 15 0xb241b421b490b24042a7a486b165a26342b16481b261b061645132506310) = box27719_4_gram40_run0 :=
  box27719_4_gram40_run0_eq

def box27719_4_gram40 : Tree 12 := .close 15 0xb241b421b490b24042a7a486b165a26342b16481b261b061645132506310
private theorem box27719_4_gram40_checked : box27719_4_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram40_run (by decide +kernel)

def box27719_4_gram38 : Tree 12 := .split 15 0x526384b1325084b95263b490b061645154903250a386b065506121606310 1 6 (136958655073413) box27719_4_gram39 box27719_4_gram40
private theorem box27719_4_gram38_checked : box27719_4_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram38_run box27719_4_gram38_left_eq box27719_4_gram38_right_eq box27719_4_gram39_checked box27719_4_gram40_checked

private def box27719_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram37_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_4_gram41_run0 : Option (Grid 12) := box27719_4_gram41_run0Rows.map Grid.ofRows
private theorem box27719_4_gram41_run0_eq : (box27719_4_gram37_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_4_gram41_run0 := by decide +kernel

private theorem box27719_4_gram41_run : box27719_4_gram37_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_4_gram41_run0 :=
  box27719_4_gram41_run0_eq

private def box27719_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram41_run0 0 0 1 6 (136958655073413) false).map Grid.toRows)
private def box27719_4_gram41_left : Option (Grid 12) := box27719_4_gram41_leftRows.map Grid.ofRows
private theorem box27719_4_gram41_left_eq : splitChild? row27719Orientation.signs box27719_4_gram41_run0 0 0 1 6 (136958655073413) false = box27719_4_gram41_left := by decide +kernel

private def box27719_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram41_run0 0 0 1 6 (136958655073413) true).map Grid.toRows)
private def box27719_4_gram41_right : Option (Grid 12) := box27719_4_gram41_rightRows.map Grid.ofRows
private theorem box27719_4_gram41_right_eq : splitChild? row27719Orientation.signs box27719_4_gram41_run0 0 0 1 6 (136958655073413) true = box27719_4_gram41_right := by decide +kernel

private def box27719_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram41_left.bind (run row27719Orientation.signs 22 0xb04242b140b1b241b49042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310))).map Grid.toRows)
private def box27719_4_gram42_run0 : Option (Grid 12) := box27719_4_gram42_run0Rows.map Grid.ofRows
private theorem box27719_4_gram42_run0_eq : (box27719_4_gram41_left.bind (run row27719Orientation.signs 22 0xb04242b140b1b241b49042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310)) = box27719_4_gram42_run0 := by decide +kernel

private theorem box27719_4_gram42_run : box27719_4_gram41_left.bind (run row27719Orientation.signs 22 0xb04242b140b1b241b49042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310) = box27719_4_gram42_run0 :=
  box27719_4_gram42_run0_eq

def box27719_4_gram42 : Tree 12 := .close 22 0xb04242b140b1b241b49042a7a463a26364b1b261b061b490321043b9a386b365b16586b1b061645121606310
private theorem box27719_4_gram42_checked : box27719_4_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram42_run (by decide +kernel)

private def box27719_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram41_right.bind (run row27719Orientation.signs 16 0x642042a7a463a26364b142b16451b49054903250a386b165b061506121606310))).map Grid.toRows)
private def box27719_4_gram43_run0 : Option (Grid 12) := box27719_4_gram43_run0Rows.map Grid.ofRows
private theorem box27719_4_gram43_run0_eq : (box27719_4_gram41_right.bind (run row27719Orientation.signs 16 0x642042a7a463a26364b142b16451b49054903250a386b165b061506121606310)) = box27719_4_gram43_run0 := by decide +kernel

private theorem box27719_4_gram43_run : box27719_4_gram41_right.bind (run row27719Orientation.signs 16 0x642042a7a463a26364b142b16451b49054903250a386b165b061506121606310) = box27719_4_gram43_run0 :=
  box27719_4_gram43_run0_eq

def box27719_4_gram43 : Tree 12 := .close 16 0x642042a7a463a26364b142b16451b49054903250a386b165b061506121606310
private theorem box27719_4_gram43_checked : box27719_4_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram43_run (by decide +kernel)

def box27719_4_gram41 : Tree 12 := .split 2 0xb0655061 1 6 (136958655073413) box27719_4_gram42 box27719_4_gram43
private theorem box27719_4_gram41_checked : box27719_4_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram41_run box27719_4_gram41_left_eq box27719_4_gram41_right_eq box27719_4_gram42_checked box27719_4_gram43_checked

def box27719_4_gram37 : Tree 12 := .split 5 0x54b1b265b16552612160 0 6 (182168797330018) box27719_4_gram38 box27719_4_gram41
private theorem box27719_4_gram37_checked : box27719_4_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram37_run box27719_4_gram37_left_eq box27719_4_gram37_right_eq box27719_4_gram38_checked box27719_4_gram41_checked

private def box27719_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram36_right.bind (run row27719Orientation.signs 2 0x54b1b165))).map Grid.toRows)
private def box27719_4_gram44_run0 : Option (Grid 12) := box27719_4_gram44_run0Rows.map Grid.ofRows
private theorem box27719_4_gram44_run0_eq : (box27719_4_gram36_right.bind (run row27719Orientation.signs 2 0x54b1b165)) = box27719_4_gram44_run0 := by decide +kernel

private theorem box27719_4_gram44_run : box27719_4_gram36_right.bind (run row27719Orientation.signs 2 0x54b1b165) = box27719_4_gram44_run0 :=
  box27719_4_gram44_run0_eq

private def box27719_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram44_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27719_4_gram44_left : Option (Grid 12) := box27719_4_gram44_leftRows.map Grid.ofRows
private theorem box27719_4_gram44_left_eq : splitChild? row27719Orientation.signs box27719_4_gram44_run0 0 0 0 6 (182168797330018) false = box27719_4_gram44_left := by decide +kernel

private def box27719_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram44_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27719_4_gram44_right : Option (Grid 12) := box27719_4_gram44_rightRows.map Grid.ofRows
private theorem box27719_4_gram44_right_eq : splitChild? row27719Orientation.signs box27719_4_gram44_run0 0 0 0 6 (182168797330018) true = box27719_4_gram44_right := by decide +kernel

private def box27719_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram44_left.bind (run row27719Orientation.signs 8 0x3250526354903210a386506121606310))).map Grid.toRows)
private def box27719_4_gram45_run0 : Option (Grid 12) := box27719_4_gram45_run0Rows.map Grid.ofRows
private theorem box27719_4_gram45_run0_eq : (box27719_4_gram44_left.bind (run row27719Orientation.signs 8 0x3250526354903210a386506121606310)) = box27719_4_gram45_run0 := by decide +kernel

private theorem box27719_4_gram45_run : box27719_4_gram44_left.bind (run row27719Orientation.signs 8 0x3250526354903210a386506121606310) = box27719_4_gram45_run0 :=
  box27719_4_gram45_run0_eq

private def box27719_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram45_run0 0 0 1 6 (182742926806589) false).map Grid.toRows)
private def box27719_4_gram45_left : Option (Grid 12) := box27719_4_gram45_leftRows.map Grid.ofRows
private theorem box27719_4_gram45_left_eq : splitChild? row27719Orientation.signs box27719_4_gram45_run0 0 0 1 6 (182742926806589) false = box27719_4_gram45_left := by decide +kernel

private def box27719_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram45_run0 0 0 1 6 (182742926806589) true).map Grid.toRows)
private def box27719_4_gram45_right : Option (Grid 12) := box27719_4_gram45_rightRows.map Grid.ofRows
private theorem box27719_4_gram45_right_eq : splitChild? row27719Orientation.signs box27719_4_gram45_run0 0 0 1 6 (182742926806589) true = box27719_4_gram45_right := by decide +kernel

private def box27719_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram45_left.bind (run row27719Orientation.signs 11 0x604264b1b490426042a7b065a463a263506164516310))).map Grid.toRows)
private def box27719_4_gram46_run0 : Option (Grid 12) := box27719_4_gram46_run0Rows.map Grid.ofRows
private theorem box27719_4_gram46_run0_eq : (box27719_4_gram45_left.bind (run row27719Orientation.signs 11 0x604264b1b490426042a7b065a463a263506164516310)) = box27719_4_gram46_run0 := by decide +kernel

private theorem box27719_4_gram46_run : box27719_4_gram45_left.bind (run row27719Orientation.signs 11 0x604264b1b490426042a7b065a463a263506164516310) = box27719_4_gram46_run0 :=
  box27719_4_gram46_run0_eq

def box27719_4_gram46 : Tree 12 := .close 11 0x604264b1b490426042a7b065a463a263506164516310
private theorem box27719_4_gram46_checked : box27719_4_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram46_run (by decide +kernel)

private def box27719_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram45_right.bind (run row27719Orientation.signs 9 0x60426451542042a7a463a263526364516310))).map Grid.toRows)
private def box27719_4_gram47_run0 : Option (Grid 12) := box27719_4_gram47_run0Rows.map Grid.ofRows
private theorem box27719_4_gram47_run0_eq : (box27719_4_gram45_right.bind (run row27719Orientation.signs 9 0x60426451542042a7a463a263526364516310)) = box27719_4_gram47_run0 := by decide +kernel

private theorem box27719_4_gram47_run : box27719_4_gram45_right.bind (run row27719Orientation.signs 9 0x60426451542042a7a463a263526364516310) = box27719_4_gram47_run0 :=
  box27719_4_gram47_run0_eq

def box27719_4_gram47 : Tree 12 := .close 9 0x60426451542042a7a463a263526364516310
private theorem box27719_4_gram47_checked : box27719_4_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram47_run (by decide +kernel)

def box27719_4_gram45 : Tree 12 := .split 8 0x3250526354903210a386506121606310 1 6 (182742926806589) box27719_4_gram46 box27719_4_gram47
private theorem box27719_4_gram45_checked : box27719_4_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box27719_4_gram45_run box27719_4_gram45_left_eq box27719_4_gram45_right_eq box27719_4_gram46_checked box27719_4_gram47_checked

private def box27719_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram44_right.bind (run row27719Orientation.signs 10 0x3210216552635062321021655263321021606310))).map Grid.toRows)
private def box27719_4_gram48_run0 : Option (Grid 12) := box27719_4_gram48_run0Rows.map Grid.ofRows
private theorem box27719_4_gram48_run0_eq : (box27719_4_gram44_right.bind (run row27719Orientation.signs 10 0x3210216552635062321021655263321021606310)) = box27719_4_gram48_run0 := by decide +kernel

private theorem box27719_4_gram48_run : box27719_4_gram44_right.bind (run row27719Orientation.signs 10 0x3210216552635062321021655263321021606310) = box27719_4_gram48_run0 :=
  box27719_4_gram48_run0_eq

private def box27719_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram48_run0 0 0 1 6 (182742926806589) false).map Grid.toRows)
private def box27719_4_gram48_left : Option (Grid 12) := box27719_4_gram48_leftRows.map Grid.ofRows
private theorem box27719_4_gram48_left_eq : splitChild? row27719Orientation.signs box27719_4_gram48_run0 0 0 1 6 (182742926806589) false = box27719_4_gram48_left := by decide +kernel

private def box27719_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_4_gram48_run0 0 0 1 6 (182742926806589) true).map Grid.toRows)
private def box27719_4_gram48_right : Option (Grid 12) := box27719_4_gram48_rightRows.map Grid.ofRows
private theorem box27719_4_gram48_right_eq : splitChild? row27719Orientation.signs box27719_4_gram48_run0 0 0 1 6 (182742926806589) true = box27719_4_gram48_right := by decide +kernel

private def box27719_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram48_left.bind (run row27719Orientation.signs 25 0xb4616451b421b4906420542042a7b265a463a2635263a653b0616451532154903250a386b1652165b0655263506121606310))).map Grid.toRows)
private def box27719_4_gram49_run0 : Option (Grid 12) := box27719_4_gram49_run0Rows.map Grid.ofRows
private theorem box27719_4_gram49_run0_eq : (box27719_4_gram48_left.bind (run row27719Orientation.signs 25 0xb4616451b421b4906420542042a7b265a463a2635263a653b0616451532154903250a386b1652165b0655263506121606310)) = box27719_4_gram49_run0 := by decide +kernel

private theorem box27719_4_gram49_run : box27719_4_gram48_left.bind (run row27719Orientation.signs 25 0xb4616451b421b4906420542042a7b265a463a2635263a653b0616451532154903250a386b1652165b0655263506121606310) = box27719_4_gram49_run0 :=
  box27719_4_gram49_run0_eq

def box27719_4_gram49 : Tree 12 := .close 25 0xb4616451b421b4906420542042a7b265a463a2635263a653b0616451532154903250a386b1652165b0655263506121606310
private theorem box27719_4_gram49_checked : box27719_4_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram48_left = true :=
  Tree.checkToFrom_close_eq box27719_4_gram49_run (by decide +kernel)

private def box27719_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram48_right.bind (run row27719Orientation.signs 32 0x642042a7a48684b16451b4906420542084b942a7a463b021b490642042a7b2652165b065a463a26352639053506254b1645153215490b4103210a386b1652165b065526350616310))).map Grid.toRows)
private def box27719_4_gram50_run0 : Option (Grid 12) := box27719_4_gram50_run0Rows.map Grid.ofRows
private theorem box27719_4_gram50_run0_eq : (box27719_4_gram48_right.bind (run row27719Orientation.signs 32 0x642042a7a48684b16451b4906420542084b942a7a463b021b490642042a7b2652165b065a463a26352639053506254b1645153215490b4103210a386b1652165b065526350616310)) = box27719_4_gram50_run0 := by decide +kernel

private def box27719_4_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_4_gram50_run0.bind (run row27719Orientation.signs 4 0x642042a7a48684b1))).map Grid.toRows)
private def box27719_4_gram50_run32 : Option (Grid 12) := box27719_4_gram50_run32Rows.map Grid.ofRows
private theorem box27719_4_gram50_run32_eq : (box27719_4_gram50_run0.bind (run row27719Orientation.signs 4 0x642042a7a48684b1)) = box27719_4_gram50_run32 := by decide +kernel

private theorem box27719_4_gram50_run : box27719_4_gram48_right.bind (run row27719Orientation.signs 36 0x642042a7a48684b16451b4906420542084b942a7a463b021b490642042a7b2652165b065a463a26352639053506254b1645153215490b4103210a386b1652165b065526350616310) = box27719_4_gram50_run32 :=
  run_from_eq row27719Orientation.signs 32 4 0x642042a7a48684b16451b4906420542084b942a7a463b021b490642042a7b2652165b065a463a26352639053506254b1645153215490b4103210a386b1652165b065526350616310 box27719_4_gram50_run0_eq (box27719_4_gram50_run32_eq)

def box27719_4_gram50 : Tree 12 := .close 36 0x642042a7a48684b16451b4906420542084b942a7a463b021b490642042a7b2652165b065a463a26352639053506254b1645153215490b4103210a386b1652165b065526350616310
private theorem box27719_4_gram50_checked : box27719_4_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box27719_4_gram50_run (by decide +kernel)

def box27719_4_gram48 : Tree 12 := .split 10 0x3210216552635062321021655263321021606310 1 6 (182742926806589) box27719_4_gram49 box27719_4_gram50
private theorem box27719_4_gram48_checked : box27719_4_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram48_run box27719_4_gram48_left_eq box27719_4_gram48_right_eq box27719_4_gram49_checked box27719_4_gram50_checked

def box27719_4_gram44 : Tree 12 := .split 2 0x54b1b165 0 6 (182168797330018) box27719_4_gram45 box27719_4_gram48
private theorem box27719_4_gram44_checked : box27719_4_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram44_run box27719_4_gram44_left_eq box27719_4_gram44_right_eq box27719_4_gram45_checked box27719_4_gram48_checked

def box27719_4_gram36 : Tree 12 := .split 0 0x0 1 6 (159850790940001) box27719_4_gram37 box27719_4_gram44
private theorem box27719_4_gram36_checked : box27719_4_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram36_run box27719_4_gram36_left_eq box27719_4_gram36_right_eq box27719_4_gram37_checked box27719_4_gram44_checked

def box27719_4_gram30 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27719_4_gram31 box27719_4_gram36
private theorem box27719_4_gram30_checked : box27719_4_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram30_run box27719_4_gram30_left_eq box27719_4_gram30_right_eq box27719_4_gram31_checked box27719_4_gram36_checked

def box27719_4_gram6 : Tree 12 := .split 0 0x0 1 6 (114066519206825) box27719_4_gram7 box27719_4_gram30
theorem box27719_4_gram6_checked : box27719_4_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_4_gram6_run box27719_4_gram6_left_eq box27719_4_gram6_right_eq box27719_4_gram7_checked box27719_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
