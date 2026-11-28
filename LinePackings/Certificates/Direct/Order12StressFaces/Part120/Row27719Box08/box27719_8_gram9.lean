module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08.Bounds

/-! # Gram checks for row 27719 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_8_gram9_run : box27719_8_gram8_left.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram8_left :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram8_left

private def box27719_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram8_left 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27719_8_gram9_left : Option (Grid 12) := box27719_8_gram9_leftRows.map Grid.ofRows
private theorem box27719_8_gram9_left_eq : splitChild? row27719Orientation.signs box27719_8_gram8_left 0 0 0 6 (160892363325204) false = box27719_8_gram9_left := by decide +kernel

private def box27719_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram8_left 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27719_8_gram9_right : Option (Grid 12) := box27719_8_gram9_rightRows.map Grid.ofRows
private theorem box27719_8_gram9_right_eq : splitChild? row27719Orientation.signs box27719_8_gram8_left 0 0 0 6 (160892363325204) true = box27719_8_gram9_right := by decide +kernel

private def box27719_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram9_left.bind (run row27719Orientation.signs 2 0x82308061))).map Grid.toRows)
private def box27719_8_gram10_run0 : Option (Grid 12) := box27719_8_gram10_run0Rows.map Grid.ofRows
private theorem box27719_8_gram10_run0_eq : (box27719_8_gram9_left.bind (run row27719Orientation.signs 2 0x82308061)) = box27719_8_gram10_run0 := by decide +kernel

private theorem box27719_8_gram10_run : box27719_8_gram9_left.bind (run row27719Orientation.signs 2 0x82308061) = box27719_8_gram10_run0 :=
  box27719_8_gram10_run0_eq

private def box27719_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram10_run0 0 0 1 6 (71693881273668) false).map Grid.toRows)
private def box27719_8_gram10_left : Option (Grid 12) := box27719_8_gram10_leftRows.map Grid.ofRows
private theorem box27719_8_gram10_left_eq : splitChild? row27719Orientation.signs box27719_8_gram10_run0 0 0 1 6 (71693881273668) false = box27719_8_gram10_left := by decide +kernel

private def box27719_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram10_run0 0 0 1 6 (71693881273668) true).map Grid.toRows)
private def box27719_8_gram10_right : Option (Grid 12) := box27719_8_gram10_rightRows.map Grid.ofRows
private theorem box27719_8_gram10_right_eq : splitChild? row27719Orientation.signs box27719_8_gram10_run0 0 0 1 6 (71693881273668) true = box27719_8_gram10_right := by decide +kernel

private def box27719_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5a983a386a186ba65a165a653ba616310))).map Grid.toRows)
private def box27719_8_gram11_run0 : Option (Grid 12) := box27719_8_gram11_run0Rows.map Grid.ofRows
private theorem box27719_8_gram11_run0_eq : (box27719_8_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5a983a386a186ba65a165a653ba616310)) = box27719_8_gram11_run0 := by decide +kernel

private theorem box27719_8_gram11_run : box27719_8_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5a983a386a186ba65a165a653ba616310) = box27719_8_gram11_run0 :=
  box27719_8_gram11_run0_eq

private def box27719_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram11_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27719_8_gram11_left : Option (Grid 12) := box27719_8_gram11_leftRows.map Grid.ofRows
private theorem box27719_8_gram11_left_eq : splitChild? row27719Orientation.signs box27719_8_gram11_run0 0 0 0 6 (137782141837352) false = box27719_8_gram11_left := by decide +kernel

private def box27719_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram11_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27719_8_gram11_right : Option (Grid 12) := box27719_8_gram11_rightRows.map Grid.ofRows
private theorem box27719_8_gram11_right_eq : splitChild? row27719Orientation.signs box27719_8_gram11_run0 0 0 0 6 (137782141837352) true = box27719_8_gram11_right := by decide +kernel

private def box27719_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_8_gram12_run0 : Option (Grid 12) := box27719_8_gram12_run0Rows.map Grid.ofRows
private theorem box27719_8_gram12_run0_eq : (box27719_8_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310)) = box27719_8_gram12_run0 := by decide +kernel

private theorem box27719_8_gram12_run : box27719_8_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310) = box27719_8_gram12_run0 :=
  box27719_8_gram12_run0_eq

def box27719_8_gram12 : Tree 12 := .close 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310
private theorem box27719_8_gram12_checked : box27719_8_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram12_run (by decide +kernel)

private theorem box27719_8_gram13_run : box27719_8_gram11_right.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram11_right :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram11_right

private def box27719_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram11_right 0 0 1 6 (49124060435795) false).map Grid.toRows)
private def box27719_8_gram13_left : Option (Grid 12) := box27719_8_gram13_leftRows.map Grid.ofRows
private theorem box27719_8_gram13_left_eq : splitChild? row27719Orientation.signs box27719_8_gram11_right 0 0 1 6 (49124060435795) false = box27719_8_gram13_left := by decide +kernel

private def box27719_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram11_right 0 0 1 6 (49124060435795) true).map Grid.toRows)
private def box27719_8_gram13_right : Option (Grid 12) := box27719_8_gram13_rightRows.map Grid.ofRows
private theorem box27719_8_gram13_right_eq : splitChild? row27719Orientation.signs box27719_8_gram11_right 0 0 1 6 (49124060435795) true = box27719_8_gram13_right := by decide +kernel

private def box27719_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram13_left.bind (run row27719Orientation.signs 32 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a781a6a2b5ba65a653b06286b1b2615261b061a051b321a9b0a4b042b0b4905310321052b681a6b165a165a065a083a653b162b062b261b0618061506121606310))).map Grid.toRows)
private def box27719_8_gram14_run0 : Option (Grid 12) := box27719_8_gram14_run0Rows.map Grid.ofRows
private theorem box27719_8_gram14_run0_eq : (box27719_8_gram13_left.bind (run row27719Orientation.signs 32 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a781a6a2b5ba65a653b06286b1b2615261b061a051b321a9b0a4b042b0b4905310321052b681a6b165a165a065a083a653b162b062b261b0618061506121606310)) = box27719_8_gram14_run0 := by decide +kernel

private def box27719_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram14_run0.bind (run row27719Orientation.signs 14 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a7))).map Grid.toRows)
private def box27719_8_gram14_run32 : Option (Grid 12) := box27719_8_gram14_run32Rows.map Grid.ofRows
private theorem box27719_8_gram14_run32_eq : (box27719_8_gram14_run0.bind (run row27719Orientation.signs 14 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a7)) = box27719_8_gram14_run32 := by decide +kernel

private theorem box27719_8_gram14_run : box27719_8_gram13_left.bind (run row27719Orientation.signs 46 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a781a6a2b5ba65a653b06286b1b2615261b061a051b321a9b0a4b042b0b4905310321052b681a6b165a165a065a083a653b162b062b261b0618061506121606310) = box27719_8_gram14_run32 :=
  run_from_eq row27719Orientation.signs 32 14 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a781a6a2b5ba65a653b06286b1b2615261b061a051b321a9b0a4b042b0b4905310321052b681a6b165a165a065a083a653b162b062b261b0618061506121606310 box27719_8_gram14_run0_eq (box27719_8_gram14_run32_eq)

def box27719_8_gram14 : Tree 12 := .close 46 0xa094a083a95340b2a4728061a4b042b0b490b240b420a3b8b3a842a781a6a2b5ba65a653b06286b1b2615261b061a051b321a9b0a4b042b0b4905310321052b681a6b165a165a065a083a653b162b062b261b0618061506121606310
private theorem box27719_8_gram14_checked : box27719_8_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram14_run (by decide +kernel)

private def box27719_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram13_right.bind (run row27719Orientation.signs 25 0xb42042a7a2b5a49052b6a953b261b061a051a9b0b490a386ba65b165a083a653b062b2615261b061a0618061506121606310))).map Grid.toRows)
private def box27719_8_gram15_run0 : Option (Grid 12) := box27719_8_gram15_run0Rows.map Grid.ofRows
private theorem box27719_8_gram15_run0_eq : (box27719_8_gram13_right.bind (run row27719Orientation.signs 25 0xb42042a7a2b5a49052b6a953b261b061a051a9b0b490a386ba65b165a083a653b062b2615261b061a0618061506121606310)) = box27719_8_gram15_run0 := by decide +kernel

private theorem box27719_8_gram15_run : box27719_8_gram13_right.bind (run row27719Orientation.signs 25 0xb42042a7a2b5a49052b6a953b261b061a051a9b0b490a386ba65b165a083a653b062b2615261b061a0618061506121606310) = box27719_8_gram15_run0 :=
  box27719_8_gram15_run0_eq

def box27719_8_gram15 : Tree 12 := .close 25 0xb42042a7a2b5a49052b6a953b261b061a051a9b0b490a386ba65b165a083a653b062b2615261b061a0618061506121606310
private theorem box27719_8_gram15_checked : box27719_8_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram15_run (by decide +kernel)

def box27719_8_gram13 : Tree 12 := .split 0 0x0 1 6 (49124060435795) box27719_8_gram14 box27719_8_gram15
private theorem box27719_8_gram13_checked : box27719_8_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram13_run box27719_8_gram13_left_eq box27719_8_gram13_right_eq box27719_8_gram14_checked box27719_8_gram15_checked

def box27719_8_gram11 : Tree 12 := .split 9 0xb1a5a983a386a186ba65a165a653ba616310 0 6 (137782141837352) box27719_8_gram12 box27719_8_gram13
private theorem box27719_8_gram11_checked : box27719_8_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram11_run box27719_8_gram11_left_eq box27719_8_gram11_right_eq box27719_8_gram12_checked box27719_8_gram13_checked

private def box27719_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram10_right.bind (run row27719Orientation.signs 7 0x84b9b490b061b165b06550616451))).map Grid.toRows)
private def box27719_8_gram16_run0 : Option (Grid 12) := box27719_8_gram16_run0Rows.map Grid.ofRows
private theorem box27719_8_gram16_run0_eq : (box27719_8_gram10_right.bind (run row27719Orientation.signs 7 0x84b9b490b061b165b06550616451)) = box27719_8_gram16_run0 := by decide +kernel

private theorem box27719_8_gram16_run : box27719_8_gram10_right.bind (run row27719Orientation.signs 7 0x84b9b490b061b165b06550616451) = box27719_8_gram16_run0 :=
  box27719_8_gram16_run0_eq

private def box27719_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram16_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27719_8_gram16_left : Option (Grid 12) := box27719_8_gram16_leftRows.map Grid.ofRows
private theorem box27719_8_gram16_left_eq : splitChild? row27719Orientation.signs box27719_8_gram16_run0 0 0 0 6 (137782141837352) false = box27719_8_gram16_left := by decide +kernel

private def box27719_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram16_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27719_8_gram16_right : Option (Grid 12) := box27719_8_gram16_rightRows.map Grid.ofRows
private theorem box27719_8_gram16_right_eq : splitChild? row27719Orientation.signs box27719_8_gram16_run0 0 0 0 6 (137782141837352) true = box27719_8_gram16_right := by decide +kernel

private def box27719_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram16_left.bind (run row27719Orientation.signs 22 0xb031b3a8b165b083ba63b0618061613063b9a386b36563b9b3a8ba6596a3a983ba61a386a186b365a6536310))).map Grid.toRows)
private def box27719_8_gram17_run0 : Option (Grid 12) := box27719_8_gram17_run0Rows.map Grid.ofRows
private theorem box27719_8_gram17_run0_eq : (box27719_8_gram16_left.bind (run row27719Orientation.signs 22 0xb031b3a8b165b083ba63b0618061613063b9a386b36563b9b3a8ba6596a3a983ba61a386a186b365a6536310)) = box27719_8_gram17_run0 := by decide +kernel

private theorem box27719_8_gram17_run : box27719_8_gram16_left.bind (run row27719Orientation.signs 22 0xb031b3a8b165b083ba63b0618061613063b9a386b36563b9b3a8ba6596a3a983ba61a386a186b365a6536310) = box27719_8_gram17_run0 :=
  box27719_8_gram17_run0_eq

def box27719_8_gram17 : Tree 12 := .close 22 0xb031b3a8b165b083ba63b0618061613063b9a386b36563b9b3a8ba6596a3a983ba61a386a186b365a6536310
private theorem box27719_8_gram17_checked : box27719_8_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram17_run (by decide +kernel)

private def box27719_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram16_right.bind (run row27719Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27719_8_gram18_run0 : Option (Grid 12) := box27719_8_gram18_run0Rows.map Grid.ofRows
private theorem box27719_8_gram18_run0_eq : (box27719_8_gram16_right.bind (run row27719Orientation.signs 1 0x84b1)) = box27719_8_gram18_run0 := by decide +kernel

private theorem box27719_8_gram18_run : box27719_8_gram16_right.bind (run row27719Orientation.signs 1 0x84b1) = box27719_8_gram18_run0 :=
  box27719_8_gram18_run0_eq

private def box27719_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram18_run0 0 0 1 6 (94263702111541) false).map Grid.toRows)
private def box27719_8_gram18_left : Option (Grid 12) := box27719_8_gram18_leftRows.map Grid.ofRows
private theorem box27719_8_gram18_left_eq : splitChild? row27719Orientation.signs box27719_8_gram18_run0 0 0 1 6 (94263702111541) false = box27719_8_gram18_left := by decide +kernel

private def box27719_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram18_run0 0 0 1 6 (94263702111541) true).map Grid.toRows)
private def box27719_8_gram18_right : Option (Grid 12) := box27719_8_gram18_rightRows.map Grid.ofRows
private theorem box27719_8_gram18_right_eq : splitChild? row27719Orientation.signs box27719_8_gram18_run0 0 0 1 6 (94263702111541) true = box27719_8_gram18_right := by decide +kernel

private def box27719_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram18_left.bind (run row27719Orientation.signs 28 0x312032a821b4a274a47242b1b49042a7a486a2b586b184b164b182b16481b261b061b49052b6ba65b1655263a653ba61b261b06121606310))).map Grid.toRows)
private def box27719_8_gram19_run0 : Option (Grid 12) := box27719_8_gram19_run0Rows.map Grid.ofRows
private theorem box27719_8_gram19_run0_eq : (box27719_8_gram18_left.bind (run row27719Orientation.signs 28 0x312032a821b4a274a47242b1b49042a7a486a2b586b184b164b182b16481b261b061b49052b6ba65b1655263a653ba61b261b06121606310)) = box27719_8_gram19_run0 := by decide +kernel

private theorem box27719_8_gram19_run : box27719_8_gram18_left.bind (run row27719Orientation.signs 28 0x312032a821b4a274a47242b1b49042a7a486a2b586b184b164b182b16481b261b061b49052b6ba65b1655263a653ba61b261b06121606310) = box27719_8_gram19_run0 :=
  box27719_8_gram19_run0_eq

def box27719_8_gram19 : Tree 12 := .close 28 0x312032a821b4a274a47242b1b49042a7a486a2b586b184b164b182b16481b261b061b49052b6ba65b1655263a653ba61b261b06121606310
private theorem box27719_8_gram19_checked : box27719_8_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram19_run (by decide +kernel)

private def box27719_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram18_right.bind (run row27719Orientation.signs 21 0x642042a7a486a26386b184b164b142b140b16481b261b061b4903250a386b165b0655261506121606310))).map Grid.toRows)
private def box27719_8_gram20_run0 : Option (Grid 12) := box27719_8_gram20_run0Rows.map Grid.ofRows
private theorem box27719_8_gram20_run0_eq : (box27719_8_gram18_right.bind (run row27719Orientation.signs 21 0x642042a7a486a26386b184b164b142b140b16481b261b061b4903250a386b165b0655261506121606310)) = box27719_8_gram20_run0 := by decide +kernel

private theorem box27719_8_gram20_run : box27719_8_gram18_right.bind (run row27719Orientation.signs 21 0x642042a7a486a26386b184b164b142b140b16481b261b061b4903250a386b165b0655261506121606310) = box27719_8_gram20_run0 :=
  box27719_8_gram20_run0_eq

def box27719_8_gram20 : Tree 12 := .close 21 0x642042a7a486a26386b184b164b142b140b16481b261b061b4903250a386b165b0655261506121606310
private theorem box27719_8_gram20_checked : box27719_8_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram20_run (by decide +kernel)

def box27719_8_gram18 : Tree 12 := .split 1 0x84b1 1 6 (94263702111541) box27719_8_gram19 box27719_8_gram20
private theorem box27719_8_gram18_checked : box27719_8_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram18_run box27719_8_gram18_left_eq box27719_8_gram18_right_eq box27719_8_gram19_checked box27719_8_gram20_checked

def box27719_8_gram16 : Tree 12 := .split 7 0x84b9b490b061b165b06550616451 0 6 (137782141837352) box27719_8_gram17 box27719_8_gram18
private theorem box27719_8_gram16_checked : box27719_8_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram16_run box27719_8_gram16_left_eq box27719_8_gram16_right_eq box27719_8_gram17_checked box27719_8_gram18_checked

def box27719_8_gram10 : Tree 12 := .split 2 0x82308061 1 6 (71693881273668) box27719_8_gram11 box27719_8_gram16
private theorem box27719_8_gram10_checked : box27719_8_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram10_run box27719_8_gram10_left_eq box27719_8_gram10_right_eq box27719_8_gram11_checked box27719_8_gram16_checked

private def box27719_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_8_gram21_run0 : Option (Grid 12) := box27719_8_gram21_run0Rows.map Grid.ofRows
private theorem box27719_8_gram21_run0_eq : (box27719_8_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_8_gram21_run0 := by decide +kernel

private theorem box27719_8_gram21_run : box27719_8_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_8_gram21_run0 :=
  box27719_8_gram21_run0_eq

private def box27719_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram21_run0 0 0 1 6 (72661535108771) false).map Grid.toRows)
private def box27719_8_gram21_left : Option (Grid 12) := box27719_8_gram21_leftRows.map Grid.ofRows
private theorem box27719_8_gram21_left_eq : splitChild? row27719Orientation.signs box27719_8_gram21_run0 0 0 1 6 (72661535108771) false = box27719_8_gram21_left := by decide +kernel

private def box27719_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram21_run0 0 0 1 6 (72661535108771) true).map Grid.toRows)
private def box27719_8_gram21_right : Option (Grid 12) := box27719_8_gram21_rightRows.map Grid.ofRows
private theorem box27719_8_gram21_right_eq : splitChild? row27719Orientation.signs box27719_8_gram21_run0 0 0 1 6 (72661535108771) true = box27719_8_gram21_right := by decide +kernel

private def box27719_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram21_left.bind (run row27719Orientation.signs 5 0xa051a186a16550616351))).map Grid.toRows)
private def box27719_8_gram22_run0 : Option (Grid 12) := box27719_8_gram22_run0Rows.map Grid.ofRows
private theorem box27719_8_gram22_run0_eq : (box27719_8_gram21_left.bind (run row27719Orientation.signs 5 0xa051a186a16550616351)) = box27719_8_gram22_run0 := by decide +kernel

private theorem box27719_8_gram22_run : box27719_8_gram21_left.bind (run row27719Orientation.signs 5 0xa051a186a16550616351) = box27719_8_gram22_run0 :=
  box27719_8_gram22_run0_eq

private def box27719_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram22_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27719_8_gram22_left : Option (Grid 12) := box27719_8_gram22_leftRows.map Grid.ofRows
private theorem box27719_8_gram22_left_eq : splitChild? row27719Orientation.signs box27719_8_gram22_run0 0 0 0 6 (184002584813056) false = box27719_8_gram22_left := by decide +kernel

private def box27719_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram22_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27719_8_gram22_right : Option (Grid 12) := box27719_8_gram22_rightRows.map Grid.ofRows
private theorem box27719_8_gram22_right_eq : splitChild? row27719Orientation.signs box27719_8_gram22_run0 0 0 0 6 (184002584813056) true = box27719_8_gram22_right := by decide +kernel

private def box27719_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram22_left.bind (run row27719Orientation.signs 3 0xa983a3866310))).map Grid.toRows)
private def box27719_8_gram23_run0 : Option (Grid 12) := box27719_8_gram23_run0Rows.map Grid.ofRows
private theorem box27719_8_gram23_run0_eq : (box27719_8_gram22_left.bind (run row27719Orientation.signs 3 0xa983a3866310)) = box27719_8_gram23_run0 := by decide +kernel

private theorem box27719_8_gram23_run : box27719_8_gram22_left.bind (run row27719Orientation.signs 3 0xa983a3866310) = box27719_8_gram23_run0 :=
  box27719_8_gram23_run0_eq

private def box27719_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram23_run0 0 0 1 6 (50575541188449) false).map Grid.toRows)
private def box27719_8_gram23_left : Option (Grid 12) := box27719_8_gram23_leftRows.map Grid.ofRows
private theorem box27719_8_gram23_left_eq : splitChild? row27719Orientation.signs box27719_8_gram23_run0 0 0 1 6 (50575541188449) false = box27719_8_gram23_left := by decide +kernel

private def box27719_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram23_run0 0 0 1 6 (50575541188449) true).map Grid.toRows)
private def box27719_8_gram23_right : Option (Grid 12) := box27719_8_gram23_rightRows.map Grid.ofRows
private theorem box27719_8_gram23_right_eq : splitChild? row27719Orientation.signs box27719_8_gram23_run0 0 0 1 6 (50575541188449) true = box27719_8_gram23_right := by decide +kernel

private def box27719_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram23_left.bind (run row27719Orientation.signs 32 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65b365b065a953a653b16286b1b2615261b061a0516021a9b0a4b021b0b490531052b6a386ba65b165a165b065a0658163a653b162ba61b2615061635121606310))).map Grid.toRows)
private def box27719_8_gram24_run0 : Option (Grid 12) := box27719_8_gram24_run0Rows.map Grid.ofRows
private theorem box27719_8_gram24_run0_eq : (box27719_8_gram23_left.bind (run row27719Orientation.signs 32 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65b365b065a953a653b16286b1b2615261b061a0516021a9b0a4b021b0b490531052b6a386ba65b165a165b065a0658163a653b162ba61b2615061635121606310)) = box27719_8_gram24_run0 := by decide +kernel

private def box27719_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram24_run0.bind (run row27719Orientation.signs 18 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65))).map Grid.toRows)
private def box27719_8_gram24_run32 : Option (Grid 12) := box27719_8_gram24_run32Rows.map Grid.ofRows
private theorem box27719_8_gram24_run32_eq : (box27719_8_gram24_run0.bind (run row27719Orientation.signs 18 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65)) = box27719_8_gram24_run32 := by decide +kernel

private theorem box27719_8_gram24_run : box27719_8_gram23_left.bind (run row27719Orientation.signs 50 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65b365b065a953a653b16286b1b2615261b061a0516021a9b0a4b021b0b490531052b6a386ba65b165a165b065a0658163a653b162ba61b2615061635121606310) = box27719_8_gram24_run32 :=
  run_from_eq row27719Orientation.signs 32 18 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65b365b065a953a653b16286b1b2615261b061a0516021a9b0a4b021b0b490531052b6a386ba65b165a165b065a0658163a653b162ba61b2615061635121606310 box27719_8_gram24_run0_eq (box27719_8_gram24_run32_eq)

def box27719_8_gram24 : Tree 12 := .close 50 0xa094a95340b2a47242b1b261a251a051b42121b0b490a490a3b8b3a842a7a186a2b5ba65b365b065a953a653b16286b1b2615261b061a0516021a9b0a4b021b0b490531052b6a386ba65b165a165b065a0658163a653b162ba61b2615061635121606310
private theorem box27719_8_gram24_checked : box27719_8_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram24_run (by decide +kernel)

private def box27719_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram23_right.bind (run row27719Orientation.signs 32 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b41092b6a386a1868163965386b1b261b061b165b06596a3506121606310))).map Grid.toRows)
private def box27719_8_gram25_run0 : Option (Grid 12) := box27719_8_gram25_run0Rows.map Grid.ofRows
private theorem box27719_8_gram25_run0_eq : (box27719_8_gram23_right.bind (run row27719Orientation.signs 32 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b41092b6a386a1868163965386b1b261b061b165b06596a3506121606310)) = box27719_8_gram25_run0 := by decide +kernel

private def box27719_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram25_run0.bind (run row27719Orientation.signs 14 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6))).map Grid.toRows)
private def box27719_8_gram25_run32 : Option (Grid 12) := box27719_8_gram25_run32Rows.map Grid.ofRows
private theorem box27719_8_gram25_run32_eq : (box27719_8_gram25_run0.bind (run row27719Orientation.signs 14 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6)) = box27719_8_gram25_run32 := by decide +kernel

private theorem box27719_8_gram25_run : box27719_8_gram23_right.bind (run row27719Orientation.signs 46 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b41092b6a386a1868163965386b1b261b061b165b06596a3506121606310) = box27719_8_gram25_run32 :=
  run_from_eq row27719Orientation.signs 32 14 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b41092b6a386a1868163965386b1b261b061b165b06596a3506121606310 box27719_8_gram25_run0_eq (box27719_8_gram25_run32_eq)

def box27719_8_gram25 : Tree 12 := .close 46 0xb294925342b1b2615261b42192b0321042a7a2b521b0a490a94052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b41092b6a386a1868163965386b1b261b061b165b06596a3506121606310
private theorem box27719_8_gram25_checked : box27719_8_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram25_run (by decide +kernel)

def box27719_8_gram23 : Tree 12 := .split 3 0xa983a3866310 1 6 (50575541188449) box27719_8_gram24 box27719_8_gram25
private theorem box27719_8_gram23_checked : box27719_8_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram23_run box27719_8_gram23_left_eq box27719_8_gram23_right_eq box27719_8_gram24_checked box27719_8_gram25_checked

private def box27719_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram22_right.bind (run row27719Orientation.signs 32 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983a0838163a47286b142b180b140b1ba61b261a2615261b061a051b3216321602121b0b490b41063103210a386a186b165b0658163b26150616021216061206310))).map Grid.toRows)
private def box27719_8_gram26_run0 : Option (Grid 12) := box27719_8_gram26_run0Rows.map Grid.ofRows
private theorem box27719_8_gram26_run0_eq : (box27719_8_gram22_right.bind (run row27719Orientation.signs 32 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983a0838163a47286b142b180b140b1ba61b261a2615261b061a051b3216321602121b0b490b41063103210a386a186b165b0658163b26150616021216061206310)) = box27719_8_gram26_run0 := by decide +kernel

private def box27719_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram26_run0.bind (run row27719Orientation.signs 23 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983))).map Grid.toRows)
private def box27719_8_gram26_run32 : Option (Grid 12) := box27719_8_gram26_run32Rows.map Grid.ofRows
private theorem box27719_8_gram26_run32_eq : (box27719_8_gram26_run0.bind (run row27719Orientation.signs 23 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983)) = box27719_8_gram26_run32 := by decide +kernel

private theorem box27719_8_gram26_run : box27719_8_gram22_right.bind (run row27719Orientation.signs 55 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983a0838163a47286b142b180b140b1ba61b261a2615261b061a051b3216321602121b0b490b41063103210a386a186b165b0658163b26150616021216061206310) = box27719_8_gram26_run32 :=
  run_from_eq row27719Orientation.signs 32 23 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983a0838163a47286b142b180b140b1ba61b261a2615261b061a051b3216321602121b0b490b41063103210a386a186b165b0658163b26150616021216061206310 box27719_8_gram26_run0_eq (box27719_8_gram26_run32_eq)

def box27719_8_gram26 : Tree 12 := .close 55 0xa274a493a263a953a47243b142b1b261a2613261a251b3216321a9b021b0b490a9406310321043b9a386a186a983a0838163a47286b142b180b140b1ba61b261a2615261b061a051b3216321602121b0b490b41063103210a386a186b165b0658163b26150616021216061206310
private theorem box27719_8_gram26_checked : box27719_8_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram26_run (by decide +kernel)

def box27719_8_gram22 : Tree 12 := .split 5 0xa051a186a16550616351 0 6 (184002584813056) box27719_8_gram23 box27719_8_gram26
private theorem box27719_8_gram22_checked : box27719_8_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram22_run box27719_8_gram22_left_eq box27719_8_gram22_right_eq box27719_8_gram23_checked box27719_8_gram26_checked

private def box27719_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram21_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061))).map Grid.toRows)
private def box27719_8_gram27_run0 : Option (Grid 12) := box27719_8_gram27_run0Rows.map Grid.ofRows
private theorem box27719_8_gram27_run0_eq : (box27719_8_gram21_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061)) = box27719_8_gram27_run0 := by decide +kernel

private theorem box27719_8_gram27_run : box27719_8_gram21_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061) = box27719_8_gram27_run0 :=
  box27719_8_gram27_run0_eq

private def box27719_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram27_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27719_8_gram27_left : Option (Grid 12) := box27719_8_gram27_leftRows.map Grid.ofRows
private theorem box27719_8_gram27_left_eq : splitChild? row27719Orientation.signs box27719_8_gram27_run0 0 0 0 6 (184002584813056) false = box27719_8_gram27_left := by decide +kernel

private def box27719_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram27_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27719_8_gram27_right : Option (Grid 12) := box27719_8_gram27_rightRows.map Grid.ofRows
private theorem box27719_8_gram27_right_eq : splitChild? row27719Orientation.signs box27719_8_gram27_run0 0 0 0 6 (184002584813056) true = box27719_8_gram27_right := by decide +kernel

private def box27719_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram27_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310))).map Grid.toRows)
private def box27719_8_gram28_run0 : Option (Grid 12) := box27719_8_gram28_run0Rows.map Grid.ofRows
private theorem box27719_8_gram28_run0_eq : (box27719_8_gram27_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310)) = box27719_8_gram28_run0 := by decide +kernel

private theorem box27719_8_gram28_run : box27719_8_gram27_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310) = box27719_8_gram28_run0 :=
  box27719_8_gram28_run0_eq

private def box27719_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram28_run0 0 0 1 6 (94747529029093) false).map Grid.toRows)
private def box27719_8_gram28_left : Option (Grid 12) := box27719_8_gram28_leftRows.map Grid.ofRows
private theorem box27719_8_gram28_left_eq : splitChild? row27719Orientation.signs box27719_8_gram28_run0 0 0 1 6 (94747529029093) false = box27719_8_gram28_left := by decide +kernel

private def box27719_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram28_run0 0 0 1 6 (94747529029093) true).map Grid.toRows)
private def box27719_8_gram28_right : Option (Grid 12) := box27719_8_gram28_rightRows.map Grid.ofRows
private theorem box27719_8_gram28_right_eq : splitChild? row27719Orientation.signs box27719_8_gram28_run0 0 0 1 6 (94747529029093) true = box27719_8_gram28_right := by decide +kernel

private def box27719_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram28_left.bind (run row27719Orientation.signs 32 0x42a7a26342b1b490a490a940321021b4a95340b2a472a05121b042a7a486a386a2b584b164b142b1ba61b261526121b0b49084b9a186a983a65386b1b261b061b490a386b16586b1b061506121606310))).map Grid.toRows)
private def box27719_8_gram29_run0 : Option (Grid 12) := box27719_8_gram29_run0Rows.map Grid.ofRows
private theorem box27719_8_gram29_run0_eq : (box27719_8_gram28_left.bind (run row27719Orientation.signs 32 0x42a7a26342b1b490a490a940321021b4a95340b2a472a05121b042a7a486a386a2b584b164b142b1ba61b261526121b0b49084b9a186a983a65386b1b261b061b490a386b16586b1b061506121606310)) = box27719_8_gram29_run0 := by decide +kernel

private def box27719_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram29_run0.bind (run row27719Orientation.signs 8 0x42a7a26342b1b490a490a940321021b4))).map Grid.toRows)
private def box27719_8_gram29_run32 : Option (Grid 12) := box27719_8_gram29_run32Rows.map Grid.ofRows
private theorem box27719_8_gram29_run32_eq : (box27719_8_gram29_run0.bind (run row27719Orientation.signs 8 0x42a7a26342b1b490a490a940321021b4)) = box27719_8_gram29_run32 := by decide +kernel

private theorem box27719_8_gram29_run : box27719_8_gram28_left.bind (run row27719Orientation.signs 40 0x42a7a26342b1b490a490a940321021b4a95340b2a472a05121b042a7a486a386a2b584b164b142b1ba61b261526121b0b49084b9a186a983a65386b1b261b061b490a386b16586b1b061506121606310) = box27719_8_gram29_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0x42a7a26342b1b490a490a940321021b4a95340b2a472a05121b042a7a486a386a2b584b164b142b1ba61b261526121b0b49084b9a186a983a65386b1b261b061b490a386b16586b1b061506121606310 box27719_8_gram29_run0_eq (box27719_8_gram29_run32_eq)

def box27719_8_gram29 : Tree 12 := .close 40 0x42a7a26342b1b490a490a940321021b4a95340b2a472a05121b042a7a486a386a2b584b164b142b1ba61b261526121b0b49084b9a186a983a65386b1b261b061b490a386b16586b1b061506121606310
private theorem box27719_8_gram29_checked : box27719_8_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram29_run (by decide +kernel)

private def box27719_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram28_right.bind (run row27719Orientation.signs 21 0xb421b240b42042a7a486a25384b164b142b1b49084b9a38686b1b261b061b4903210b1655261b0612160))).map Grid.toRows)
private def box27719_8_gram30_run0 : Option (Grid 12) := box27719_8_gram30_run0Rows.map Grid.ofRows
private theorem box27719_8_gram30_run0_eq : (box27719_8_gram28_right.bind (run row27719Orientation.signs 21 0xb421b240b42042a7a486a25384b164b142b1b49084b9a38686b1b261b061b4903210b1655261b0612160)) = box27719_8_gram30_run0 := by decide +kernel

private theorem box27719_8_gram30_run : box27719_8_gram28_right.bind (run row27719Orientation.signs 21 0xb421b240b42042a7a486a25384b164b142b1b49084b9a38686b1b261b061b4903210b1655261b0612160) = box27719_8_gram30_run0 :=
  box27719_8_gram30_run0_eq

def box27719_8_gram30 : Tree 12 := .close 21 0xb421b240b42042a7a486a25384b164b142b1b49084b9a38686b1b261b061b4903210b1655261b0612160
private theorem box27719_8_gram30_checked : box27719_8_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram30_run (by decide +kernel)

def box27719_8_gram28 : Tree 12 := .split 6 0x64b9965396a3a983a3866310 1 6 (94747529029093) box27719_8_gram29 box27719_8_gram30
private theorem box27719_8_gram28_checked : box27719_8_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram28_run box27719_8_gram28_left_eq box27719_8_gram28_right_eq box27719_8_gram29_checked box27719_8_gram30_checked

private theorem box27719_8_gram31_run : box27719_8_gram27_right.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram27_right :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram27_right

private def box27719_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram27_right 0 0 1 6 (94747529029093) false).map Grid.toRows)
private def box27719_8_gram31_left : Option (Grid 12) := box27719_8_gram31_leftRows.map Grid.ofRows
private theorem box27719_8_gram31_left_eq : splitChild? row27719Orientation.signs box27719_8_gram27_right 0 0 1 6 (94747529029093) false = box27719_8_gram31_left := by decide +kernel

private def box27719_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram27_right 0 0 1 6 (94747529029093) true).map Grid.toRows)
private def box27719_8_gram31_right : Option (Grid 12) := box27719_8_gram31_rightRows.map Grid.ofRows
private theorem box27719_8_gram31_right_eq : splitChild? row27719Orientation.signs box27719_8_gram27_right 0 0 1 6 (94747529029093) true = box27719_8_gram31_right := by decide +kernel

private def box27719_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram31_left.bind (run row27719Orientation.signs 32 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263816386b1b2615261632121b0b4903210a386b493816386b143b1b261b321632121b03210816386b1b261b06121b0b165816386b1b2613261b061506121606310))).map Grid.toRows)
private def box27719_8_gram32_run0 : Option (Grid 12) := box27719_8_gram32_run0Rows.map Grid.ofRows
private theorem box27719_8_gram32_run0_eq : (box27719_8_gram31_left.bind (run row27719Orientation.signs 32 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263816386b1b2615261632121b0b4903210a386b493816386b143b1b261b321632121b03210816386b1b261b06121b0b165816386b1b2613261b061506121606310)) = box27719_8_gram32_run0 := by decide +kernel

private def box27719_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram32_run0.bind (run row27719Orientation.signs 19 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263))).map Grid.toRows)
private def box27719_8_gram32_run32 : Option (Grid 12) := box27719_8_gram32_run32Rows.map Grid.ofRows
private theorem box27719_8_gram32_run32_eq : (box27719_8_gram32_run0.bind (run row27719Orientation.signs 19 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263)) = box27719_8_gram32_run32 := by decide +kernel

private theorem box27719_8_gram32_run : box27719_8_gram31_left.bind (run row27719Orientation.signs 51 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263816386b1b2615261632121b0b4903210a386b493816386b143b1b261b321632121b03210816386b1b261b06121b0b165816386b1b2613261b061506121606310) = box27719_8_gram32_run32 :=
  run_from_eq row27719Orientation.signs 32 19 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263816386b1b2615261632121b0b4903210a386b493816386b143b1b261b321632121b03210816386b1b261b06121b0b165816386b1b2613261b061506121606310 box27719_8_gram32_run0_eq (box27719_8_gram32_run32_eq)

def box27719_8_gram32 : Tree 12 := .close 51 0xb42142a7a2636321a490a9403210a386a953a47286b142b1a251a05121b0a386a186a983a263816386b1b2615261632121b0b4903210a386b493816386b143b1b261b321632121b03210816386b1b261b06121b0b165816386b1b2613261b061506121606310
private theorem box27719_8_gram32_checked : box27719_8_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram32_run (by decide +kernel)

private def box27719_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram31_right.bind (run row27719Orientation.signs 24 0xb42121b0b240b42042a7a486a26384b164b142b1321084b9a38686b1643121b0b49043b1b261b061b365b16521606310))).map Grid.toRows)
private def box27719_8_gram33_run0 : Option (Grid 12) := box27719_8_gram33_run0Rows.map Grid.ofRows
private theorem box27719_8_gram33_run0_eq : (box27719_8_gram31_right.bind (run row27719Orientation.signs 24 0xb42121b0b240b42042a7a486a26384b164b142b1321084b9a38686b1643121b0b49043b1b261b061b365b16521606310)) = box27719_8_gram33_run0 := by decide +kernel

private theorem box27719_8_gram33_run : box27719_8_gram31_right.bind (run row27719Orientation.signs 24 0xb42121b0b240b42042a7a486a26384b164b142b1321084b9a38686b1643121b0b49043b1b261b061b365b16521606310) = box27719_8_gram33_run0 :=
  box27719_8_gram33_run0_eq

def box27719_8_gram33 : Tree 12 := .close 24 0xb42121b0b240b42042a7a486a26384b164b142b1321084b9a38686b1643121b0b49043b1b261b061b365b16521606310
private theorem box27719_8_gram33_checked : box27719_8_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram33_run (by decide +kernel)

def box27719_8_gram31 : Tree 12 := .split 0 0x0 1 6 (94747529029093) box27719_8_gram32 box27719_8_gram33
private theorem box27719_8_gram31_checked : box27719_8_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram31_run box27719_8_gram31_left_eq box27719_8_gram31_right_eq box27719_8_gram32_checked box27719_8_gram33_checked

def box27719_8_gram27 : Tree 12 := .split 5 0x645154b1b165b0655061 0 6 (184002584813056) box27719_8_gram28 box27719_8_gram31
private theorem box27719_8_gram27_checked : box27719_8_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram27_run box27719_8_gram27_left_eq box27719_8_gram27_right_eq box27719_8_gram28_checked box27719_8_gram31_checked

def box27719_8_gram21 : Tree 12 := .split 1 0x6120 1 6 (72661535108771) box27719_8_gram22 box27719_8_gram27
private theorem box27719_8_gram21_checked : box27719_8_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram21_run box27719_8_gram21_left_eq box27719_8_gram21_right_eq box27719_8_gram22_checked box27719_8_gram27_checked

def box27719_8_gram9 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box27719_8_gram10 box27719_8_gram21
theorem box27719_8_gram9_checked : box27719_8_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram9_run box27719_8_gram9_left_eq box27719_8_gram9_right_eq box27719_8_gram10_checked box27719_8_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
