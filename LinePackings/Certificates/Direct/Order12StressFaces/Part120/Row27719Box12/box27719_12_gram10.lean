module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

/-! # Gram checks for row 27719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_12_gram10_run : box27719_12_gram9_left.bind (run row27719Orientation.signs 0 0x0) = box27719_12_gram9_left :=
  run_from_zero row27719Orientation.signs 0 box27719_12_gram9_left

private def box27719_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram9_left 0 0 1 6 (75137100611486) false).map Grid.toRows)
private def box27719_12_gram10_left : Option (Grid 12) := box27719_12_gram10_leftRows.map Grid.ofRows
private theorem box27719_12_gram10_left_eq : splitChild? row27719Orientation.signs box27719_12_gram9_left 0 0 1 6 (75137100611486) false = box27719_12_gram10_left := by decide +kernel

private def box27719_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram9_left 0 0 1 6 (75137100611486) true).map Grid.toRows)
private def box27719_12_gram10_right : Option (Grid 12) := box27719_12_gram10_rightRows.map Grid.ofRows
private theorem box27719_12_gram10_right_eq : splitChild? row27719Orientation.signs box27719_12_gram9_left 0 0 1 6 (75137100611486) true = box27719_12_gram10_right := by decide +kernel

private def box27719_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310))).map Grid.toRows)
private def box27719_12_gram11_run0 : Option (Grid 12) := box27719_12_gram11_run0Rows.map Grid.ofRows
private theorem box27719_12_gram11_run0_eq : (box27719_12_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310)) = box27719_12_gram11_run0 := by decide +kernel

private theorem box27719_12_gram11_run : box27719_12_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310) = box27719_12_gram11_run0 :=
  box27719_12_gram11_run0_eq

private def box27719_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram11_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27719_12_gram11_left : Option (Grid 12) := box27719_12_gram11_leftRows.map Grid.ofRows
private theorem box27719_12_gram11_left_eq : splitChild? row27719Orientation.signs box27719_12_gram11_run0 0 0 0 6 (140339654262071) false = box27719_12_gram11_left := by decide +kernel

private def box27719_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram11_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27719_12_gram11_right : Option (Grid 12) := box27719_12_gram11_rightRows.map Grid.ofRows
private theorem box27719_12_gram11_right_eq : splitChild? row27719Orientation.signs box27719_12_gram11_run0 0 0 0 6 (140339654262071) true = box27719_12_gram11_right := by decide +kernel

private def box27719_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram11_left.bind (run row27719Orientation.signs 12 0x106363b9b36563b9b36563b9b3a8ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_12_gram12_run0 : Option (Grid 12) := box27719_12_gram12_run0Rows.map Grid.ofRows
private theorem box27719_12_gram12_run0_eq : (box27719_12_gram11_left.bind (run row27719Orientation.signs 12 0x106363b9b36563b9b36563b9b3a8ba65b36596a3a6536310)) = box27719_12_gram12_run0 := by decide +kernel

private theorem box27719_12_gram12_run : box27719_12_gram11_left.bind (run row27719Orientation.signs 12 0x106363b9b36563b9b36563b9b3a8ba65b36596a3a6536310) = box27719_12_gram12_run0 :=
  box27719_12_gram12_run0_eq

def box27719_12_gram12 : Tree 12 := .close 12 0x106363b9b36563b9b36563b9b3a8ba65b36596a3a6536310
private theorem box27719_12_gram12_checked : box27719_12_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram12_run (by decide +kernel)

private def box27719_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram11_right.bind (run row27719Orientation.signs 3 0x52b6b2612160))).map Grid.toRows)
private def box27719_12_gram13_run0 : Option (Grid 12) := box27719_12_gram13_run0Rows.map Grid.ofRows
private theorem box27719_12_gram13_run0_eq : (box27719_12_gram11_right.bind (run row27719Orientation.signs 3 0x52b6b2612160)) = box27719_12_gram13_run0 := by decide +kernel

private theorem box27719_12_gram13_run : box27719_12_gram11_right.bind (run row27719Orientation.signs 3 0x52b6b2612160) = box27719_12_gram13_run0 :=
  box27719_12_gram13_run0_eq

private def box27719_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram13_run0 0 0 1 6 (52894859058627) false).map Grid.toRows)
private def box27719_12_gram13_left : Option (Grid 12) := box27719_12_gram13_leftRows.map Grid.ofRows
private theorem box27719_12_gram13_left_eq : splitChild? row27719Orientation.signs box27719_12_gram13_run0 0 0 1 6 (52894859058627) false = box27719_12_gram13_left := by decide +kernel

private def box27719_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram13_run0 0 0 1 6 (52894859058627) true).map Grid.toRows)
private def box27719_12_gram13_right : Option (Grid 12) := box27719_12_gram13_rightRows.map Grid.ofRows
private theorem box27719_12_gram13_right_eq : splitChild? row27719Orientation.signs box27719_12_gram13_run0 0 0 1 6 (52894859058627) true = box27719_12_gram13_right := by decide +kernel

private def box27719_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram13_left.bind (run row27719Orientation.signs 32 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b261a051531052b681a6a186b165a1652165b162b261b061506121606310))).map Grid.toRows)
private def box27719_12_gram14_run0 : Option (Grid 12) := box27719_12_gram14_run0Rows.map Grid.ofRows
private theorem box27719_12_gram14_run0_eq : (box27719_12_gram13_left.bind (run row27719Orientation.signs 32 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b261a051531052b681a6a186b165a1652165b162b261b061506121606310)) = box27719_12_gram14_run0 := by decide +kernel

private def box27719_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram14_run0.bind (run row27719Orientation.signs 26 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1))).map Grid.toRows)
private def box27719_12_gram14_run32 : Option (Grid 12) := box27719_12_gram14_run32Rows.map Grid.ofRows
private theorem box27719_12_gram14_run32_eq : (box27719_12_gram14_run0.bind (run row27719Orientation.signs 26 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1)) = box27719_12_gram14_run32 := by decide +kernel

private theorem box27719_12_gram14_run : box27719_12_gram13_left.bind (run row27719Orientation.signs 58 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b261a051531052b681a6a186b165a1652165b162b261b061506121606310) = box27719_12_gram14_run32 :=
  run_from_eq row27719Orientation.signs 32 26 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b261a051531052b681a6a186b165a1652165b162b261b061506121606310 box27719_12_gram14_run0_eq (box27719_12_gram14_run32_eq)

def box27719_12_gram14 : Tree 12 := .close 58 0xb42142b021b0b490b24042a7a2b540b2b162b062b081b261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b261a051531052b681a6a186b165a1652165b162b261b061506121606310
private theorem box27719_12_gram14_checked : box27719_12_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram14_run (by decide +kernel)

private def box27719_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram13_right.bind (run row27719Orientation.signs 32 0x8163a95363b9a386b36163b996a380a3b36163b9a3b8968398b186b1a051b321a9b03210b3a852b691b6ba65b16596a3a083a653b062b261b061a0618061506121606310))).map Grid.toRows)
private def box27719_12_gram15_run0 : Option (Grid 12) := box27719_12_gram15_run0Rows.map Grid.ofRows
private theorem box27719_12_gram15_run0_eq : (box27719_12_gram13_right.bind (run row27719Orientation.signs 32 0x8163a95363b9a386b36163b996a380a3b36163b9a3b8968398b186b1a051b321a9b03210b3a852b691b6ba65b16596a3a083a653b062b261b061a0618061506121606310)) = box27719_12_gram15_run0 := by decide +kernel

private def box27719_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram15_run0.bind (run row27719Orientation.signs 2 0x8163a953))).map Grid.toRows)
private def box27719_12_gram15_run32 : Option (Grid 12) := box27719_12_gram15_run32Rows.map Grid.ofRows
private theorem box27719_12_gram15_run32_eq : (box27719_12_gram15_run0.bind (run row27719Orientation.signs 2 0x8163a953)) = box27719_12_gram15_run32 := by decide +kernel

private theorem box27719_12_gram15_run : box27719_12_gram13_right.bind (run row27719Orientation.signs 34 0x8163a95363b9a386b36163b996a380a3b36163b9a3b8968398b186b1a051b321a9b03210b3a852b691b6ba65b16596a3a083a653b062b261b061a0618061506121606310) = box27719_12_gram15_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x8163a95363b9a386b36163b996a380a3b36163b9a3b8968398b186b1a051b321a9b03210b3a852b691b6ba65b16596a3a083a653b062b261b061a0618061506121606310 box27719_12_gram15_run0_eq (box27719_12_gram15_run32_eq)

private def box27719_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram15_run32 0 0 0 6 (151714803539832) false).map Grid.toRows)
private def box27719_12_gram15_left : Option (Grid 12) := box27719_12_gram15_leftRows.map Grid.ofRows
private theorem box27719_12_gram15_left_eq : splitChild? row27719Orientation.signs box27719_12_gram15_run32 0 0 0 6 (151714803539832) false = box27719_12_gram15_left := by decide +kernel

private def box27719_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram15_run32 0 0 0 6 (151714803539832) true).map Grid.toRows)
private def box27719_12_gram15_right : Option (Grid 12) := box27719_12_gram15_rightRows.map Grid.ofRows
private theorem box27719_12_gram15_right_eq : splitChild? row27719Orientation.signs box27719_12_gram15_run32 0 0 0 6 (151714803539832) true = box27719_12_gram15_right := by decide +kernel

private def box27719_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram15_left.bind (run row27719Orientation.signs 32 0xb042b0614031b42142b0613063b943b942a7a2b5b08343b2b361a4b032b0b49063b9b3a842a752b6a2b5ba65b083a083a653b361b2615261b0618061a49021606310))).map Grid.toRows)
private def box27719_12_gram16_run0 : Option (Grid 12) := box27719_12_gram16_run0Rows.map Grid.ofRows
private theorem box27719_12_gram16_run0_eq : (box27719_12_gram15_left.bind (run row27719Orientation.signs 32 0xb042b0614031b42142b0613063b943b942a7a2b5b08343b2b361a4b032b0b49063b9b3a842a752b6a2b5ba65b083a083a653b361b2615261b0618061a49021606310)) = box27719_12_gram16_run0 := by decide +kernel

private def box27719_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram16_run0.bind (run row27719Orientation.signs 1 0xb042))).map Grid.toRows)
private def box27719_12_gram16_run32 : Option (Grid 12) := box27719_12_gram16_run32Rows.map Grid.ofRows
private theorem box27719_12_gram16_run32_eq : (box27719_12_gram16_run0.bind (run row27719Orientation.signs 1 0xb042)) = box27719_12_gram16_run32 := by decide +kernel

private theorem box27719_12_gram16_run : box27719_12_gram15_left.bind (run row27719Orientation.signs 33 0xb042b0614031b42142b0613063b943b942a7a2b5b08343b2b361a4b032b0b49063b9b3a842a752b6a2b5ba65b083a083a653b361b2615261b0618061a49021606310) = box27719_12_gram16_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0xb042b0614031b42142b0613063b943b942a7a2b5b08343b2b361a4b032b0b49063b9b3a842a752b6a2b5ba65b083a083a653b361b2615261b0618061a49021606310 box27719_12_gram16_run0_eq (box27719_12_gram16_run32_eq)

def box27719_12_gram16 : Tree 12 := .close 33 0xb042b0614031b42142b0613063b943b942a7a2b5b08343b2b361a4b032b0b49063b9b3a842a752b6a2b5ba65b083a083a653b361b2615261b0618061a49021606310
private theorem box27719_12_gram16_checked : box27719_12_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram16_run (by decide +kernel)

private def box27719_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram15_right.bind (run row27719Orientation.signs 32 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9a3b842a7a2b596a3a0838163a95386b18061a251a051b321a490321063b9a3b8b3a852b6ba6596a3a0838163a65386b1b361b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_12_gram17_run0 : Option (Grid 12) := box27719_12_gram17_run0Rows.map Grid.ofRows
private theorem box27719_12_gram17_run0_eq : (box27719_12_gram15_right.bind (run row27719Orientation.signs 32 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9a3b842a7a2b596a3a0838163a95386b18061a251a051b321a490321063b9a3b8b3a852b6ba6596a3a0838163a65386b1b361b2615261b0618061506121606310)) = box27719_12_gram17_run0 := by decide +kernel

private def box27719_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram17_run0.bind (run row27719Orientation.signs 32 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9))).map Grid.toRows)
private def box27719_12_gram17_run32 : Option (Grid 12) := box27719_12_gram17_run32Rows.map Grid.ofRows
private theorem box27719_12_gram17_run32_eq : (box27719_12_gram17_run0.bind (run row27719Orientation.signs 32 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9)) = box27719_12_gram17_run32 := by decide +kernel

private def box27719_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram17_run32.bind (run row27719Orientation.signs 9 0xb04242b14031b42142b0b490431043b942a7))).map Grid.toRows)
private def box27719_12_gram17_run64 : Option (Grid 12) := box27719_12_gram17_run64Rows.map Grid.ofRows
private theorem box27719_12_gram17_run64_eq : (box27719_12_gram17_run32.bind (run row27719Orientation.signs 9 0xb04242b14031b42142b0b490431043b942a7)) = box27719_12_gram17_run64 := by decide +kernel

private theorem box27719_12_gram17_run : box27719_12_gram15_right.bind (run row27719Orientation.signs 73 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9a3b842a7a2b596a3a0838163a95386b18061a251a051b321a490321063b9a3b8b3a852b6ba6596a3a0838163a65386b1b361b2615261b0618061506121606310) = box27719_12_gram17_run64 :=
  run_from_eq row27719Orientation.signs 32 41 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9a3b842a7a2b596a3a0838163a95386b18061a251a051b321a490321063b9a3b8b3a852b6ba6596a3a0838163a65386b1b361b2615261b0618061506121606310 box27719_12_gram17_run0_eq (run_from_eq row27719Orientation.signs 32 9 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9 box27719_12_gram17_run32_eq (box27719_12_gram17_run64_eq))

def box27719_12_gram17 : Tree 12 := .close 73 0xb04242b14031b42142b0b490431043b942a790a3a08340b28061b42142b0b490a490a94042a7a08340b2a47286b1806142b0b490a49042a7a274a0838163a95343b240b2a47286b1806142b0b490a49063b9a3b842a7a2b596a3a0838163a95386b18061a251a051b321a490321063b9a3b8b3a852b6ba6596a3a0838163a65386b1b361b2615261b0618061506121606310
private theorem box27719_12_gram17_checked : box27719_12_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram17_run (by decide +kernel)

def box27719_12_gram15 : Tree 12 := .split 34 0x8163a95363b9a386b36163b996a380a3b36163b9a3b8968398b186b1a051b321a9b03210b3a852b691b6ba65b16596a3a083a653b062b261b061a0618061506121606310 0 6 (151714803539832) box27719_12_gram16 box27719_12_gram17
private theorem box27719_12_gram15_checked : box27719_12_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram15_run box27719_12_gram15_left_eq box27719_12_gram15_right_eq box27719_12_gram16_checked box27719_12_gram17_checked

def box27719_12_gram13 : Tree 12 := .split 3 0x52b6b2612160 1 6 (52894859058627) box27719_12_gram14 box27719_12_gram15
private theorem box27719_12_gram13_checked : box27719_12_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram13_run box27719_12_gram13_left_eq box27719_12_gram13_right_eq box27719_12_gram14_checked box27719_12_gram15_checked

def box27719_12_gram11 : Tree 12 := .split 9 0xb1a5ba65a983a653a386a186a165ba616310 0 6 (140339654262071) box27719_12_gram12 box27719_12_gram13
private theorem box27719_12_gram11_checked : box27719_12_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram11_run box27719_12_gram11_left_eq box27719_12_gram11_right_eq box27719_12_gram12_checked box27719_12_gram13_checked

private def box27719_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram10_right.bind (run row27719Orientation.signs 7 0xba61a186b165b065a65364516310))).map Grid.toRows)
private def box27719_12_gram18_run0 : Option (Grid 12) := box27719_12_gram18_run0Rows.map Grid.ofRows
private theorem box27719_12_gram18_run0_eq : (box27719_12_gram10_right.bind (run row27719Orientation.signs 7 0xba61a186b165b065a65364516310)) = box27719_12_gram18_run0 := by decide +kernel

private theorem box27719_12_gram18_run : box27719_12_gram10_right.bind (run row27719Orientation.signs 7 0xba61a186b165b065a65364516310) = box27719_12_gram18_run0 :=
  box27719_12_gram18_run0_eq

private def box27719_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram18_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27719_12_gram18_left : Option (Grid 12) := box27719_12_gram18_leftRows.map Grid.ofRows
private theorem box27719_12_gram18_left_eq : splitChild? row27719Orientation.signs box27719_12_gram18_run0 0 0 0 6 (140339654262071) false = box27719_12_gram18_left := by decide +kernel

private def box27719_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram18_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27719_12_gram18_right : Option (Grid 12) := box27719_12_gram18_rightRows.map Grid.ofRows
private theorem box27719_12_gram18_right_eq : splitChild? row27719Orientation.signs box27719_12_gram18_run0 0 0 0 6 (140339654262071) true = box27719_12_gram18_right := by decide +kernel

private def box27719_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram18_left.bind (run row27719Orientation.signs 13 0x63b9b36563b9b36563b9968398b3b3a8a386ba65b365a6536310))).map Grid.toRows)
private def box27719_12_gram19_run0 : Option (Grid 12) := box27719_12_gram19_run0Rows.map Grid.ofRows
private theorem box27719_12_gram19_run0_eq : (box27719_12_gram18_left.bind (run row27719Orientation.signs 13 0x63b9b36563b9b36563b9968398b3b3a8a386ba65b365a6536310)) = box27719_12_gram19_run0 := by decide +kernel

private theorem box27719_12_gram19_run : box27719_12_gram18_left.bind (run row27719Orientation.signs 13 0x63b9b36563b9b36563b9968398b3b3a8a386ba65b365a6536310) = box27719_12_gram19_run0 :=
  box27719_12_gram19_run0_eq

private def box27719_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram19_run0 0 0 1 6 (97379342164345) false).map Grid.toRows)
private def box27719_12_gram19_left : Option (Grid 12) := box27719_12_gram19_leftRows.map Grid.ofRows
private theorem box27719_12_gram19_left_eq : splitChild? row27719Orientation.signs box27719_12_gram19_run0 0 0 1 6 (97379342164345) false = box27719_12_gram19_left := by decide +kernel

private def box27719_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram19_run0 0 0 1 6 (97379342164345) true).map Grid.toRows)
private def box27719_12_gram19_right : Option (Grid 12) := box27719_12_gram19_rightRows.map Grid.ofRows
private theorem box27719_12_gram19_right_eq : splitChild? row27719Orientation.signs box27719_12_gram19_run0 0 0 1 6 (97379342164345) true = box27719_12_gram19_right := by decide +kernel

private def box27719_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram19_left.bind (run row27719Orientation.signs 11 0x60515031613063b9b3a853b6ba65a653b36150616310))).map Grid.toRows)
private def box27719_12_gram20_run0 : Option (Grid 12) := box27719_12_gram20_run0Rows.map Grid.ofRows
private theorem box27719_12_gram20_run0_eq : (box27719_12_gram19_left.bind (run row27719Orientation.signs 11 0x60515031613063b9b3a853b6ba65a653b36150616310)) = box27719_12_gram20_run0 := by decide +kernel

private theorem box27719_12_gram20_run : box27719_12_gram19_left.bind (run row27719Orientation.signs 11 0x60515031613063b9b3a853b6ba65a653b36150616310) = box27719_12_gram20_run0 :=
  box27719_12_gram20_run0_eq

def box27719_12_gram20 : Tree 12 := .close 11 0x60515031613063b9b3a853b6ba65a653b36150616310
private theorem box27719_12_gram20_checked : box27719_12_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram20_run (by decide +kernel)

private def box27719_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram19_right.bind (run row27719Orientation.signs 9 0xb061b031b310b165b065b083b36180615061))).map Grid.toRows)
private def box27719_12_gram21_run0 : Option (Grid 12) := box27719_12_gram21_run0Rows.map Grid.ofRows
private theorem box27719_12_gram21_run0_eq : (box27719_12_gram19_right.bind (run row27719Orientation.signs 9 0xb061b031b310b165b065b083b36180615061)) = box27719_12_gram21_run0 := by decide +kernel

private theorem box27719_12_gram21_run : box27719_12_gram19_right.bind (run row27719Orientation.signs 9 0xb061b031b310b165b065b083b36180615061) = box27719_12_gram21_run0 :=
  box27719_12_gram21_run0_eq

def box27719_12_gram21 : Tree 12 := .close 9 0xb061b031b310b165b065b083b36180615061
private theorem box27719_12_gram21_checked : box27719_12_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram21_run (by decide +kernel)

def box27719_12_gram19 : Tree 12 := .split 13 0x63b9b36563b9b36563b9968398b3b3a8a386ba65b365a6536310 1 6 (97379342164345) box27719_12_gram20 box27719_12_gram21
private theorem box27719_12_gram19_checked : box27719_12_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram19_run box27719_12_gram19_left_eq box27719_12_gram19_right_eq box27719_12_gram20_checked box27719_12_gram21_checked

private def box27719_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram18_right.bind (run row27719Orientation.signs 4 0x84b184b9b490b061))).map Grid.toRows)
private def box27719_12_gram22_run0 : Option (Grid 12) := box27719_12_gram22_run0Rows.map Grid.ofRows
private theorem box27719_12_gram22_run0_eq : (box27719_12_gram18_right.bind (run row27719Orientation.signs 4 0x84b184b9b490b061)) = box27719_12_gram22_run0 := by decide +kernel

private theorem box27719_12_gram22_run : box27719_12_gram18_right.bind (run row27719Orientation.signs 4 0x84b184b9b490b061) = box27719_12_gram22_run0 :=
  box27719_12_gram22_run0_eq

private def box27719_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram22_run0 0 0 1 6 (97379342164345) false).map Grid.toRows)
private def box27719_12_gram22_left : Option (Grid 12) := box27719_12_gram22_leftRows.map Grid.ofRows
private theorem box27719_12_gram22_left_eq : splitChild? row27719Orientation.signs box27719_12_gram22_run0 0 0 1 6 (97379342164345) false = box27719_12_gram22_left := by decide +kernel

private def box27719_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram22_run0 0 0 1 6 (97379342164345) true).map Grid.toRows)
private def box27719_12_gram22_right : Option (Grid 12) := box27719_12_gram22_rightRows.map Grid.ofRows
private theorem box27719_12_gram22_right_eq : splitChild? row27719Orientation.signs box27719_12_gram22_run0 0 0 1 6 (97379342164345) true = box27719_12_gram22_right := by decide +kernel

private def box27719_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram22_left.bind (run row27719Orientation.signs 13 0x96a340b1b490a386a0838061a98386b1b061a386b1656481ba61))).map Grid.toRows)
private def box27719_12_gram23_run0 : Option (Grid 12) := box27719_12_gram23_run0Rows.map Grid.ofRows
private theorem box27719_12_gram23_run0_eq : (box27719_12_gram22_left.bind (run row27719Orientation.signs 13 0x96a340b1b490a386a0838061a98386b1b061a386b1656481ba61)) = box27719_12_gram23_run0 := by decide +kernel

private theorem box27719_12_gram23_run : box27719_12_gram22_left.bind (run row27719Orientation.signs 13 0x96a340b1b490a386a0838061a98386b1b061a386b1656481ba61) = box27719_12_gram23_run0 :=
  box27719_12_gram23_run0_eq

private def box27719_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram23_run0 0 0 0 6 (151714803539832) false).map Grid.toRows)
private def box27719_12_gram23_left : Option (Grid 12) := box27719_12_gram23_leftRows.map Grid.ofRows
private theorem box27719_12_gram23_left_eq : splitChild? row27719Orientation.signs box27719_12_gram23_run0 0 0 0 6 (151714803539832) false = box27719_12_gram23_left := by decide +kernel

private def box27719_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram23_run0 0 0 0 6 (151714803539832) true).map Grid.toRows)
private def box27719_12_gram23_right : Option (Grid 12) := box27719_12_gram23_rightRows.map Grid.ofRows
private theorem box27719_12_gram23_right_eq : splitChild? row27719Orientation.signs box27719_12_gram23_run0 0 0 0 6 (151714803539832) true = box27719_12_gram23_right := by decide +kernel

private def box27719_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram23_left.bind (run row27719Orientation.signs 24 0x42a7a463a26364b143b142b132b143b032b0b49063b943b9a3b8b3a8a386ba65a6539653b361b2613261b06121606310))).map Grid.toRows)
private def box27719_12_gram24_run0 : Option (Grid 12) := box27719_12_gram24_run0Rows.map Grid.ofRows
private theorem box27719_12_gram24_run0_eq : (box27719_12_gram23_left.bind (run row27719Orientation.signs 24 0x42a7a463a26364b143b142b132b143b032b0b49063b943b9a3b8b3a8a386ba65a6539653b361b2613261b06121606310)) = box27719_12_gram24_run0 := by decide +kernel

private theorem box27719_12_gram24_run : box27719_12_gram23_left.bind (run row27719Orientation.signs 24 0x42a7a463a26364b143b142b132b143b032b0b49063b943b9a3b8b3a8a386ba65a6539653b361b2613261b06121606310) = box27719_12_gram24_run0 :=
  box27719_12_gram24_run0_eq

def box27719_12_gram24 : Tree 12 := .close 24 0x42a7a463a26364b143b142b132b143b032b0b49063b943b9a3b8b3a8a386ba65a6539653b361b2613261b06121606310
private theorem box27719_12_gram24_checked : box27719_12_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram24_run (by decide +kernel)

private def box27719_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram23_right.bind (run row27719Orientation.signs 32 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764a953a4724062764284b1b49043b9a9b8a3b842a7a48698b384b164b142b140b1a051b490b3105310b3a8a2b5ba65a1655263a653b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram25_run0 : Option (Grid 12) := box27719_12_gram25_run0Rows.map Grid.ofRows
private theorem box27719_12_gram25_run0_eq : (box27719_12_gram23_right.bind (run row27719Orientation.signs 32 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764a953a4724062764284b1b49043b9a9b8a3b842a7a48698b384b164b142b140b1a051b490b3105310b3a8a2b5ba65a1655263a653b2615261b061506121606310)) = box27719_12_gram25_run0 := by decide +kernel

private def box27719_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram25_run0.bind (run row27719Orientation.signs 32 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764))).map Grid.toRows)
private def box27719_12_gram25_run32 : Option (Grid 12) := box27719_12_gram25_run32Rows.map Grid.ofRows
private theorem box27719_12_gram25_run32_eq : (box27719_12_gram25_run0.bind (run row27719Orientation.signs 32 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764)) = box27719_12_gram25_run32 := by decide +kernel

private def box27719_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram25_run32.bind (run row27719Orientation.signs 32 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493))).map Grid.toRows)
private def box27719_12_gram25_run64 : Option (Grid 12) := box27719_12_gram25_run64Rows.map Grid.ofRows
private theorem box27719_12_gram25_run64_eq : (box27719_12_gram25_run32.bind (run row27719Orientation.signs 32 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493)) = box27719_12_gram25_run64 := by decide +kernel

private def box27719_12_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram25_run64.bind (run row27719Orientation.signs 8 0xa0767095a07476a395a375a390a37062))).map Grid.toRows)
private def box27719_12_gram25_run96 : Option (Grid 12) := box27719_12_gram25_run96Rows.map Grid.ofRows
private theorem box27719_12_gram25_run96_eq : (box27719_12_gram25_run64.bind (run row27719Orientation.signs 8 0xa0767095a07476a395a375a390a37062)) = box27719_12_gram25_run96 := by decide +kernel

private theorem box27719_12_gram25_run : box27719_12_gram23_right.bind (run row27719Orientation.signs 104 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764a953a4724062764284b1b49043b9a9b8a3b842a7a48698b384b164b142b140b1a051b490b3105310b3a8a2b5ba65a1655263a653b2615261b061506121606310) = box27719_12_gram25_run96 :=
  run_from_eq row27719Orientation.signs 32 72 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764a953a4724062764284b1b49043b9a9b8a3b842a7a48698b384b164b142b140b1a051b490b3105310b3a8a2b5ba65a1655263a653b2615261b061506121606310 box27719_12_gram25_run0_eq (run_from_eq row27719Orientation.signs 32 40 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764 box27719_12_gram25_run32_eq (run_from_eq row27719Orientation.signs 32 8 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493 box27719_12_gram25_run64_eq (box27719_12_gram25_run96_eq)))

def box27719_12_gram25 : Tree 12 := .close 104 0xa0767095a07476a395a375a390a370624062764264b173a0b490a490a970974042a7739597b4a07476a375a390a3a493756370624062b74264b142b17341b490a940431063b942a7736496a376a3a493a472406264b142b173414031b490a940431063b942a7a48671b4a27473649683a4724062b742764284b164b142b1403143b0b490b7a873a842a7a486a2748764a953a4724062764284b1b49043b9a9b8a3b842a7a48698b384b164b142b140b1a051b490b3105310b3a8a2b5ba65a1655263a653b2615261b061506121606310
private theorem box27719_12_gram25_checked : box27719_12_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram25_run (by decide +kernel)

def box27719_12_gram23 : Tree 12 := .split 13 0x96a340b1b490a386a0838061a98386b1b061a386b1656481ba61 0 6 (151714803539832) box27719_12_gram24 box27719_12_gram25
private theorem box27719_12_gram23_checked : box27719_12_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram23_run box27719_12_gram23_left_eq box27719_12_gram23_right_eq box27719_12_gram24_checked box27719_12_gram25_checked

private def box27719_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram22_right.bind (run row27719Orientation.signs 32 0x6042403143b942a7a4868463a26384b164b1b321b4904310321021b4406242b1436142a7a486a26384b164b1b490a38686b140b16481b261b0613250b1655263a6535261506121606310))).map Grid.toRows)
private def box27719_12_gram26_run0 : Option (Grid 12) := box27719_12_gram26_run0Rows.map Grid.ofRows
private theorem box27719_12_gram26_run0_eq : (box27719_12_gram22_right.bind (run row27719Orientation.signs 32 0x6042403143b942a7a4868463a26384b164b1b321b4904310321021b4406242b1436142a7a486a26384b164b1b490a38686b140b16481b261b0613250b1655263a6535261506121606310)) = box27719_12_gram26_run0 := by decide +kernel

private def box27719_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram26_run0.bind (run row27719Orientation.signs 5 0x6042403143b942a7a486))).map Grid.toRows)
private def box27719_12_gram26_run32 : Option (Grid 12) := box27719_12_gram26_run32Rows.map Grid.ofRows
private theorem box27719_12_gram26_run32_eq : (box27719_12_gram26_run0.bind (run row27719Orientation.signs 5 0x6042403143b942a7a486)) = box27719_12_gram26_run32 := by decide +kernel

private theorem box27719_12_gram26_run : box27719_12_gram22_right.bind (run row27719Orientation.signs 37 0x6042403143b942a7a4868463a26384b164b1b321b4904310321021b4406242b1436142a7a486a26384b164b1b490a38686b140b16481b261b0613250b1655263a6535261506121606310) = box27719_12_gram26_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0x6042403143b942a7a4868463a26384b164b1b321b4904310321021b4406242b1436142a7a486a26384b164b1b490a38686b140b16481b261b0613250b1655263a6535261506121606310 box27719_12_gram26_run0_eq (box27719_12_gram26_run32_eq)

def box27719_12_gram26 : Tree 12 := .close 37 0x6042403143b942a7a4868463a26384b164b1b321b4904310321021b4406242b1436142a7a486a26384b164b1b490a38686b140b16481b261b0613250b1655263a6535261506121606310
private theorem box27719_12_gram26_checked : box27719_12_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram26_run (by decide +kernel)

def box27719_12_gram22 : Tree 12 := .split 4 0x84b184b9b490b061 1 6 (97379342164345) box27719_12_gram23 box27719_12_gram26
private theorem box27719_12_gram22_checked : box27719_12_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram22_run box27719_12_gram22_left_eq box27719_12_gram22_right_eq box27719_12_gram23_checked box27719_12_gram26_checked

def box27719_12_gram18 : Tree 12 := .split 7 0xba61a186b165b065a65364516310 0 6 (140339654262071) box27719_12_gram19 box27719_12_gram22
private theorem box27719_12_gram18_checked : box27719_12_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram18_run box27719_12_gram18_left_eq box27719_12_gram18_right_eq box27719_12_gram19_checked box27719_12_gram22_checked

def box27719_12_gram10 : Tree 12 := .split 0 0x0 1 6 (75137100611486) box27719_12_gram11 box27719_12_gram18
theorem box27719_12_gram10_checked : box27719_12_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram10_run box27719_12_gram10_left_eq box27719_12_gram10_right_eq box27719_12_gram11_checked box27719_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
