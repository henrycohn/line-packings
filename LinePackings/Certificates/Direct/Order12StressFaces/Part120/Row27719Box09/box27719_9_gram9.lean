module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09.Bounds

/-! # Gram checks for row 27719 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_9_gram9_run : box27719_9_gram8_left.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram8_left :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram8_left

private def box27719_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram8_left 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27719_9_gram9_left : Option (Grid 12) := box27719_9_gram9_leftRows.map Grid.ofRows
private theorem box27719_9_gram9_left_eq : splitChild? row27719Orientation.signs box27719_9_gram8_left 0 0 0 6 (161441033371359) false = box27719_9_gram9_left := by decide +kernel

private def box27719_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram8_left 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27719_9_gram9_right : Option (Grid 12) := box27719_9_gram9_rightRows.map Grid.ofRows
private theorem box27719_9_gram9_right_eq : splitChild? row27719Orientation.signs box27719_9_gram8_left 0 0 0 6 (161441033371359) true = box27719_9_gram9_right := by decide +kernel

private theorem box27719_9_gram10_run : box27719_9_gram9_left.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram9_left :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram9_left

private def box27719_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram9_left 0 0 1 6 (72551732516032) false).map Grid.toRows)
private def box27719_9_gram10_left : Option (Grid 12) := box27719_9_gram10_leftRows.map Grid.ofRows
private theorem box27719_9_gram10_left_eq : splitChild? row27719Orientation.signs box27719_9_gram9_left 0 0 1 6 (72551732516032) false = box27719_9_gram10_left := by decide +kernel

private def box27719_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram9_left 0 0 1 6 (72551732516032) true).map Grid.toRows)
private def box27719_9_gram10_right : Option (Grid 12) := box27719_9_gram10_rightRows.map Grid.ofRows
private theorem box27719_9_gram10_right_eq : splitChild? row27719Orientation.signs box27719_9_gram9_left 0 0 1 6 (72551732516032) true = box27719_9_gram10_right := by decide +kernel

private def box27719_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram10_left.bind (run row27719Orientation.signs 5 0xa983a386a165ba616310))).map Grid.toRows)
private def box27719_9_gram11_run0 : Option (Grid 12) := box27719_9_gram11_run0Rows.map Grid.ofRows
private theorem box27719_9_gram11_run0_eq : (box27719_9_gram10_left.bind (run row27719Orientation.signs 5 0xa983a386a165ba616310)) = box27719_9_gram11_run0 := by decide +kernel

private theorem box27719_9_gram11_run : box27719_9_gram10_left.bind (run row27719Orientation.signs 5 0xa983a386a165ba616310) = box27719_9_gram11_run0 :=
  box27719_9_gram11_run0_eq

private def box27719_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram11_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27719_9_gram11_left : Option (Grid 12) := box27719_9_gram11_leftRows.map Grid.ofRows
private theorem box27719_9_gram11_left_eq : splitChild? row27719Orientation.signs box27719_9_gram11_run0 0 0 0 6 (138420428953118) false = box27719_9_gram11_left := by decide +kernel

private def box27719_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram11_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27719_9_gram11_right : Option (Grid 12) := box27719_9_gram11_rightRows.map Grid.ofRows
private theorem box27719_9_gram11_right_eq : splitChild? row27719Orientation.signs box27719_9_gram11_run0 0 0 0 6 (138420428953118) true = box27719_9_gram11_right := by decide +kernel

private def box27719_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_9_gram12_run0 : Option (Grid 12) := box27719_9_gram12_run0Rows.map Grid.ofRows
private theorem box27719_9_gram12_run0_eq : (box27719_9_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310)) = box27719_9_gram12_run0 := by decide +kernel

private theorem box27719_9_gram12_run : box27719_9_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310) = box27719_9_gram12_run0 :=
  box27719_9_gram12_run0_eq

def box27719_9_gram12 : Tree 12 := .close 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310
private theorem box27719_9_gram12_checked : box27719_9_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram12_run (by decide +kernel)

private def box27719_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram11_right.bind (run row27719Orientation.signs 4 0xa051a38650616310))).map Grid.toRows)
private def box27719_9_gram13_run0 : Option (Grid 12) := box27719_9_gram13_run0Rows.map Grid.ofRows
private theorem box27719_9_gram13_run0_eq : (box27719_9_gram11_right.bind (run row27719Orientation.signs 4 0xa051a38650616310)) = box27719_9_gram13_run0 := by decide +kernel

private theorem box27719_9_gram13_run : box27719_9_gram11_right.bind (run row27719Orientation.signs 4 0xa051a38650616310) = box27719_9_gram13_run0 :=
  box27719_9_gram13_run0_eq

private def box27719_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram13_run0 0 0 1 6 (50063314234064) false).map Grid.toRows)
private def box27719_9_gram13_left : Option (Grid 12) := box27719_9_gram13_leftRows.map Grid.ofRows
private theorem box27719_9_gram13_left_eq : splitChild? row27719Orientation.signs box27719_9_gram13_run0 0 0 1 6 (50063314234064) false = box27719_9_gram13_left := by decide +kernel

private def box27719_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram13_run0 0 0 1 6 (50063314234064) true).map Grid.toRows)
private def box27719_9_gram13_right : Option (Grid 12) := box27719_9_gram13_rightRows.map Grid.ofRows
private theorem box27719_9_gram13_right_eq : splitChild? row27719Orientation.signs box27719_9_gram13_run0 0 0 1 6 (50063314234064) true = box27719_9_gram13_right := by decide +kernel

private def box27719_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram13_left.bind (run row27719Orientation.signs 22 0xb42042a7a2b5ba65a4b0b49052b6a653b062b2615261b061a0515310a186b165a165b162b261506121606310))).map Grid.toRows)
private def box27719_9_gram14_run0 : Option (Grid 12) := box27719_9_gram14_run0Rows.map Grid.ofRows
private theorem box27719_9_gram14_run0_eq : (box27719_9_gram13_left.bind (run row27719Orientation.signs 22 0xb42042a7a2b5ba65a4b0b49052b6a653b062b2615261b061a0515310a186b165a165b162b261506121606310)) = box27719_9_gram14_run0 := by decide +kernel

private theorem box27719_9_gram14_run : box27719_9_gram13_left.bind (run row27719Orientation.signs 22 0xb42042a7a2b5ba65a4b0b49052b6a653b062b2615261b061a0515310a186b165a165b162b261506121606310) = box27719_9_gram14_run0 :=
  box27719_9_gram14_run0_eq

def box27719_9_gram14 : Tree 12 := .close 22 0xb42042a7a2b5ba65a4b0b49052b6a653b062b2615261b061a0515310a186b165a165b162b261506121606310
private theorem box27719_9_gram14_checked : box27719_9_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram14_run (by decide +kernel)

private def box27719_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram13_right.bind (run row27719Orientation.signs 32 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b842a752b6a2b580a3a953965386b1b361b261b061a051a9b0a4b0b49063b9a3b8b3a852b6ba65b365b16596a3a083a653b062b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_9_gram15_run0 : Option (Grid 12) := box27719_9_gram15_run0Rows.map Grid.ofRows
private theorem box27719_9_gram15_run0_eq : (box27719_9_gram13_right.bind (run row27719Orientation.signs 32 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b842a752b6a2b580a3a953965386b1b361b261b061a051a9b0a4b0b49063b9a3b8b3a852b6ba65b365b16596a3a083a653b062b2615261b0618061506121606310)) = box27719_9_gram15_run0 := by decide +kernel

private def box27719_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram15_run0.bind (run row27719Orientation.signs 28 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b8))).map Grid.toRows)
private def box27719_9_gram15_run32 : Option (Grid 12) := box27719_9_gram15_run32Rows.map Grid.ofRows
private theorem box27719_9_gram15_run32_eq : (box27719_9_gram15_run0.bind (run row27719Orientation.signs 28 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b8)) = box27719_9_gram15_run32 := by decide +kernel

private theorem box27719_9_gram15_run : box27719_9_gram13_right.bind (run row27719Orientation.signs 60 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b842a752b6a2b580a3a953965386b1b361b261b061a051a9b0a4b0b49063b9a3b8b3a852b6ba65b365b16596a3a083a653b062b2615261b0618061506121606310) = box27719_9_gram15_run32 :=
  run_from_eq row27719Orientation.signs 32 28 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b842a752b6a2b580a3a953965386b1b361b261b061a051a9b0a4b0b49063b9a3b8b3a852b6ba65b365b16596a3a083a653b062b2615261b0618061506121606310 box27719_9_gram15_run0_eq (box27719_9_gram15_run32_eq)

def box27719_9_gram15 : Tree 12 := .close 60 0x312032a6a38621b4a274a47286b1b42142b0b490a490a94063b942a7a2b5a274b083a0838163a953a472b361806142b0b490a49063b9a3b842a752b6a2b580a3a953965386b1b361b261b061a051a9b0a4b0b49063b9a3b8b3a852b6ba65b365b16596a3a083a653b062b2615261b0618061506121606310
private theorem box27719_9_gram15_checked : box27719_9_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram15_run (by decide +kernel)

def box27719_9_gram13 : Tree 12 := .split 4 0xa051a38650616310 1 6 (50063314234064) box27719_9_gram14 box27719_9_gram15
private theorem box27719_9_gram13_checked : box27719_9_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram13_run box27719_9_gram13_left_eq box27719_9_gram13_right_eq box27719_9_gram14_checked box27719_9_gram15_checked

def box27719_9_gram11 : Tree 12 := .split 5 0xa983a386a165ba616310 0 6 (138420428953118) box27719_9_gram12 box27719_9_gram13
private theorem box27719_9_gram11_checked : box27719_9_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram11_run box27719_9_gram11_left_eq box27719_9_gram11_right_eq box27719_9_gram12_checked box27719_9_gram13_checked

private def box27719_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram10_right.bind (run row27719Orientation.signs 15 0x84b9a983ba616451b490a386a18686b1b061b165a653b062b26121606310))).map Grid.toRows)
private def box27719_9_gram16_run0 : Option (Grid 12) := box27719_9_gram16_run0Rows.map Grid.ofRows
private theorem box27719_9_gram16_run0_eq : (box27719_9_gram10_right.bind (run row27719Orientation.signs 15 0x84b9a983ba616451b490a386a18686b1b061b165a653b062b26121606310)) = box27719_9_gram16_run0 := by decide +kernel

private theorem box27719_9_gram16_run : box27719_9_gram10_right.bind (run row27719Orientation.signs 15 0x84b9a983ba616451b490a386a18686b1b061b165a653b062b26121606310) = box27719_9_gram16_run0 :=
  box27719_9_gram16_run0_eq

private def box27719_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram16_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27719_9_gram16_left : Option (Grid 12) := box27719_9_gram16_leftRows.map Grid.ofRows
private theorem box27719_9_gram16_left_eq : splitChild? row27719Orientation.signs box27719_9_gram16_run0 0 0 0 6 (138420428953118) false = box27719_9_gram16_left := by decide +kernel

private def box27719_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram16_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27719_9_gram16_right : Option (Grid 12) := box27719_9_gram16_rightRows.map Grid.ofRows
private theorem box27719_9_gram16_right_eq : splitChild? row27719Orientation.signs box27719_9_gram16_run0 0 0 0 6 (138420428953118) true = box27719_9_gram16_right := by decide +kernel

private def box27719_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram16_left.bind (run row27719Orientation.signs 27 0x10b3b061b031b32132603250b3a853b652b6b165b083ba63b261806150612160613063b9a3b8b36563b9b3a8ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_9_gram17_run0 : Option (Grid 12) := box27719_9_gram17_run0Rows.map Grid.ofRows
private theorem box27719_9_gram17_run0_eq : (box27719_9_gram16_left.bind (run row27719Orientation.signs 27 0x10b3b061b031b32132603250b3a853b652b6b165b083ba63b261806150612160613063b9a3b8b36563b9b3a8ba65b36596a3a6536310)) = box27719_9_gram17_run0 := by decide +kernel

private theorem box27719_9_gram17_run : box27719_9_gram16_left.bind (run row27719Orientation.signs 27 0x10b3b061b031b32132603250b3a853b652b6b165b083ba63b261806150612160613063b9a3b8b36563b9b3a8ba65b36596a3a6536310) = box27719_9_gram17_run0 :=
  box27719_9_gram17_run0_eq

def box27719_9_gram17 : Tree 12 := .close 27 0x10b3b061b031b32132603250b3a853b652b6b165b083ba63b261806150612160613063b9a3b8b36563b9b3a8ba65b36596a3a6536310
private theorem box27719_9_gram17_checked : box27719_9_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram17_run (by decide +kernel)

private def box27719_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram16_right.bind (run row27719Orientation.signs 2 0x84b196a3))).map Grid.toRows)
private def box27719_9_gram18_run0 : Option (Grid 12) := box27719_9_gram18_run0Rows.map Grid.ofRows
private theorem box27719_9_gram18_run0_eq : (box27719_9_gram16_right.bind (run row27719Orientation.signs 2 0x84b196a3)) = box27719_9_gram18_run0 := by decide +kernel

private theorem box27719_9_gram18_run : box27719_9_gram16_right.bind (run row27719Orientation.signs 2 0x84b196a3) = box27719_9_gram18_run0 :=
  box27719_9_gram18_run0_eq

private def box27719_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram18_run0 0 0 1 6 (95040150798000) false).map Grid.toRows)
private def box27719_9_gram18_left : Option (Grid 12) := box27719_9_gram18_leftRows.map Grid.ofRows
private theorem box27719_9_gram18_left_eq : splitChild? row27719Orientation.signs box27719_9_gram18_run0 0 0 1 6 (95040150798000) false = box27719_9_gram18_left := by decide +kernel

private def box27719_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram18_run0 0 0 1 6 (95040150798000) true).map Grid.toRows)
private def box27719_9_gram18_right : Option (Grid 12) := box27719_9_gram18_rightRows.map Grid.ofRows
private theorem box27719_9_gram18_right_eq : splitChild? row27719Orientation.signs box27719_9_gram18_run0 0 0 1 6 (95040150798000) true = box27719_9_gram18_right := by decide +kernel

private def box27719_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram18_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1b3614361b49063b942a752b6a486a2b598b3968398b186b184b164b140b1b261b061b490b310b3a852b691b6ba65b1655263a6536481ba61b261b06121606310))).map Grid.toRows)
private def box27719_9_gram19_run0 : Option (Grid 12) := box27719_9_gram19_run0Rows.map Grid.ofRows
private theorem box27719_9_gram19_run0_eq : (box27719_9_gram18_left.bind (run row27719Orientation.signs 32 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1b3614361b49063b942a752b6a486a2b598b3968398b186b184b164b140b1b261b061b490b310b3a852b691b6ba65b1655263a6536481ba61b261b06121606310)) = box27719_9_gram19_run0 := by decide +kernel

private def box27719_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram19_run0.bind (run row27719Orientation.signs 24 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1))).map Grid.toRows)
private def box27719_9_gram19_run32 : Option (Grid 12) := box27719_9_gram19_run32Rows.map Grid.ofRows
private theorem box27719_9_gram19_run32_eq : (box27719_9_gram19_run0.bind (run row27719Orientation.signs 24 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1)) = box27719_9_gram19_run32 := by decide +kernel

private theorem box27719_9_gram19_run : box27719_9_gram18_left.bind (run row27719Orientation.signs 56 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1b3614361b49063b942a752b6a486a2b598b3968398b186b184b164b140b1b261b061b490b310b3a852b691b6ba65b1655263a6536481ba61b261b06121606310) = box27719_9_gram19_run32 :=
  run_from_eq row27719Orientation.signs 32 24 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1b3614361b49063b942a752b6a486a2b598b3968398b186b184b164b140b1b261b061b490b310b3a852b691b6ba65b1655263a6536481ba61b261b06121606310 box27719_9_gram19_run0_eq (box27719_9_gram19_run32_eq)

def box27719_9_gram19 : Tree 12 := .close 56 0x642042a7a4868463a263406284b164b14031b4904310321063b943b942a7a486a386a2b521b49683406284b164b142b1b3614361b49063b942a752b6a486a2b598b3968398b186b184b164b140b1b261b061b490b310b3a852b691b6ba65b1655263a6536481ba61b261b06121606310
private theorem box27719_9_gram19_checked : box27719_9_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram19_run (by decide +kernel)

private def box27719_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram18_right.bind (run row27719Orientation.signs 22 0xb641b421642042a7a486a26386b184b164b142b1b4903250a386b165b065526364815261b061506121606310))).map Grid.toRows)
private def box27719_9_gram20_run0 : Option (Grid 12) := box27719_9_gram20_run0Rows.map Grid.ofRows
private theorem box27719_9_gram20_run0_eq : (box27719_9_gram18_right.bind (run row27719Orientation.signs 22 0xb641b421642042a7a486a26386b184b164b142b1b4903250a386b165b065526364815261b061506121606310)) = box27719_9_gram20_run0 := by decide +kernel

private theorem box27719_9_gram20_run : box27719_9_gram18_right.bind (run row27719Orientation.signs 22 0xb641b421642042a7a486a26386b184b164b142b1b4903250a386b165b065526364815261b061506121606310) = box27719_9_gram20_run0 :=
  box27719_9_gram20_run0_eq

def box27719_9_gram20 : Tree 12 := .close 22 0xb641b421642042a7a486a26386b184b164b142b1b4903250a386b165b065526364815261b061506121606310
private theorem box27719_9_gram20_checked : box27719_9_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram20_run (by decide +kernel)

def box27719_9_gram18 : Tree 12 := .split 2 0x84b196a3 1 6 (95040150798000) box27719_9_gram19 box27719_9_gram20
private theorem box27719_9_gram18_checked : box27719_9_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram18_run box27719_9_gram18_left_eq box27719_9_gram18_right_eq box27719_9_gram19_checked box27719_9_gram20_checked

def box27719_9_gram16 : Tree 12 := .split 15 0x84b9a983ba616451b490a386a18686b1b061b165a653b062b26121606310 0 6 (138420428953118) box27719_9_gram17 box27719_9_gram18
private theorem box27719_9_gram16_checked : box27719_9_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram16_run box27719_9_gram16_left_eq box27719_9_gram16_right_eq box27719_9_gram17_checked box27719_9_gram18_checked

def box27719_9_gram10 : Tree 12 := .split 0 0x0 1 6 (72551732516032) box27719_9_gram11 box27719_9_gram16
private theorem box27719_9_gram10_checked : box27719_9_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram10_run box27719_9_gram10_left_eq box27719_9_gram10_right_eq box27719_9_gram11_checked box27719_9_gram16_checked

private theorem box27719_9_gram21_run : box27719_9_gram9_right.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram9_right :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram9_right

private def box27719_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram9_right 0 0 1 6 (73438013386500) false).map Grid.toRows)
private def box27719_9_gram21_left : Option (Grid 12) := box27719_9_gram21_leftRows.map Grid.ofRows
private theorem box27719_9_gram21_left_eq : splitChild? row27719Orientation.signs box27719_9_gram9_right 0 0 1 6 (73438013386500) false = box27719_9_gram21_left := by decide +kernel

private def box27719_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram9_right 0 0 1 6 (73438013386500) true).map Grid.toRows)
private def box27719_9_gram21_right : Option (Grid 12) := box27719_9_gram21_rightRows.map Grid.ofRows
private theorem box27719_9_gram21_right_eq : splitChild? row27719Orientation.signs box27719_9_gram9_right 0 0 1 6 (73438013386500) true = box27719_9_gram21_right := by decide +kernel

private def box27719_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram21_left.bind (run row27719Orientation.signs 4 0xa051a16550616351))).map Grid.toRows)
private def box27719_9_gram22_run0 : Option (Grid 12) := box27719_9_gram22_run0Rows.map Grid.ofRows
private theorem box27719_9_gram22_run0_eq : (box27719_9_gram21_left.bind (run row27719Orientation.signs 4 0xa051a16550616351)) = box27719_9_gram22_run0 := by decide +kernel

private theorem box27719_9_gram22_run : box27719_9_gram21_left.bind (run row27719Orientation.signs 4 0xa051a16550616351) = box27719_9_gram22_run0 :=
  box27719_9_gram22_run0_eq

private def box27719_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram22_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27719_9_gram22_left : Option (Grid 12) := box27719_9_gram22_leftRows.map Grid.ofRows
private theorem box27719_9_gram22_left_eq : splitChild? row27719Orientation.signs box27719_9_gram22_run0 0 0 0 6 (184461637789600) false = box27719_9_gram22_left := by decide +kernel

private def box27719_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram22_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27719_9_gram22_right : Option (Grid 12) := box27719_9_gram22_rightRows.map Grid.ofRows
private theorem box27719_9_gram22_right_eq : splitChild? row27719Orientation.signs box27719_9_gram22_run0 0 0 0 6 (184461637789600) true = box27719_9_gram22_right := by decide +kernel

private def box27719_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram22_left.bind (run row27719Orientation.signs 3 0xa983a3866310))).map Grid.toRows)
private def box27719_9_gram23_run0 : Option (Grid 12) := box27719_9_gram23_run0Rows.map Grid.ofRows
private theorem box27719_9_gram23_run0_eq : (box27719_9_gram22_left.bind (run row27719Orientation.signs 3 0xa983a3866310)) = box27719_9_gram23_run0 := by decide +kernel

private theorem box27719_9_gram23_run : box27719_9_gram22_left.bind (run row27719Orientation.signs 3 0xa983a3866310) = box27719_9_gram23_run0 :=
  box27719_9_gram23_run0_eq

private def box27719_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram23_run0 0 0 1 6 (51392735539766) false).map Grid.toRows)
private def box27719_9_gram23_left : Option (Grid 12) := box27719_9_gram23_leftRows.map Grid.ofRows
private theorem box27719_9_gram23_left_eq : splitChild? row27719Orientation.signs box27719_9_gram23_run0 0 0 1 6 (51392735539766) false = box27719_9_gram23_left := by decide +kernel

private def box27719_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram23_run0 0 0 1 6 (51392735539766) true).map Grid.toRows)
private def box27719_9_gram23_right : Option (Grid 12) := box27719_9_gram23_rightRows.map Grid.ofRows
private theorem box27719_9_gram23_right_eq : splitChild? row27719Orientation.signs box27719_9_gram23_run0 0 0 1 6 (51392735539766) true = box27719_9_gram23_right := by decide +kernel

private def box27719_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram23_left.bind (run row27719Orientation.signs 32 0x42a7a2b542b121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a386a186ba65a165b065a653b162ba61b2615061635121606310))).map Grid.toRows)
private def box27719_9_gram24_run0 : Option (Grid 12) := box27719_9_gram24_run0Rows.map Grid.ofRows
private theorem box27719_9_gram24_run0_eq : (box27719_9_gram23_left.bind (run row27719Orientation.signs 32 0x42a7a2b542b121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a386a186ba65a165b065a653b162ba61b2615061635121606310)) = box27719_9_gram24_run0 := by decide +kernel

private theorem box27719_9_gram24_run : box27719_9_gram23_left.bind (run row27719Orientation.signs 32 0x42a7a2b542b121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a386a186ba65a165b065a653b162ba61b2615061635121606310) = box27719_9_gram24_run0 :=
  box27719_9_gram24_run0_eq

def box27719_9_gram24 : Tree 12 := .close 32 0x42a7a2b542b121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a386a186ba65a165b065a653b162ba61b2615061635121606310
private theorem box27719_9_gram24_checked : box27719_9_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram24_run (by decide +kernel)

private def box27719_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram23_right.bind (run row27719Orientation.signs 32 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5a49052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b410a386a186816386b1b261b061b165b0653261506121606310))).map Grid.toRows)
private def box27719_9_gram25_run0 : Option (Grid 12) := box27719_9_gram25_run0Rows.map Grid.ofRows
private theorem box27719_9_gram25_run0_eq : (box27719_9_gram23_right.bind (run row27719Orientation.signs 32 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5a49052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b410a386a186816386b1b261b061b165b0653261506121606310)) = box27719_9_gram25_run0 := by decide +kernel

private def box27719_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram25_run0.bind (run row27719Orientation.signs 32 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5))).map Grid.toRows)
private def box27719_9_gram25_run32 : Option (Grid 12) := box27719_9_gram25_run32Rows.map Grid.ofRows
private theorem box27719_9_gram25_run32_eq : (box27719_9_gram25_run0.bind (run row27719Orientation.signs 32 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5)) = box27719_9_gram25_run32 := by decide +kernel

private def box27719_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram25_run32.bind (run row27719Orientation.signs 1 0x4321))).map Grid.toRows)
private def box27719_9_gram25_run64 : Option (Grid 12) := box27719_9_gram25_run64Rows.map Grid.ofRows
private theorem box27719_9_gram25_run64_eq : (box27719_9_gram25_run32.bind (run row27719Orientation.signs 1 0x4321)) = box27719_9_gram25_run64 := by decide +kernel

private theorem box27719_9_gram25_run : box27719_9_gram23_right.bind (run row27719Orientation.signs 65 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5a49052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b410a386a186816386b1b261b061b165b0653261506121606310) = box27719_9_gram25_run64 :=
  run_from_eq row27719Orientation.signs 32 33 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5a49052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b410a386a186816386b1b261b061b165b0653261506121606310 box27719_9_gram25_run0_eq (run_from_eq row27719Orientation.signs 32 1 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5 box27719_9_gram25_run32_eq (box27719_9_gram25_run64_eq))

def box27719_9_gram25 : Tree 12 := .close 65 0x432121b0431043b940b2b0424031b421b321b490321043b942a7a2b542b1ba61b421a49042a74031a490a94043b9a65343b240b2a472b421b32121b0321042a7a2b5a49052b6a95342b1ba61b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0b490b410a386a186816386b1b261b061b165b0653261506121606310
private theorem box27719_9_gram25_checked : box27719_9_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram25_run (by decide +kernel)

def box27719_9_gram23 : Tree 12 := .split 3 0xa983a3866310 1 6 (51392735539766) box27719_9_gram24 box27719_9_gram25
private theorem box27719_9_gram23_checked : box27719_9_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram23_run box27719_9_gram23_left_eq box27719_9_gram23_right_eq box27719_9_gram24_checked box27719_9_gram25_checked

private def box27719_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram22_right.bind (run row27719Orientation.signs 32 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0a4b021b0b4903210a386a186a983a083816386b180b1ba61b26152613261b0616321602121b063103210a386a186b165b0658163b26150616021216061206310))).map Grid.toRows)
private def box27719_9_gram26_run0 : Option (Grid 12) := box27719_9_gram26_run0Rows.map Grid.ofRows
private theorem box27719_9_gram26_run0_eq : (box27719_9_gram22_right.bind (run row27719Orientation.signs 32 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0a4b021b0b4903210a386a186a983a083816386b180b1ba61b26152613261b0616321602121b063103210a386a186b165b0658163b26150616021216061206310)) = box27719_9_gram26_run0 := by decide +kernel

private def box27719_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram26_run0.bind (run row27719Orientation.signs 17 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0))).map Grid.toRows)
private def box27719_9_gram26_run32 : Option (Grid 12) := box27719_9_gram26_run32Rows.map Grid.ofRows
private theorem box27719_9_gram26_run32_eq : (box27719_9_gram26_run0.bind (run row27719Orientation.signs 17 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0)) = box27719_9_gram26_run32 := by decide +kernel

private theorem box27719_9_gram26_run : box27719_9_gram22_right.bind (run row27719Orientation.signs 49 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0a4b021b0b4903210a386a186a983a083816386b180b1ba61b26152613261b0616321602121b063103210a386a186b165b0658163b26150616021216061206310) = box27719_9_gram26_run32 :=
  run_from_eq row27719Orientation.signs 32 17 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0a4b021b0b4903210a386a186a983a083816386b180b1ba61b26152613261b0616321602121b063103210a386a186b165b0658163b26150616021216061206310 box27719_9_gram26_run0_eq (box27719_9_gram26_run32_eq)

def box27719_9_gram26 : Tree 12 := .close 49 0xa0b4b0a4a094ba83a083a953a47242b180b140b1b261a261b061a251b3216021a9b0a4b021b0b4903210a386a186a983a083816386b180b1ba61b26152613261b0616321602121b063103210a386a186b165b0658163b26150616021216061206310
private theorem box27719_9_gram26_checked : box27719_9_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram26_run (by decide +kernel)

def box27719_9_gram22 : Tree 12 := .split 4 0xa051a16550616351 0 6 (184461637789600) box27719_9_gram23 box27719_9_gram26
private theorem box27719_9_gram22_checked : box27719_9_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram22_run box27719_9_gram22_left_eq box27719_9_gram22_right_eq box27719_9_gram23_checked box27719_9_gram26_checked

private def box27719_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram21_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061))).map Grid.toRows)
private def box27719_9_gram27_run0 : Option (Grid 12) := box27719_9_gram27_run0Rows.map Grid.ofRows
private theorem box27719_9_gram27_run0_eq : (box27719_9_gram21_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061)) = box27719_9_gram27_run0 := by decide +kernel

private theorem box27719_9_gram27_run : box27719_9_gram21_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061) = box27719_9_gram27_run0 :=
  box27719_9_gram27_run0_eq

private def box27719_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram27_run0 0 0 0 6 (184461637789600) false).map Grid.toRows)
private def box27719_9_gram27_left : Option (Grid 12) := box27719_9_gram27_leftRows.map Grid.ofRows
private theorem box27719_9_gram27_left_eq : splitChild? row27719Orientation.signs box27719_9_gram27_run0 0 0 0 6 (184461637789600) false = box27719_9_gram27_left := by decide +kernel

private def box27719_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram27_run0 0 0 0 6 (184461637789600) true).map Grid.toRows)
private def box27719_9_gram27_right : Option (Grid 12) := box27719_9_gram27_rightRows.map Grid.ofRows
private theorem box27719_9_gram27_right_eq : splitChild? row27719Orientation.signs box27719_9_gram27_run0 0 0 0 6 (184461637789600) true = box27719_9_gram27_right := by decide +kernel

private theorem box27719_9_gram28_run : box27719_9_gram27_left.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram27_left :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram27_left

private def box27719_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram27_left 0 0 1 6 (95483291233234) false).map Grid.toRows)
private def box27719_9_gram28_left : Option (Grid 12) := box27719_9_gram28_leftRows.map Grid.ofRows
private theorem box27719_9_gram28_left_eq : splitChild? row27719Orientation.signs box27719_9_gram27_left 0 0 1 6 (95483291233234) false = box27719_9_gram28_left := by decide +kernel

private def box27719_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram27_left 0 0 1 6 (95483291233234) true).map Grid.toRows)
private def box27719_9_gram28_right : Option (Grid 12) := box27719_9_gram28_rightRows.map Grid.ofRows
private theorem box27719_9_gram28_right_eq : splitChild? row27719Orientation.signs box27719_9_gram27_left 0 0 1 6 (95483291233234) true = box27719_9_gram28_right := by decide +kernel

private def box27719_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram28_left.bind (run row27719Orientation.signs 32 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a47242a7a2b5a274a47242b1526121b042a7a2b5b261526121b0a490a953ba61b261b490a386a186a983a65386b1b061a051a386a186b165a16586b1506121606310))).map Grid.toRows)
private def box27719_9_gram29_run0 : Option (Grid 12) := box27719_9_gram29_run0Rows.map Grid.ofRows
private theorem box27719_9_gram29_run0_eq : (box27719_9_gram28_left.bind (run row27719Orientation.signs 32 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a47242a7a2b5a274a47242b1526121b042a7a2b5b261526121b0a490a953ba61b261b490a386a186a983a65386b1b061a051a386a186b165a16586b1506121606310)) = box27719_9_gram29_run0 := by decide +kernel

private def box27719_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram29_run0.bind (run row27719Orientation.signs 15 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a472))).map Grid.toRows)
private def box27719_9_gram29_run32 : Option (Grid 12) := box27719_9_gram29_run32Rows.map Grid.ofRows
private theorem box27719_9_gram29_run32_eq : (box27719_9_gram29_run0.bind (run row27719Orientation.signs 15 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a472)) = box27719_9_gram29_run32 := by decide +kernel

private theorem box27719_9_gram29_run : box27719_9_gram28_left.bind (run row27719Orientation.signs 47 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a47242a7a2b5a274a47242b1526121b042a7a2b5b261526121b0a490a953ba61b261b490a386a186a983a65386b1b061a051a386a186b165a16586b1506121606310) = box27719_9_gram29_run32 :=
  run_from_eq row27719Orientation.signs 32 15 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a47242a7a2b5a274a47242b1526121b042a7a2b5b261526121b0a490a953ba61b261b490a386a186a983a65386b1b061a051a386a186b165a16586b1506121606310 box27719_9_gram29_run0_eq (box27719_9_gram29_run32_eq)

private def box27719_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram29_run32 0 0 0 6 (172951335580479) false).map Grid.toRows)
private def box27719_9_gram29_left : Option (Grid 12) := box27719_9_gram29_leftRows.map Grid.ofRows
private theorem box27719_9_gram29_left_eq : splitChild? row27719Orientation.signs box27719_9_gram29_run32 0 0 0 6 (172951335580479) false = box27719_9_gram29_left := by decide +kernel

private def box27719_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram29_run32 0 0 0 6 (172951335580479) true).map Grid.toRows)
private def box27719_9_gram29_right : Option (Grid 12) := box27719_9_gram29_rightRows.map Grid.ofRows
private theorem box27719_9_gram29_right_eq : splitChild? row27719Orientation.signs box27719_9_gram29_run32 0 0 0 6 (172951335580479) true = box27719_9_gram29_right := by decide +kernel

private def box27719_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram29_left.bind (run row27719Orientation.signs 14 0xb241b49042a7a2b5ba655263a653b2615261b061a4902160a9406310))).map Grid.toRows)
private def box27719_9_gram30_run0 : Option (Grid 12) := box27719_9_gram30_run0Rows.map Grid.ofRows
private theorem box27719_9_gram30_run0_eq : (box27719_9_gram29_left.bind (run row27719Orientation.signs 14 0xb241b49042a7a2b5ba655263a653b2615261b061a4902160a9406310)) = box27719_9_gram30_run0 := by decide +kernel

private theorem box27719_9_gram30_run : box27719_9_gram29_left.bind (run row27719Orientation.signs 14 0xb241b49042a7a2b5ba655263a653b2615261b061a4902160a9406310) = box27719_9_gram30_run0 :=
  box27719_9_gram30_run0_eq

def box27719_9_gram30 : Tree 12 := .close 14 0xb241b49042a7a2b5ba655263a653b2615261b061a4902160a9406310
private theorem box27719_9_gram30_checked : box27719_9_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram30_run (by decide +kernel)

private def box27719_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram29_right.bind (run row27719Orientation.signs 16 0xb42121b0b490b240b42042a7a2b5ba65a65340b15261b061a4902160a9406310))).map Grid.toRows)
private def box27719_9_gram31_run0 : Option (Grid 12) := box27719_9_gram31_run0Rows.map Grid.ofRows
private theorem box27719_9_gram31_run0_eq : (box27719_9_gram29_right.bind (run row27719Orientation.signs 16 0xb42121b0b490b240b42042a7a2b5ba65a65340b15261b061a4902160a9406310)) = box27719_9_gram31_run0 := by decide +kernel

private theorem box27719_9_gram31_run : box27719_9_gram29_right.bind (run row27719Orientation.signs 16 0xb42121b0b490b240b42042a7a2b5ba65a65340b15261b061a4902160a9406310) = box27719_9_gram31_run0 :=
  box27719_9_gram31_run0_eq

def box27719_9_gram31 : Tree 12 := .close 16 0xb42121b0b490b240b42042a7a2b5ba65a65340b15261b061a4902160a9406310
private theorem box27719_9_gram31_checked : box27719_9_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram31_run (by decide +kernel)

def box27719_9_gram29 : Tree 12 := .split 47 0xa47242a7a274a472a490a94042a7a274a472a490a940a274a472a274a47242a7a2b5a274a47242b1526121b042a7a2b5b261526121b0a490a953ba61b261b490a386a186a983a65386b1b061a051a386a186b165a16586b1506121606310 0 6 (172951335580479) box27719_9_gram30 box27719_9_gram31
private theorem box27719_9_gram29_checked : box27719_9_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram29_run box27719_9_gram29_left_eq box27719_9_gram29_right_eq box27719_9_gram30_checked box27719_9_gram31_checked

private def box27719_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram28_right.bind (run row27719Orientation.signs 28 0x431043b9406264b143b1b42142a7a486a263a65384b164b142b1b321b490b31084b9a38686b1b261b0616451b4903210b165b06121606310))).map Grid.toRows)
private def box27719_9_gram32_run0 : Option (Grid 12) := box27719_9_gram32_run0Rows.map Grid.ofRows
private theorem box27719_9_gram32_run0_eq : (box27719_9_gram28_right.bind (run row27719Orientation.signs 28 0x431043b9406264b143b1b42142a7a486a263a65384b164b142b1b321b490b31084b9a38686b1b261b0616451b4903210b165b06121606310)) = box27719_9_gram32_run0 := by decide +kernel

private theorem box27719_9_gram32_run : box27719_9_gram28_right.bind (run row27719Orientation.signs 28 0x431043b9406264b143b1b42142a7a486a263a65384b164b142b1b321b490b31084b9a38686b1b261b0616451b4903210b165b06121606310) = box27719_9_gram32_run0 :=
  box27719_9_gram32_run0_eq

def box27719_9_gram32 : Tree 12 := .close 28 0x431043b9406264b143b1b42142a7a486a263a65384b164b142b1b321b490b31084b9a38686b1b261b0616451b4903210b165b06121606310
private theorem box27719_9_gram32_checked : box27719_9_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram32_run (by decide +kernel)

def box27719_9_gram28 : Tree 12 := .split 0 0x0 1 6 (95483291233234) box27719_9_gram29 box27719_9_gram32
private theorem box27719_9_gram28_checked : box27719_9_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram28_run box27719_9_gram28_left_eq box27719_9_gram28_right_eq box27719_9_gram29_checked box27719_9_gram32_checked

private theorem box27719_9_gram33_run : box27719_9_gram27_right.bind (run row27719Orientation.signs 0 0x0) = box27719_9_gram27_right :=
  run_from_zero row27719Orientation.signs 0 box27719_9_gram27_right

private def box27719_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram27_right 0 0 1 6 (95483291233234) false).map Grid.toRows)
private def box27719_9_gram33_left : Option (Grid 12) := box27719_9_gram33_leftRows.map Grid.ofRows
private theorem box27719_9_gram33_left_eq : splitChild? row27719Orientation.signs box27719_9_gram27_right 0 0 1 6 (95483291233234) false = box27719_9_gram33_left := by decide +kernel

private def box27719_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram27_right 0 0 1 6 (95483291233234) true).map Grid.toRows)
private def box27719_9_gram33_right : Option (Grid 12) := box27719_9_gram33_rightRows.map Grid.ofRows
private theorem box27719_9_gram33_right_eq : splitChild? row27719Orientation.signs box27719_9_gram27_right 0 0 1 6 (95483291233234) true = box27719_9_gram33_right := by decide +kernel

private def box27719_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram33_left.bind (run row27719Orientation.signs 14 0x321084b9b490b49343b1b32121b03210b06121b0b165b261b0612160))).map Grid.toRows)
private def box27719_9_gram34_run0 : Option (Grid 12) := box27719_9_gram34_run0Rows.map Grid.ofRows
private theorem box27719_9_gram34_run0_eq : (box27719_9_gram33_left.bind (run row27719Orientation.signs 14 0x321084b9b490b49343b1b32121b03210b06121b0b165b261b0612160)) = box27719_9_gram34_run0 := by decide +kernel

private theorem box27719_9_gram34_run : box27719_9_gram33_left.bind (run row27719Orientation.signs 14 0x321084b9b490b49343b1b32121b03210b06121b0b165b261b0612160) = box27719_9_gram34_run0 :=
  box27719_9_gram34_run0_eq

private def box27719_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram34_run0 0 0 0 6 (195971939998720) false).map Grid.toRows)
private def box27719_9_gram34_left : Option (Grid 12) := box27719_9_gram34_leftRows.map Grid.ofRows
private theorem box27719_9_gram34_left_eq : splitChild? row27719Orientation.signs box27719_9_gram34_run0 0 0 0 6 (195971939998720) false = box27719_9_gram34_left := by decide +kernel

private def box27719_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_9_gram34_run0 0 0 0 6 (195971939998720) true).map Grid.toRows)
private def box27719_9_gram34_right : Option (Grid 12) := box27719_9_gram34_rightRows.map Grid.ofRows
private theorem box27719_9_gram34_right_eq : splitChild? row27719Orientation.signs box27719_9_gram34_run0 0 0 0 6 (195971939998720) true = box27719_9_gram34_right := by decide +kernel

private def box27719_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram34_left.bind (run row27719Orientation.signs 16 0x42a7a486a26386b184b164b142b1b26121b0b490a38681633261b06164316310))).map Grid.toRows)
private def box27719_9_gram35_run0 : Option (Grid 12) := box27719_9_gram35_run0Rows.map Grid.ofRows
private theorem box27719_9_gram35_run0_eq : (box27719_9_gram34_left.bind (run row27719Orientation.signs 16 0x42a7a486a26386b184b164b142b1b26121b0b490a38681633261b06164316310)) = box27719_9_gram35_run0 := by decide +kernel

private theorem box27719_9_gram35_run : box27719_9_gram34_left.bind (run row27719Orientation.signs 16 0x42a7a486a26386b184b164b142b1b26121b0b490a38681633261b06164316310) = box27719_9_gram35_run0 :=
  box27719_9_gram35_run0_eq

def box27719_9_gram35 : Tree 12 := .close 16 0x42a7a486a26386b184b164b142b1b26121b0b490a38681633261b06164316310
private theorem box27719_9_gram35_checked : box27719_9_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box27719_9_gram35_run (by decide +kernel)

private def box27719_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram34_right.bind (run row27719Orientation.signs 16 0x42a7a486a26386b184b164b142b121b0b490a386b1658163b061643161206310))).map Grid.toRows)
private def box27719_9_gram36_run0 : Option (Grid 12) := box27719_9_gram36_run0Rows.map Grid.ofRows
private theorem box27719_9_gram36_run0_eq : (box27719_9_gram34_right.bind (run row27719Orientation.signs 16 0x42a7a486a26386b184b164b142b121b0b490a386b1658163b061643161206310)) = box27719_9_gram36_run0 := by decide +kernel

private theorem box27719_9_gram36_run : box27719_9_gram34_right.bind (run row27719Orientation.signs 16 0x42a7a486a26386b184b164b142b121b0b490a386b1658163b061643161206310) = box27719_9_gram36_run0 :=
  box27719_9_gram36_run0_eq

def box27719_9_gram36 : Tree 12 := .close 16 0x42a7a486a26386b184b164b142b121b0b490a386b1658163b061643161206310
private theorem box27719_9_gram36_checked : box27719_9_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram36_run (by decide +kernel)

def box27719_9_gram34 : Tree 12 := .split 14 0x321084b9b490b49343b1b32121b03210b06121b0b165b261b0612160 0 6 (195971939998720) box27719_9_gram35 box27719_9_gram36
private theorem box27719_9_gram34_checked : box27719_9_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram34_run box27719_9_gram34_left_eq box27719_9_gram34_right_eq box27719_9_gram35_checked box27719_9_gram36_checked

private def box27719_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram33_right.bind (run row27719Orientation.signs 32 0xb431b421b321432121b0b24043b942a7a486b09440b284b164b1b42121b042a7a486a26384b1b261321084b964b142b1648121b0b490b410a386849398b186b184b143b1b261b06191b5b365b16521606310))).map Grid.toRows)
private def box27719_9_gram37_run0 : Option (Grid 12) := box27719_9_gram37_run0Rows.map Grid.ofRows
private theorem box27719_9_gram37_run0_eq : (box27719_9_gram33_right.bind (run row27719Orientation.signs 32 0xb431b421b321432121b0b24043b942a7a486b09440b284b164b1b42121b042a7a486a26384b1b261321084b964b142b1648121b0b490b410a386849398b186b184b143b1b261b06191b5b365b16521606310)) = box27719_9_gram37_run0 := by decide +kernel

private def box27719_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_9_gram37_run0.bind (run row27719Orientation.signs 9 0xb431b421b321432121b0b24043b942a7a486))).map Grid.toRows)
private def box27719_9_gram37_run32 : Option (Grid 12) := box27719_9_gram37_run32Rows.map Grid.ofRows
private theorem box27719_9_gram37_run32_eq : (box27719_9_gram37_run0.bind (run row27719Orientation.signs 9 0xb431b421b321432121b0b24043b942a7a486)) = box27719_9_gram37_run32 := by decide +kernel

private theorem box27719_9_gram37_run : box27719_9_gram33_right.bind (run row27719Orientation.signs 41 0xb431b421b321432121b0b24043b942a7a486b09440b284b164b1b42121b042a7a486a26384b1b261321084b964b142b1648121b0b490b410a386849398b186b184b143b1b261b06191b5b365b16521606310) = box27719_9_gram37_run32 :=
  run_from_eq row27719Orientation.signs 32 9 0xb431b421b321432121b0b24043b942a7a486b09440b284b164b1b42121b042a7a486a26384b1b261321084b964b142b1648121b0b490b410a386849398b186b184b143b1b261b06191b5b365b16521606310 box27719_9_gram37_run0_eq (box27719_9_gram37_run32_eq)

def box27719_9_gram37 : Tree 12 := .close 41 0xb431b421b321432121b0b24043b942a7a486b09440b284b164b1b42121b042a7a486a26384b1b261321084b964b142b1648121b0b490b410a386849398b186b184b143b1b261b06191b5b365b16521606310
private theorem box27719_9_gram37_checked : box27719_9_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27719_9_gram37_run (by decide +kernel)

def box27719_9_gram33 : Tree 12 := .split 0 0x0 1 6 (95483291233234) box27719_9_gram34 box27719_9_gram37
private theorem box27719_9_gram33_checked : box27719_9_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram33_run box27719_9_gram33_left_eq box27719_9_gram33_right_eq box27719_9_gram34_checked box27719_9_gram37_checked

def box27719_9_gram27 : Tree 12 := .split 5 0x645154b1b165b0655061 0 6 (184461637789600) box27719_9_gram28 box27719_9_gram33
private theorem box27719_9_gram27_checked : box27719_9_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram27_run box27719_9_gram27_left_eq box27719_9_gram27_right_eq box27719_9_gram28_checked box27719_9_gram33_checked

def box27719_9_gram21 : Tree 12 := .split 0 0x0 1 6 (73438013386500) box27719_9_gram22 box27719_9_gram27
private theorem box27719_9_gram21_checked : box27719_9_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_9_gram21_run box27719_9_gram21_left_eq box27719_9_gram21_right_eq box27719_9_gram22_checked box27719_9_gram27_checked

def box27719_9_gram9 : Tree 12 := .split 0 0x0 0 6 (161441033371359) box27719_9_gram10 box27719_9_gram21
theorem box27719_9_gram9_checked : box27719_9_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_9_gram9_run box27719_9_gram9_left_eq box27719_9_gram9_right_eq box27719_9_gram10_checked box27719_9_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
