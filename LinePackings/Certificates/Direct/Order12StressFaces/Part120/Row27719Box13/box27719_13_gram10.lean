module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13.Bounds

/-! # Gram checks for row 27719 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_13_gram10_run : box27719_13_gram9_left.bind (run row27719Orientation.signs 0 0x0) = box27719_13_gram9_left :=
  run_from_zero row27719Orientation.signs 0 box27719_13_gram9_left

private def box27719_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram9_left 0 0 1 6 (76002818065444) false).map Grid.toRows)
private def box27719_13_gram10_left : Option (Grid 12) := box27719_13_gram10_leftRows.map Grid.ofRows
private theorem box27719_13_gram10_left_eq : splitChild? row27719Orientation.signs box27719_13_gram9_left 0 0 1 6 (76002818065444) false = box27719_13_gram10_left := by decide +kernel

private def box27719_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram9_left 0 0 1 6 (76002818065444) true).map Grid.toRows)
private def box27719_13_gram10_right : Option (Grid 12) := box27719_13_gram10_rightRows.map Grid.ofRows
private theorem box27719_13_gram10_right_eq : splitChild? row27719Orientation.signs box27719_13_gram9_left 0 0 1 6 (76002818065444) true = box27719_13_gram10_right := by decide +kernel

private def box27719_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram10_left.bind (run row27719Orientation.signs 7 0xb1a5a983a386a186a165ba616310))).map Grid.toRows)
private def box27719_13_gram11_run0 : Option (Grid 12) := box27719_13_gram11_run0Rows.map Grid.ofRows
private theorem box27719_13_gram11_run0_eq : (box27719_13_gram10_left.bind (run row27719Orientation.signs 7 0xb1a5a983a386a186a165ba616310)) = box27719_13_gram11_run0 := by decide +kernel

private theorem box27719_13_gram11_run : box27719_13_gram10_left.bind (run row27719Orientation.signs 7 0xb1a5a983a386a186a165ba616310) = box27719_13_gram11_run0 :=
  box27719_13_gram11_run0_eq

private def box27719_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram11_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27719_13_gram11_left : Option (Grid 12) := box27719_13_gram11_leftRows.map Grid.ofRows
private theorem box27719_13_gram11_left_eq : splitChild? row27719Orientation.signs box27719_13_gram11_run0 0 0 0 6 (140980850685605) false = box27719_13_gram11_left := by decide +kernel

private def box27719_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram11_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27719_13_gram11_right : Option (Grid 12) := box27719_13_gram11_rightRows.map Grid.ofRows
private theorem box27719_13_gram11_right_eq : splitChild? row27719Orientation.signs box27719_13_gram11_run0 0 0 0 6 (140980850685605) true = box27719_13_gram11_right := by decide +kernel

private def box27719_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram11_left.bind (run row27719Orientation.signs 15 0x106363b9b365613063b9b36563b9b36563b9b3a8ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_13_gram12_run0 : Option (Grid 12) := box27719_13_gram12_run0Rows.map Grid.ofRows
private theorem box27719_13_gram12_run0_eq : (box27719_13_gram11_left.bind (run row27719Orientation.signs 15 0x106363b9b365613063b9b36563b9b36563b9b3a8ba65b36596a3a6536310)) = box27719_13_gram12_run0 := by decide +kernel

private theorem box27719_13_gram12_run : box27719_13_gram11_left.bind (run row27719Orientation.signs 15 0x106363b9b365613063b9b36563b9b36563b9b3a8ba65b36596a3a6536310) = box27719_13_gram12_run0 :=
  box27719_13_gram12_run0_eq

def box27719_13_gram12 : Tree 12 := .close 15 0x106363b9b365613063b9b36563b9b36563b9b3a8ba65b36596a3a6536310
private theorem box27719_13_gram12_checked : box27719_13_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram12_run (by decide +kernel)

private def box27719_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram11_right.bind (run row27719Orientation.signs 4 0x52b6a653b2612160))).map Grid.toRows)
private def box27719_13_gram13_run0 : Option (Grid 12) := box27719_13_gram13_run0Rows.map Grid.ofRows
private theorem box27719_13_gram13_run0_eq : (box27719_13_gram11_right.bind (run row27719Orientation.signs 4 0x52b6a653b2612160)) = box27719_13_gram13_run0 := by decide +kernel

private theorem box27719_13_gram13_run : box27719_13_gram11_right.bind (run row27719Orientation.signs 4 0x52b6a653b2612160) = box27719_13_gram13_run0 :=
  box27719_13_gram13_run0_eq

private def box27719_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram13_run0 0 0 1 6 (53843290103756) false).map Grid.toRows)
private def box27719_13_gram13_left : Option (Grid 12) := box27719_13_gram13_leftRows.map Grid.ofRows
private theorem box27719_13_gram13_left_eq : splitChild? row27719Orientation.signs box27719_13_gram13_run0 0 0 1 6 (53843290103756) false = box27719_13_gram13_left := by decide +kernel

private def box27719_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram13_run0 0 0 1 6 (53843290103756) true).map Grid.toRows)
private def box27719_13_gram13_right : Option (Grid 12) := box27719_13_gram13_rightRows.map Grid.ofRows
private theorem box27719_13_gram13_right_eq : splitChild? row27719Orientation.signs box27719_13_gram13_run0 0 0 1 6 (53843290103756) true = box27719_13_gram13_right := by decide +kernel

private def box27719_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram13_left.bind (run row27719Orientation.signs 32 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081b261a261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b2615261b061a051531052b681a6b165a1652165a653b162b261506121606310))).map Grid.toRows)
private def box27719_13_gram14_run0 : Option (Grid 12) := box27719_13_gram14_run0Rows.map Grid.ofRows
private theorem box27719_13_gram14_run0_eq : (box27719_13_gram13_left.bind (run row27719Orientation.signs 32 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081b261a261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b2615261b061a051531052b681a6b165a1652165a653b162b261506121606310)) = box27719_13_gram14_run0 := by decide +kernel

private def box27719_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram14_run0.bind (run row27719Orientation.signs 32 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081))).map Grid.toRows)
private def box27719_13_gram14_run32 : Option (Grid 12) := box27719_13_gram14_run32Rows.map Grid.ofRows
private theorem box27719_13_gram14_run32_eq : (box27719_13_gram14_run0.bind (run row27719Orientation.signs 32 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081)) = box27719_13_gram14_run32 := by decide +kernel

private def box27719_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram14_run32.bind (run row27719Orientation.signs 12 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0))).map Grid.toRows)
private def box27719_13_gram14_run64 : Option (Grid 12) := box27719_13_gram14_run64Rows.map Grid.ofRows
private theorem box27719_13_gram14_run64_eq : (box27719_13_gram14_run32.bind (run row27719Orientation.signs 12 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0)) = box27719_13_gram14_run64 := by decide +kernel

private theorem box27719_13_gram14_run : box27719_13_gram13_left.bind (run row27719Orientation.signs 76 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081b261a261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b2615261b061a051531052b681a6b165a1652165a653b162b261506121606310) = box27719_13_gram14_run64 :=
  run_from_eq row27719Orientation.signs 32 44 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081b261a261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b2615261b061a051531052b681a6b165a1652165a653b162b261506121606310 box27719_13_gram14_run0_eq (run_from_eq row27719Orientation.signs 32 12 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081 box27719_13_gram14_run32_eq (box27719_13_gram14_run64_eq))

def box27719_13_gram14 : Tree 12 := .close 76 0xb09490a3a08340b2b06280b1b081b261b421a9b042b021b0b490a940a3b8b3a842a781a6a2b5a08340b2a472b162b06286b180b1b081b261a4b042b021b0b490b31042a752b681a6a2b580a3a083b162b06286b180b1b081b261a261a051a4b0b49052b681a6a186ba65216580a3a653b162b06286b1a361b2615261b061a051531052b681a6b165a1652165a653b162b261506121606310
private theorem box27719_13_gram14_checked : box27719_13_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram14_run (by decide +kernel)

private def box27719_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram13_right.bind (run row27719Orientation.signs 19 0x63b9b36196a3a051a9b0b3a8a386ba65b165a083a653b062b261b061a0618061506121606310))).map Grid.toRows)
private def box27719_13_gram15_run0 : Option (Grid 12) := box27719_13_gram15_run0Rows.map Grid.ofRows
private theorem box27719_13_gram15_run0_eq : (box27719_13_gram13_right.bind (run row27719Orientation.signs 19 0x63b9b36196a3a051a9b0b3a8a386ba65b165a083a653b062b261b061a0618061506121606310)) = box27719_13_gram15_run0 := by decide +kernel

private theorem box27719_13_gram15_run : box27719_13_gram13_right.bind (run row27719Orientation.signs 19 0x63b9b36196a3a051a9b0b3a8a386ba65b165a083a653b062b261b061a0618061506121606310) = box27719_13_gram15_run0 :=
  box27719_13_gram15_run0_eq

private def box27719_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram15_run0 0 0 0 6 (152310706543933) false).map Grid.toRows)
private def box27719_13_gram15_left : Option (Grid 12) := box27719_13_gram15_leftRows.map Grid.ofRows
private theorem box27719_13_gram15_left_eq : splitChild? row27719Orientation.signs box27719_13_gram15_run0 0 0 0 6 (152310706543933) false = box27719_13_gram15_left := by decide +kernel

private def box27719_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram15_run0 0 0 0 6 (152310706543933) true).map Grid.toRows)
private def box27719_13_gram15_right : Option (Grid 12) := box27719_13_gram15_rightRows.map Grid.ofRows
private theorem box27719_13_gram15_right_eq : splitChild? row27719Orientation.signs box27719_13_gram15_run0 0 0 0 6 (152310706543933) true = box27719_13_gram15_right := by decide +kernel

private def box27719_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram15_left.bind (run row27719Orientation.signs 32 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0b49063b943b9a3b8b3a842a753b6a2b598b380a3b083816386b1b361a4b0b49063b9a3b8b3a852b6a386ba6580a3a083a653b361b2615261b061806121606310))).map Grid.toRows)
private def box27719_13_gram16_run0 : Option (Grid 12) := box27719_13_gram16_run0Rows.map Grid.ofRows
private theorem box27719_13_gram16_run0_eq : (box27719_13_gram15_left.bind (run row27719Orientation.signs 32 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0b49063b943b9a3b8b3a842a753b6a2b598b380a3b083816386b1b361a4b0b49063b9a3b8b3a852b6a386ba6580a3a083a653b361b2615261b061806121606310)) = box27719_13_gram16_run0 := by decide +kernel

private def box27719_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram16_run0.bind (run row27719Orientation.signs 20 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0))).map Grid.toRows)
private def box27719_13_gram16_run32 : Option (Grid 12) := box27719_13_gram16_run32Rows.map Grid.ofRows
private theorem box27719_13_gram16_run32_eq : (box27719_13_gram16_run0.bind (run row27719Orientation.signs 20 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0)) = box27719_13_gram16_run32 := by decide +kernel

private theorem box27719_13_gram16_run : box27719_13_gram15_left.bind (run row27719Orientation.signs 52 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0b49063b943b9a3b8b3a842a753b6a2b598b380a3b083816386b1b361a4b0b49063b9a3b8b3a852b6a386ba6580a3a083a653b361b2615261b061806121606310) = box27719_13_gram16_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0b49063b943b9a3b8b3a842a753b6a2b598b380a3b083816386b1b361a4b0b49063b9a3b8b3a852b6a386ba6580a3a083a653b361b2615261b061806121606310 box27719_13_gram16_run0_eq (box27719_13_gram16_run32_eq)

def box27719_13_gram16 : Tree 12 := .close 52 0x42a7a263a4b042b032b0b49063b9a3b8b3a8ba65b0839083a65340b2b36132618061403143b042b0b49063b943b9a3b8b3a842a753b6a2b598b380a3b083816386b1b361a4b0b49063b9a3b8b3a852b6a386ba6580a3a083a653b361b2615261b061806121606310
private theorem box27719_13_gram16_checked : box27719_13_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram16_run (by decide +kernel)

private def box27719_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram15_right.bind (run row27719Orientation.signs 26 0x816363b942a7a186a490a083a9538061a3b8a2b5816386b1a051b3213210b3a852b6ba658163a653b2615261b061506121606310))).map Grid.toRows)
private def box27719_13_gram17_run0 : Option (Grid 12) := box27719_13_gram17_run0Rows.map Grid.ofRows
private theorem box27719_13_gram17_run0_eq : (box27719_13_gram15_right.bind (run row27719Orientation.signs 26 0x816363b942a7a186a490a083a9538061a3b8a2b5816386b1a051b3213210b3a852b6ba658163a653b2615261b061506121606310)) = box27719_13_gram17_run0 := by decide +kernel

private theorem box27719_13_gram17_run : box27719_13_gram15_right.bind (run row27719Orientation.signs 26 0x816363b942a7a186a490a083a9538061a3b8a2b5816386b1a051b3213210b3a852b6ba658163a653b2615261b061506121606310) = box27719_13_gram17_run0 :=
  box27719_13_gram17_run0_eq

private def box27719_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram17_run0 0 0 1 6 (64923054084600) false).map Grid.toRows)
private def box27719_13_gram17_left : Option (Grid 12) := box27719_13_gram17_leftRows.map Grid.ofRows
private theorem box27719_13_gram17_left_eq : splitChild? row27719Orientation.signs box27719_13_gram17_run0 0 0 1 6 (64923054084600) false = box27719_13_gram17_left := by decide +kernel

private def box27719_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram17_run0 0 0 1 6 (64923054084600) true).map Grid.toRows)
private def box27719_13_gram17_right : Option (Grid 12) := box27719_13_gram17_rightRows.map Grid.ofRows
private theorem box27719_13_gram17_right_eq : splitChild? row27719Orientation.signs box27719_13_gram17_run0 0 0 1 6 (64923054084600) true = box27719_13_gram17_right := by decide +kernel

private def box27719_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram17_left.bind (run row27719Orientation.signs 32 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261b0618061a4b0b490a940531063b9a3b8b3a842a752b6a2b5ba65b165a065a0838163a65340b2a47286b142b1b3615361b261a261b06180615061b49021606310))).map Grid.toRows)
private def box27719_13_gram18_run0 : Option (Grid 12) := box27719_13_gram18_run0Rows.map Grid.ofRows
private theorem box27719_13_gram18_run0_eq : (box27719_13_gram17_left.bind (run row27719Orientation.signs 32 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261b0618061a4b0b490a940531063b9a3b8b3a842a752b6a2b5ba65b165a065a0838163a65340b2a47286b142b1b3615361b261a261b06180615061b49021606310)) = box27719_13_gram18_run0 := by decide +kernel

private def box27719_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram18_run0.bind (run row27719Orientation.signs 20 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261))).map Grid.toRows)
private def box27719_13_gram18_run32 : Option (Grid 12) := box27719_13_gram18_run32Rows.map Grid.ofRows
private theorem box27719_13_gram18_run32_eq : (box27719_13_gram18_run0.bind (run row27719Orientation.signs 20 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261)) = box27719_13_gram18_run32 := by decide +kernel

private theorem box27719_13_gram18_run : box27719_13_gram17_left.bind (run row27719Orientation.signs 52 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261b0618061a4b0b490a940531063b9a3b8b3a842a752b6a2b5ba65b165a065a0838163a65340b2a47286b142b1b3615361b261a261b06180615061b49021606310) = box27719_13_gram18_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261b0618061a4b0b490a940531063b9a3b8b3a842a752b6a2b5ba65b165a065a0838163a65340b2a47286b142b1b3615361b261a261b06180615061b49021606310 box27719_13_gram18_run0_eq (box27719_13_gram18_run32_eq)

def box27719_13_gram18 : Tree 12 := .close 52 0xb04242b1b2414031b42121b0b490431043b942a7a2b5ba6590a3a083a65343b240b2b361b2615261b0618061a4b0b490a940531063b9a3b8b3a842a752b6a2b5ba65b165a065a0838163a65340b2a47286b142b1b3615361b261a261b06180615061b49021606310
private theorem box27719_13_gram18_checked : box27719_13_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram18_run (by decide +kernel)

private def box27719_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram17_right.bind (run row27719Orientation.signs 27 0xb42042a7a2b540b2b261b061403142b0b490a49043b9b165a083a95343b240b2b3615361b26152613261b061806142b0b49021606310))).map Grid.toRows)
private def box27719_13_gram19_run0 : Option (Grid 12) := box27719_13_gram19_run0Rows.map Grid.ofRows
private theorem box27719_13_gram19_run0_eq : (box27719_13_gram17_right.bind (run row27719Orientation.signs 27 0xb42042a7a2b540b2b261b061403142b0b490a49043b9b165a083a95343b240b2b3615361b26152613261b061806142b0b49021606310)) = box27719_13_gram19_run0 := by decide +kernel

private theorem box27719_13_gram19_run : box27719_13_gram17_right.bind (run row27719Orientation.signs 27 0xb42042a7a2b540b2b261b061403142b0b490a49043b9b165a083a95343b240b2b3615361b26152613261b061806142b0b49021606310) = box27719_13_gram19_run0 :=
  box27719_13_gram19_run0_eq

def box27719_13_gram19 : Tree 12 := .close 27 0xb42042a7a2b540b2b261b061403142b0b490a49043b9b165a083a95343b240b2b3615361b26152613261b061806142b0b49021606310
private theorem box27719_13_gram19_checked : box27719_13_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram19_run (by decide +kernel)

def box27719_13_gram17 : Tree 12 := .split 26 0x816363b942a7a186a490a083a9538061a3b8a2b5816386b1a051b3213210b3a852b6ba658163a653b2615261b061506121606310 1 6 (64923054084600) box27719_13_gram18 box27719_13_gram19
private theorem box27719_13_gram17_checked : box27719_13_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram17_run box27719_13_gram17_left_eq box27719_13_gram17_right_eq box27719_13_gram18_checked box27719_13_gram19_checked

def box27719_13_gram15 : Tree 12 := .split 19 0x63b9b36196a3a051a9b0b3a8a386ba65b165a083a653b062b261b061a0618061506121606310 0 6 (152310706543933) box27719_13_gram16 box27719_13_gram17
private theorem box27719_13_gram15_checked : box27719_13_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram15_run box27719_13_gram15_left_eq box27719_13_gram15_right_eq box27719_13_gram16_checked box27719_13_gram17_checked

def box27719_13_gram13 : Tree 12 := .split 4 0x52b6a653b2612160 1 6 (53843290103756) box27719_13_gram14 box27719_13_gram15
private theorem box27719_13_gram13_checked : box27719_13_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram13_run box27719_13_gram13_left_eq box27719_13_gram13_right_eq box27719_13_gram14_checked box27719_13_gram15_checked

def box27719_13_gram11 : Tree 12 := .split 7 0xb1a5a983a386a186a165ba616310 0 6 (140980850685605) box27719_13_gram12 box27719_13_gram13
private theorem box27719_13_gram11_checked : box27719_13_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram11_run box27719_13_gram11_left_eq box27719_13_gram11_right_eq box27719_13_gram12_checked box27719_13_gram13_checked

private def box27719_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram10_right.bind (run row27719Orientation.signs 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310))).map Grid.toRows)
private def box27719_13_gram20_run0 : Option (Grid 12) := box27719_13_gram20_run0Rows.map Grid.ofRows
private theorem box27719_13_gram20_run0_eq : (box27719_13_gram10_right.bind (run row27719Orientation.signs 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310)) = box27719_13_gram20_run0 := by decide +kernel

private theorem box27719_13_gram20_run : box27719_13_gram10_right.bind (run row27719Orientation.signs 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310) = box27719_13_gram20_run0 :=
  box27719_13_gram20_run0_eq

private def box27719_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram20_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27719_13_gram20_left : Option (Grid 12) := box27719_13_gram20_leftRows.map Grid.ofRows
private theorem box27719_13_gram20_left_eq : splitChild? row27719Orientation.signs box27719_13_gram20_run0 0 0 0 6 (140980850685605) false = box27719_13_gram20_left := by decide +kernel

private def box27719_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram20_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27719_13_gram20_right : Option (Grid 12) := box27719_13_gram20_rightRows.map Grid.ofRows
private theorem box27719_13_gram20_right_eq : splitChild? row27719Orientation.signs box27719_13_gram20_run0 0 0 0 6 (140980850685605) true = box27719_13_gram20_right := by decide +kernel

private def box27719_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram20_left.bind (run row27719Orientation.signs 11 0x63b9b36563b9b36563b9b3a8ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_13_gram21_run0 : Option (Grid 12) := box27719_13_gram21_run0Rows.map Grid.ofRows
private theorem box27719_13_gram21_run0_eq : (box27719_13_gram20_left.bind (run row27719Orientation.signs 11 0x63b9b36563b9b36563b9b3a8ba65b36596a3a6536310)) = box27719_13_gram21_run0 := by decide +kernel

private theorem box27719_13_gram21_run : box27719_13_gram20_left.bind (run row27719Orientation.signs 11 0x63b9b36563b9b36563b9b3a8ba65b36596a3a6536310) = box27719_13_gram21_run0 :=
  box27719_13_gram21_run0_eq

private def box27719_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram21_run0 0 0 1 6 (98162346027132) false).map Grid.toRows)
private def box27719_13_gram21_left : Option (Grid 12) := box27719_13_gram21_leftRows.map Grid.ofRows
private theorem box27719_13_gram21_left_eq : splitChild? row27719Orientation.signs box27719_13_gram21_run0 0 0 1 6 (98162346027132) false = box27719_13_gram21_left := by decide +kernel

private def box27719_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram21_run0 0 0 1 6 (98162346027132) true).map Grid.toRows)
private def box27719_13_gram21_right : Option (Grid 12) := box27719_13_gram21_rightRows.map Grid.ofRows
private theorem box27719_13_gram21_right_eq : splitChild? row27719Orientation.signs box27719_13_gram21_run0 0 0 1 6 (98162346027132) true = box27719_13_gram21_right := by decide +kernel

private def box27719_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram21_left.bind (run row27719Orientation.signs 21 0xb061b031b32132603250613063b9b3a852b6a386ba65b365b1655263a6535361b261b061506121606310))).map Grid.toRows)
private def box27719_13_gram22_run0 : Option (Grid 12) := box27719_13_gram22_run0Rows.map Grid.ofRows
private theorem box27719_13_gram22_run0_eq : (box27719_13_gram21_left.bind (run row27719Orientation.signs 21 0xb061b031b32132603250613063b9b3a852b6a386ba65b365b1655263a6535361b261b061506121606310)) = box27719_13_gram22_run0 := by decide +kernel

private theorem box27719_13_gram22_run : box27719_13_gram21_left.bind (run row27719Orientation.signs 21 0xb061b031b32132603250613063b9b3a852b6a386ba65b365b1655263a6535361b261b061506121606310) = box27719_13_gram22_run0 :=
  box27719_13_gram22_run0_eq

def box27719_13_gram22 : Tree 12 := .close 21 0xb061b031b32132603250613063b9b3a852b6a386ba65b365b1655263a6535361b261b061506121606310
private theorem box27719_13_gram22_checked : box27719_13_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram22_run (by decide +kernel)

private def box27719_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram21_right.bind (run row27719Orientation.signs 12 0xb031b310b3a8a386b083b061b310b165b065b08380615061))).map Grid.toRows)
private def box27719_13_gram23_run0 : Option (Grid 12) := box27719_13_gram23_run0Rows.map Grid.ofRows
private theorem box27719_13_gram23_run0_eq : (box27719_13_gram21_right.bind (run row27719Orientation.signs 12 0xb031b310b3a8a386b083b061b310b165b065b08380615061)) = box27719_13_gram23_run0 := by decide +kernel

private theorem box27719_13_gram23_run : box27719_13_gram21_right.bind (run row27719Orientation.signs 12 0xb031b310b3a8a386b083b061b310b165b065b08380615061) = box27719_13_gram23_run0 :=
  box27719_13_gram23_run0_eq

def box27719_13_gram23 : Tree 12 := .close 12 0xb031b310b3a8a386b083b061b310b165b065b08380615061
private theorem box27719_13_gram23_checked : box27719_13_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram23_run (by decide +kernel)

def box27719_13_gram21 : Tree 12 := .split 11 0x63b9b36563b9b36563b9b3a8ba65b36596a3a6536310 1 6 (98162346027132) box27719_13_gram22 box27719_13_gram23
private theorem box27719_13_gram21_checked : box27719_13_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram21_run box27719_13_gram21_left_eq box27719_13_gram21_right_eq box27719_13_gram22_checked box27719_13_gram23_checked

private theorem box27719_13_gram24_run : box27719_13_gram20_right.bind (run row27719Orientation.signs 0 0x0) = box27719_13_gram20_right :=
  run_from_zero row27719Orientation.signs 0 box27719_13_gram20_right

private def box27719_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram20_right 0 0 1 6 (98162346027132) false).map Grid.toRows)
private def box27719_13_gram24_left : Option (Grid 12) := box27719_13_gram24_leftRows.map Grid.ofRows
private theorem box27719_13_gram24_left_eq : splitChild? row27719Orientation.signs box27719_13_gram20_right 0 0 1 6 (98162346027132) false = box27719_13_gram24_left := by decide +kernel

private def box27719_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram20_right 0 0 1 6 (98162346027132) true).map Grid.toRows)
private def box27719_13_gram24_right : Option (Grid 12) := box27719_13_gram24_rightRows.map Grid.ofRows
private theorem box27719_13_gram24_right_eq : splitChild? row27719Orientation.signs box27719_13_gram20_right 0 0 1 6 (98162346027132) true = box27719_13_gram24_right := by decide +kernel

private def box27719_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram24_left.bind (run row27719Orientation.signs 12 0x63b996a3b31086b1b061b3a8a386ba65b165a653ba616310))).map Grid.toRows)
private def box27719_13_gram25_run0 : Option (Grid 12) := box27719_13_gram25_run0Rows.map Grid.ofRows
private theorem box27719_13_gram25_run0_eq : (box27719_13_gram24_left.bind (run row27719Orientation.signs 12 0x63b996a3b31086b1b061b3a8a386ba65b165a653ba616310)) = box27719_13_gram25_run0 := by decide +kernel

private theorem box27719_13_gram25_run : box27719_13_gram24_left.bind (run row27719Orientation.signs 12 0x63b996a3b31086b1b061b3a8a386ba65b165a653ba616310) = box27719_13_gram25_run0 :=
  box27719_13_gram25_run0_eq

private def box27719_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram25_run0 0 0 0 6 (152310706543933) false).map Grid.toRows)
private def box27719_13_gram25_left : Option (Grid 12) := box27719_13_gram25_leftRows.map Grid.ofRows
private theorem box27719_13_gram25_left_eq : splitChild? row27719Orientation.signs box27719_13_gram25_run0 0 0 0 6 (152310706543933) false = box27719_13_gram25_left := by decide +kernel

private def box27719_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram25_run0 0 0 0 6 (152310706543933) true).map Grid.toRows)
private def box27719_13_gram25_right : Option (Grid 12) := box27719_13_gram25_rightRows.map Grid.ofRows
private theorem box27719_13_gram25_right_eq : splitChild? row27719Orientation.signs box27719_13_gram25_run0 0 0 0 6 (152310706543933) true = box27719_13_gram25_right := by decide +kernel

private def box27719_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram25_left.bind (run row27719Orientation.signs 29 0xb42121b0b42042a7a463a26364b143b142b1b361b031403143b032b0b49063b943b9a3b8b3a8a386ba65a65340b1b361b2613261b06121606310))).map Grid.toRows)
private def box27719_13_gram26_run0 : Option (Grid 12) := box27719_13_gram26_run0Rows.map Grid.ofRows
private theorem box27719_13_gram26_run0_eq : (box27719_13_gram25_left.bind (run row27719Orientation.signs 29 0xb42121b0b42042a7a463a26364b143b142b1b361b031403143b032b0b49063b943b9a3b8b3a8a386ba65a65340b1b361b2613261b06121606310)) = box27719_13_gram26_run0 := by decide +kernel

private theorem box27719_13_gram26_run : box27719_13_gram25_left.bind (run row27719Orientation.signs 29 0xb42121b0b42042a7a463a26364b143b142b1b361b031403143b032b0b49063b943b9a3b8b3a8a386ba65a65340b1b361b2613261b06121606310) = box27719_13_gram26_run0 :=
  box27719_13_gram26_run0_eq

def box27719_13_gram26 : Tree 12 := .close 29 0xb42121b0b42042a7a463a26364b143b142b1b361b031403143b032b0b49063b943b9a3b8b3a8a386ba65a65340b1b361b2613261b06121606310
private theorem box27719_13_gram26_checked : box27719_13_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram26_run (by decide +kernel)

private def box27719_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram25_right.bind (run row27719Orientation.signs 15 0x84b164b1b49043b9a9b8a3b840b1b490b310b3a8ba6598b3a653b0616310))).map Grid.toRows)
private def box27719_13_gram27_run0 : Option (Grid 12) := box27719_13_gram27_run0Rows.map Grid.ofRows
private theorem box27719_13_gram27_run0_eq : (box27719_13_gram25_right.bind (run row27719Orientation.signs 15 0x84b164b1b49043b9a9b8a3b840b1b490b310b3a8ba6598b3a653b0616310)) = box27719_13_gram27_run0 := by decide +kernel

private theorem box27719_13_gram27_run : box27719_13_gram25_right.bind (run row27719Orientation.signs 15 0x84b164b1b49043b9a9b8a3b840b1b490b310b3a8ba6598b3a653b0616310) = box27719_13_gram27_run0 :=
  box27719_13_gram27_run0_eq

private def box27719_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram27_run0 0 0 1 6 (87082582046288) false).map Grid.toRows)
private def box27719_13_gram27_left : Option (Grid 12) := box27719_13_gram27_leftRows.map Grid.ofRows
private theorem box27719_13_gram27_left_eq : splitChild? row27719Orientation.signs box27719_13_gram27_run0 0 0 1 6 (87082582046288) false = box27719_13_gram27_left := by decide +kernel

private def box27719_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram27_run0 0 0 1 6 (87082582046288) true).map Grid.toRows)
private def box27719_13_gram27_right : Option (Grid 12) := box27719_13_gram27_rightRows.map Grid.ofRows
private theorem box27719_13_gram27_right_eq : splitChild? row27719Orientation.signs box27719_13_gram27_run0 0 0 1 6 (87082582046288) true = box27719_13_gram27_right := by decide +kernel

private def box27719_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram27_left.bind (run row27719Orientation.signs 31 0x10b3b04242b140b1b261b0614031b42143b021b0b490b31043b9b3a842a7a486a2b5ba65b165ba83a65386b164b142b140b1b361b2615261b06121606310))).map Grid.toRows)
private def box27719_13_gram28_run0 : Option (Grid 12) := box27719_13_gram28_run0Rows.map Grid.ofRows
private theorem box27719_13_gram28_run0_eq : (box27719_13_gram27_left.bind (run row27719Orientation.signs 31 0x10b3b04242b140b1b261b0614031b42143b021b0b490b31043b9b3a842a7a486a2b5ba65b165ba83a65386b164b142b140b1b361b2615261b06121606310)) = box27719_13_gram28_run0 := by decide +kernel

private theorem box27719_13_gram28_run : box27719_13_gram27_left.bind (run row27719Orientation.signs 31 0x10b3b04242b140b1b261b0614031b42143b021b0b490b31043b9b3a842a7a486a2b5ba65b165ba83a65386b164b142b140b1b361b2615261b06121606310) = box27719_13_gram28_run0 :=
  box27719_13_gram28_run0_eq

def box27719_13_gram28 : Tree 12 := .close 31 0x10b3b04242b140b1b261b0614031b42143b021b0b490b31043b9b3a842a7a486a2b5ba65b165ba83a65386b164b142b140b1b361b2615261b06121606310
private theorem box27719_13_gram28_checked : box27719_13_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram28_run (by decide +kernel)

private def box27719_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram27_right.bind (run row27719Orientation.signs 18 0xb421b42042a7a2b5b165a493ba835263a95342b1b36153614361b2615261b06121606310))).map Grid.toRows)
private def box27719_13_gram29_run0 : Option (Grid 12) := box27719_13_gram29_run0Rows.map Grid.ofRows
private theorem box27719_13_gram29_run0_eq : (box27719_13_gram27_right.bind (run row27719Orientation.signs 18 0xb421b42042a7a2b5b165a493ba835263a95342b1b36153614361b2615261b06121606310)) = box27719_13_gram29_run0 := by decide +kernel

private theorem box27719_13_gram29_run : box27719_13_gram27_right.bind (run row27719Orientation.signs 18 0xb421b42042a7a2b5b165a493ba835263a95342b1b36153614361b2615261b06121606310) = box27719_13_gram29_run0 :=
  box27719_13_gram29_run0_eq

def box27719_13_gram29 : Tree 12 := .close 18 0xb421b42042a7a2b5b165a493ba835263a95342b1b36153614361b2615261b06121606310
private theorem box27719_13_gram29_checked : box27719_13_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram29_run (by decide +kernel)

def box27719_13_gram27 : Tree 12 := .split 15 0x84b164b1b49043b9a9b8a3b840b1b490b310b3a8ba6598b3a653b0616310 1 6 (87082582046288) box27719_13_gram28 box27719_13_gram29
private theorem box27719_13_gram27_checked : box27719_13_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram27_run box27719_13_gram27_left_eq box27719_13_gram27_right_eq box27719_13_gram28_checked box27719_13_gram29_checked

def box27719_13_gram25 : Tree 12 := .split 12 0x63b996a3b31086b1b061b3a8a386ba65b165a653ba616310 0 6 (152310706543933) box27719_13_gram26 box27719_13_gram27
private theorem box27719_13_gram25_checked : box27719_13_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram25_run box27719_13_gram25_left_eq box27719_13_gram25_right_eq box27719_13_gram26_checked box27719_13_gram27_checked

private def box27719_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram24_right.bind (run row27719Orientation.signs 14 0x84b164b1b490a38686b1b261b0613250b16552635261506121606310))).map Grid.toRows)
private def box27719_13_gram30_run0 : Option (Grid 12) := box27719_13_gram30_run0Rows.map Grid.ofRows
private theorem box27719_13_gram30_run0_eq : (box27719_13_gram24_right.bind (run row27719Orientation.signs 14 0x84b164b1b490a38686b1b261b0613250b16552635261506121606310)) = box27719_13_gram30_run0 := by decide +kernel

private theorem box27719_13_gram30_run : box27719_13_gram24_right.bind (run row27719Orientation.signs 14 0x84b164b1b490a38686b1b261b0613250b16552635261506121606310) = box27719_13_gram30_run0 :=
  box27719_13_gram30_run0_eq

private def box27719_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram30_run0 0 0 0 6 (152310706543933) false).map Grid.toRows)
private def box27719_13_gram30_left : Option (Grid 12) := box27719_13_gram30_leftRows.map Grid.ofRows
private theorem box27719_13_gram30_left_eq : splitChild? row27719Orientation.signs box27719_13_gram30_run0 0 0 0 6 (152310706543933) false = box27719_13_gram30_left := by decide +kernel

private def box27719_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_13_gram30_run0 0 0 0 6 (152310706543933) true).map Grid.toRows)
private def box27719_13_gram30_right : Option (Grid 12) := box27719_13_gram30_rightRows.map Grid.ofRows
private theorem box27719_13_gram30_right_eq : splitChild? row27719Orientation.signs box27719_13_gram30_run0 0 0 0 6 (152310706543933) true = box27719_13_gram30_right := by decide +kernel

private def box27719_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram30_left.bind (run row27719Orientation.signs 18 0x42a7a463a26364b143b142b1b321b490321043b9a3b8b3a8ba65a653b061b32121606310))).map Grid.toRows)
private def box27719_13_gram31_run0 : Option (Grid 12) := box27719_13_gram31_run0Rows.map Grid.ofRows
private theorem box27719_13_gram31_run0_eq : (box27719_13_gram30_left.bind (run row27719Orientation.signs 18 0x42a7a463a26364b143b142b1b321b490321043b9a3b8b3a8ba65a653b061b32121606310)) = box27719_13_gram31_run0 := by decide +kernel

private theorem box27719_13_gram31_run : box27719_13_gram30_left.bind (run row27719Orientation.signs 18 0x42a7a463a26364b143b142b1b321b490321043b9a3b8b3a8ba65a653b061b32121606310) = box27719_13_gram31_run0 :=
  box27719_13_gram31_run0_eq

def box27719_13_gram31 : Tree 12 := .close 18 0x42a7a463a26364b143b142b1b321b490321043b9a3b8b3a8ba65a653b061b32121606310
private theorem box27719_13_gram31_checked : box27719_13_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27719_13_gram31_run (by decide +kernel)

private def box27719_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_13_gram30_right.bind (run row27719Orientation.signs 14 0x431043b943a6a472406264b1b421b31042a7a486a26342b121606310))).map Grid.toRows)
private def box27719_13_gram32_run0 : Option (Grid 12) := box27719_13_gram32_run0Rows.map Grid.ofRows
private theorem box27719_13_gram32_run0_eq : (box27719_13_gram30_right.bind (run row27719Orientation.signs 14 0x431043b943a6a472406264b1b421b31042a7a486a26342b121606310)) = box27719_13_gram32_run0 := by decide +kernel

private theorem box27719_13_gram32_run : box27719_13_gram30_right.bind (run row27719Orientation.signs 14 0x431043b943a6a472406264b1b421b31042a7a486a26342b121606310) = box27719_13_gram32_run0 :=
  box27719_13_gram32_run0_eq

def box27719_13_gram32 : Tree 12 := .close 14 0x431043b943a6a472406264b1b421b31042a7a486a26342b121606310
private theorem box27719_13_gram32_checked : box27719_13_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27719_13_gram32_run (by decide +kernel)

def box27719_13_gram30 : Tree 12 := .split 14 0x84b164b1b490a38686b1b261b0613250b16552635261506121606310 0 6 (152310706543933) box27719_13_gram31 box27719_13_gram32
private theorem box27719_13_gram30_checked : box27719_13_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram30_run box27719_13_gram30_left_eq box27719_13_gram30_right_eq box27719_13_gram31_checked box27719_13_gram32_checked

def box27719_13_gram24 : Tree 12 := .split 0 0x0 1 6 (98162346027132) box27719_13_gram25 box27719_13_gram30
private theorem box27719_13_gram24_checked : box27719_13_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram24_run box27719_13_gram24_left_eq box27719_13_gram24_right_eq box27719_13_gram25_checked box27719_13_gram30_checked

def box27719_13_gram20 : Tree 12 := .split 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310 0 6 (140980850685605) box27719_13_gram21 box27719_13_gram24
private theorem box27719_13_gram20_checked : box27719_13_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_13_gram20_run box27719_13_gram20_left_eq box27719_13_gram20_right_eq box27719_13_gram21_checked box27719_13_gram24_checked

def box27719_13_gram10 : Tree 12 := .split 0 0x0 1 6 (76002818065444) box27719_13_gram11 box27719_13_gram20
theorem box27719_13_gram10_checked : box27719_13_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_13_gram10_run box27719_13_gram10_left_eq box27719_13_gram10_right_eq box27719_13_gram11_checked box27719_13_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
