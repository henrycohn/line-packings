module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14.Bounds

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_14_gram10_run : box27719_14_gram9_left.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram9_left :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram9_left

private def box27719_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram9_left 0 0 1 6 (76870494558632) false).map Grid.toRows)
private def box27719_14_gram10_left : Option (Grid 12) := box27719_14_gram10_leftRows.map Grid.ofRows
private theorem box27719_14_gram10_left_eq : splitChild? row27719Orientation.signs box27719_14_gram9_left 0 0 1 6 (76870494558632) false = box27719_14_gram10_left := by decide +kernel

private def box27719_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram9_left 0 0 1 6 (76870494558632) true).map Grid.toRows)
private def box27719_14_gram10_right : Option (Grid 12) := box27719_14_gram10_rightRows.map Grid.ofRows
private theorem box27719_14_gram10_right_eq : splitChild? row27719Orientation.signs box27719_14_gram9_left 0 0 1 6 (76870494558632) true = box27719_14_gram10_right := by decide +kernel

private def box27719_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310))).map Grid.toRows)
private def box27719_14_gram11_run0 : Option (Grid 12) := box27719_14_gram11_run0Rows.map Grid.ofRows
private theorem box27719_14_gram11_run0_eq : (box27719_14_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310)) = box27719_14_gram11_run0 := by decide +kernel

private theorem box27719_14_gram11_run : box27719_14_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310) = box27719_14_gram11_run0 :=
  box27719_14_gram11_run0_eq

private def box27719_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram11_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27719_14_gram11_left : Option (Grid 12) := box27719_14_gram11_leftRows.map Grid.ofRows
private theorem box27719_14_gram11_left_eq : splitChild? row27719Orientation.signs box27719_14_gram11_run0 0 0 0 6 (141622774436082) false = box27719_14_gram11_left := by decide +kernel

private def box27719_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram11_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27719_14_gram11_right : Option (Grid 12) := box27719_14_gram11_rightRows.map Grid.ofRows
private theorem box27719_14_gram11_right_eq : splitChild? row27719Orientation.signs box27719_14_gram11_run0 0 0 0 6 (141622774436082) true = box27719_14_gram11_right := by decide +kernel

private def box27719_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram11_left.bind (run row27719Orientation.signs 32 0x106363b9b3a8ba65a653b3616130631063b9b3a853b6b1a5ba65a653613063b9a3b853b6b365a16363b9b3a8a386b36563b9b3a8a386b36563b9b3a8b3a6a386ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_14_gram12_run0 : Option (Grid 12) := box27719_14_gram12_run0Rows.map Grid.ofRows
private theorem box27719_14_gram12_run0_eq : (box27719_14_gram11_left.bind (run row27719Orientation.signs 32 0x106363b9b3a8ba65a653b3616130631063b9b3a853b6b1a5ba65a653613063b9a3b853b6b365a16363b9b3a8a386b36563b9b3a8a386b36563b9b3a8b3a6a386ba65b36596a3a6536310)) = box27719_14_gram12_run0 := by decide +kernel

private def box27719_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram12_run0.bind (run row27719Orientation.signs 5 0x106363b9b3a8ba65a653))).map Grid.toRows)
private def box27719_14_gram12_run32 : Option (Grid 12) := box27719_14_gram12_run32Rows.map Grid.ofRows
private theorem box27719_14_gram12_run32_eq : (box27719_14_gram12_run0.bind (run row27719Orientation.signs 5 0x106363b9b3a8ba65a653)) = box27719_14_gram12_run32 := by decide +kernel

private theorem box27719_14_gram12_run : box27719_14_gram11_left.bind (run row27719Orientation.signs 37 0x106363b9b3a8ba65a653b3616130631063b9b3a853b6b1a5ba65a653613063b9a3b853b6b365a16363b9b3a8a386b36563b9b3a8a386b36563b9b3a8b3a6a386ba65b36596a3a6536310) = box27719_14_gram12_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0x106363b9b3a8ba65a653b3616130631063b9b3a853b6b1a5ba65a653613063b9a3b853b6b365a16363b9b3a8a386b36563b9b3a8a386b36563b9b3a8b3a6a386ba65b36596a3a6536310 box27719_14_gram12_run0_eq (box27719_14_gram12_run32_eq)

def box27719_14_gram12 : Tree 12 := .close 37 0x106363b9b3a8ba65a653b3616130631063b9b3a853b6b1a5ba65a653613063b9a3b853b6b365a16363b9b3a8a386b36563b9b3a8a386b36563b9b3a8b3a6a386ba65b36596a3a6536310
private theorem box27719_14_gram12_checked : box27719_14_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram12_run (by decide +kernel)

private def box27719_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram11_right.bind (run row27719Orientation.signs 3 0x52b6b2612160))).map Grid.toRows)
private def box27719_14_gram13_run0 : Option (Grid 12) := box27719_14_gram13_run0Rows.map Grid.ofRows
private theorem box27719_14_gram13_run0_eq : (box27719_14_gram11_right.bind (run row27719Orientation.signs 3 0x52b6b2612160)) = box27719_14_gram13_run0 := by decide +kernel

private theorem box27719_14_gram13_run : box27719_14_gram11_right.bind (run row27719Orientation.signs 3 0x52b6b2612160) = box27719_14_gram13_run0 :=
  box27719_14_gram13_run0_eq

private def box27719_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram13_run0 0 0 1 6 (54794006694653) false).map Grid.toRows)
private def box27719_14_gram13_left : Option (Grid 12) := box27719_14_gram13_leftRows.map Grid.ofRows
private theorem box27719_14_gram13_left_eq : splitChild? row27719Orientation.signs box27719_14_gram13_run0 0 0 1 6 (54794006694653) false = box27719_14_gram13_left := by decide +kernel

private def box27719_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram13_run0 0 0 1 6 (54794006694653) true).map Grid.toRows)
private def box27719_14_gram13_right : Option (Grid 12) := box27719_14_gram13_rightRows.map Grid.ofRows
private theorem box27719_14_gram13_right_eq : splitChild? row27719Orientation.signs box27719_14_gram13_run0 0 0 1 6 (54794006694653) true = box27719_14_gram13_right := by decide +kernel

private def box27719_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram13_left.bind (run row27719Orientation.signs 32 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0b49052b6a083b162b06280b1b081b26181a6ba65216580a3a653b162b06286b1a361b261b061a051531052b681a6a186b165a1652165b162b261506121606310))).map Grid.toRows)
private def box27719_14_gram14_run0 : Option (Grid 12) := box27719_14_gram14_run0Rows.map Grid.ofRows
private theorem box27719_14_gram14_run0_eq : (box27719_14_gram13_left.bind (run row27719Orientation.signs 32 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0b49052b6a083b162b06280b1b081b26181a6ba65216580a3a653b162b06286b1a361b261b061a051531052b681a6a186b165a1652165b162b261506121606310)) = box27719_14_gram14_run0 := by decide +kernel

private def box27719_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram14_run0.bind (run row27719Orientation.signs 19 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0))).map Grid.toRows)
private def box27719_14_gram14_run32 : Option (Grid 12) := box27719_14_gram14_run32Rows.map Grid.ofRows
private theorem box27719_14_gram14_run32_eq : (box27719_14_gram14_run0.bind (run row27719Orientation.signs 19 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0)) = box27719_14_gram14_run32 := by decide +kernel

private theorem box27719_14_gram14_run : box27719_14_gram13_left.bind (run row27719Orientation.signs 51 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0b49052b6a083b162b06280b1b081b26181a6ba65216580a3a653b162b06286b1a361b261b061a051531052b681a6a186b165a1652165b162b261506121606310) = box27719_14_gram14_run32 :=
  run_from_eq row27719Orientation.signs 32 19 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0b49052b6a083b162b06280b1b081b26181a6ba65216580a3a653b162b06286b1a361b261b061a051531052b681a6a186b165a1652165b162b261506121606310 box27719_14_gram14_run0_eq (box27719_14_gram14_run32_eq)

def box27719_14_gram14 : Tree 12 := .close 51 0x431043b940b24351b421542142b021b0b31042a7a2b5b162b06254a1b081b2615261a4b021b0b49052b6a083b162b06280b1b081b26181a6ba65216580a3a653b162b06286b1a361b261b061a051531052b681a6a186b165a1652165b162b261506121606310
private theorem box27719_14_gram14_checked : box27719_14_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram14_run (by decide +kernel)

private def box27719_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram13_right.bind (run row27719Orientation.signs 16 0x63b996a386b1a051b3213210b3a8a386ba65b165a653b062b261506121606310))).map Grid.toRows)
private def box27719_14_gram15_run0 : Option (Grid 12) := box27719_14_gram15_run0Rows.map Grid.ofRows
private theorem box27719_14_gram15_run0_eq : (box27719_14_gram13_right.bind (run row27719Orientation.signs 16 0x63b996a386b1a051b3213210b3a8a386ba65b165a653b062b261506121606310)) = box27719_14_gram15_run0 := by decide +kernel

private theorem box27719_14_gram15_run : box27719_14_gram13_right.bind (run row27719Orientation.signs 16 0x63b996a386b1a051b3213210b3a8a386ba65b165a653b062b261506121606310) = box27719_14_gram15_run0 :=
  box27719_14_gram15_run0_eq

private def box27719_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram15_run0 0 0 0 6 (152907215653819) false).map Grid.toRows)
private def box27719_14_gram15_left : Option (Grid 12) := box27719_14_gram15_leftRows.map Grid.ofRows
private theorem box27719_14_gram15_left_eq : splitChild? row27719Orientation.signs box27719_14_gram15_run0 0 0 0 6 (152907215653819) false = box27719_14_gram15_left := by decide +kernel

private def box27719_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram15_run0 0 0 0 6 (152907215653819) true).map Grid.toRows)
private def box27719_14_gram15_right : Option (Grid 12) := box27719_14_gram15_rightRows.map Grid.ofRows
private theorem box27719_14_gram15_right_eq : splitChild? row27719Orientation.signs box27719_14_gram15_run0 0 0 0 6 (152907215653819) true = box27719_14_gram15_right := by decide +kernel

private def box27719_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram15_left.bind (run row27719Orientation.signs 32 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65343b286b1b36142b032b063b9a3b8b3a842a753b6a2b598b380a38163b361a4b0b49063b9a3b8b3a852b6a386ba65a083a653b361b2615261b061806121606310))).map Grid.toRows)
private def box27719_14_gram16_run0 : Option (Grid 12) := box27719_14_gram16_run0Rows.map Grid.ofRows
private theorem box27719_14_gram16_run0_eq : (box27719_14_gram15_left.bind (run row27719Orientation.signs 32 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65343b286b1b36142b032b063b9a3b8b3a842a753b6a2b598b380a38163b361a4b0b49063b9a3b8b3a852b6a386ba65a083a653b361b2615261b061806121606310)) = box27719_14_gram16_run0 := by decide +kernel

private def box27719_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram16_run0.bind (run row27719Orientation.signs 32 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a653))).map Grid.toRows)
private def box27719_14_gram16_run32 : Option (Grid 12) := box27719_14_gram16_run32Rows.map Grid.ofRows
private theorem box27719_14_gram16_run32_eq : (box27719_14_gram16_run0.bind (run row27719Orientation.signs 32 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a653)) = box27719_14_gram16_run32 := by decide +kernel

private def box27719_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram16_run32.bind (run row27719Orientation.signs 9 0xb42042a7b083a263a65340b232614031a4b0))).map Grid.toRows)
private def box27719_14_gram16_run64 : Option (Grid 12) := box27719_14_gram16_run64Rows.map Grid.ofRows
private theorem box27719_14_gram16_run64_eq : (box27719_14_gram16_run32.bind (run row27719Orientation.signs 9 0xb42042a7b083a263a65340b232614031a4b0)) = box27719_14_gram16_run64 := by decide +kernel

private theorem box27719_14_gram16_run : box27719_14_gram15_left.bind (run row27719Orientation.signs 73 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65343b286b1b36142b032b063b9a3b8b3a842a753b6a2b598b380a38163b361a4b0b49063b9a3b8b3a852b6a386ba65a083a653b361b2615261b061806121606310) = box27719_14_gram16_run64 :=
  run_from_eq row27719Orientation.signs 32 41 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65343b286b1b36142b032b063b9a3b8b3a842a753b6a2b598b380a38163b361a4b0b49063b9a3b8b3a852b6a386ba65a083a653b361b2615261b061806121606310 box27719_14_gram16_run0_eq (run_from_eq row27719Orientation.signs 32 9 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a653 box27719_14_gram16_run32_eq (box27719_14_gram16_run64_eq))

def box27719_14_gram16 : Tree 12 := .close 73 0xb42042a7b083a263a65340b232614031a4b042b032b0b490431063b943b9a3b8b3a842a753b6ba65b0839083a65340b2b36180614031a4b0b49063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65343b286b1b36142b032b063b9a3b8b3a842a753b6a2b598b380a38163b361a4b0b49063b9a3b8b3a852b6a386ba65a083a653b361b2615261b061806121606310
private theorem box27719_14_gram16_checked : box27719_14_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram16_run (by decide +kernel)

private def box27719_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram15_right.bind (run row27719Orientation.signs 8 0xa4b080a3a0838061a051b490b0615061))).map Grid.toRows)
private def box27719_14_gram17_run0 : Option (Grid 12) := box27719_14_gram17_run0Rows.map Grid.ofRows
private theorem box27719_14_gram17_run0_eq : (box27719_14_gram15_right.bind (run row27719Orientation.signs 8 0xa4b080a3a0838061a051b490b0615061)) = box27719_14_gram17_run0 := by decide +kernel

private theorem box27719_14_gram17_run : box27719_14_gram15_right.bind (run row27719Orientation.signs 8 0xa4b080a3a0838061a051b490b0615061) = box27719_14_gram17_run0 :=
  box27719_14_gram17_run0_eq

private def box27719_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram17_run0 0 0 1 6 (65832250626642) false).map Grid.toRows)
private def box27719_14_gram17_left : Option (Grid 12) := box27719_14_gram17_leftRows.map Grid.ofRows
private theorem box27719_14_gram17_left_eq : splitChild? row27719Orientation.signs box27719_14_gram17_run0 0 0 1 6 (65832250626642) false = box27719_14_gram17_left := by decide +kernel

private def box27719_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram17_run0 0 0 1 6 (65832250626642) true).map Grid.toRows)
private def box27719_14_gram17_right : Option (Grid 12) := box27719_14_gram17_rightRows.map Grid.ofRows
private theorem box27719_14_gram17_right_eq : splitChild? row27719Orientation.signs box27719_14_gram17_run0 0 0 1 6 (65832250626642) true = box27719_14_gram17_right := by decide +kernel

private def box27719_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram17_left.bind (run row27719Orientation.signs 32 0x431043b943b240b2b42142b021b042a7a2b5ba65a653b361b261b061a4b0b490531063b9b3a852b6a386ba65b165a065a083a653b3615361b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_14_gram18_run0 : Option (Grid 12) := box27719_14_gram18_run0Rows.map Grid.ofRows
private theorem box27719_14_gram18_run0_eq : (box27719_14_gram17_left.bind (run row27719Orientation.signs 32 0x431043b943b240b2b42142b021b042a7a2b5ba65a653b361b261b061a4b0b490531063b9b3a852b6a386ba65b165a065a083a653b3615361b2615261b0618061506121606310)) = box27719_14_gram18_run0 := by decide +kernel

private def box27719_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram18_run0.bind (run row27719Orientation.signs 3 0x431043b943b2))).map Grid.toRows)
private def box27719_14_gram18_run32 : Option (Grid 12) := box27719_14_gram18_run32Rows.map Grid.ofRows
private theorem box27719_14_gram18_run32_eq : (box27719_14_gram18_run0.bind (run row27719Orientation.signs 3 0x431043b943b2)) = box27719_14_gram18_run32 := by decide +kernel

private theorem box27719_14_gram18_run : box27719_14_gram17_left.bind (run row27719Orientation.signs 35 0x431043b943b240b2b42142b021b042a7a2b5ba65a653b361b261b061a4b0b490531063b9b3a852b6a386ba65b165a065a083a653b3615361b2615261b0618061506121606310) = box27719_14_gram18_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0x431043b943b240b2b42142b021b042a7a2b5ba65a653b361b261b061a4b0b490531063b9b3a852b6a386ba65b165a065a083a653b3615361b2615261b0618061506121606310 box27719_14_gram18_run0_eq (box27719_14_gram18_run32_eq)

def box27719_14_gram18 : Tree 12 := .close 35 0x431043b943b240b2b42142b021b042a7a2b5ba65a653b361b261b061a4b0b490531063b9b3a852b6a386ba65b165a065a083a653b3615361b2615261b0618061506121606310
private theorem box27719_14_gram18_checked : box27719_14_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram18_run (by decide +kernel)

private def box27719_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram17_right.bind (run row27719Orientation.signs 32 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7a2b5a27498b3b083a47242b180b1b361b261b061a251a051a4b0b4905310b3a842a7a386a2b5ba65b165a083a1638163a653b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_14_gram19_run0 : Option (Grid 12) := box27719_14_gram19_run0Rows.map Grid.ofRows
private theorem box27719_14_gram19_run0_eq : (box27719_14_gram17_right.bind (run row27719Orientation.signs 32 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7a2b5a27498b3b083a47242b180b1b361b261b061a251a051a4b0b4905310b3a842a7a386a2b5ba65b165a083a1638163a653b2615261b0618061506121606310)) = box27719_14_gram19_run0 := by decide +kernel

private def box27719_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram19_run0.bind (run row27719Orientation.signs 23 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7))).map Grid.toRows)
private def box27719_14_gram19_run32 : Option (Grid 12) := box27719_14_gram19_run32Rows.map Grid.ofRows
private theorem box27719_14_gram19_run32_eq : (box27719_14_gram19_run0.bind (run row27719Orientation.signs 23 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7)) = box27719_14_gram19_run32 := by decide +kernel

private theorem box27719_14_gram19_run : box27719_14_gram17_right.bind (run row27719Orientation.signs 55 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7a2b5a27498b3b083a47242b180b1b361b261b061a251a051a4b0b4905310b3a842a7a386a2b5ba65b165a083a1638163a653b2615261b0618061506121606310) = box27719_14_gram19_run32 :=
  run_from_eq row27719Orientation.signs 32 23 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7a2b5a27498b3b083a47242b180b1b361b261b061a251a051a4b0b4905310b3a842a7a386a2b5ba65b165a083a1638163a653b2615261b0618061506121606310 box27719_14_gram19_run0_eq (box27719_14_gram19_run32_eq)

def box27719_14_gram19 : Tree 12 := .close 55 0xa094a074a4939083a95343b240b2a4727062764264b142b140b1b421642132b021b0b490a94043b9a9b8a3b842a7a2b5a27498b3b083a47242b180b1b361b261b061a251a051a4b0b4905310b3a842a7a386a2b5ba65b165a083a1638163a653b2615261b0618061506121606310
private theorem box27719_14_gram19_checked : box27719_14_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram19_run (by decide +kernel)

def box27719_14_gram17 : Tree 12 := .split 8 0xa4b080a3a0838061a051b490b0615061 1 6 (65832250626642) box27719_14_gram18 box27719_14_gram19
private theorem box27719_14_gram17_checked : box27719_14_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram17_run box27719_14_gram17_left_eq box27719_14_gram17_right_eq box27719_14_gram18_checked box27719_14_gram19_checked

def box27719_14_gram15 : Tree 12 := .split 16 0x63b996a386b1a051b3213210b3a8a386ba65b165a653b062b261506121606310 0 6 (152907215653819) box27719_14_gram16 box27719_14_gram17
private theorem box27719_14_gram15_checked : box27719_14_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram15_run box27719_14_gram15_left_eq box27719_14_gram15_right_eq box27719_14_gram16_checked box27719_14_gram17_checked

def box27719_14_gram13 : Tree 12 := .split 3 0x52b6b2612160 1 6 (54794006694653) box27719_14_gram14 box27719_14_gram15
private theorem box27719_14_gram13_checked : box27719_14_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram13_run box27719_14_gram13_left_eq box27719_14_gram13_right_eq box27719_14_gram14_checked box27719_14_gram15_checked

def box27719_14_gram11 : Tree 12 := .split 9 0xb1a5ba65a983a653a386a186a165ba616310 0 6 (141622774436082) box27719_14_gram12 box27719_14_gram13
private theorem box27719_14_gram11_checked : box27719_14_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram11_run box27719_14_gram11_left_eq box27719_14_gram11_right_eq box27719_14_gram12_checked box27719_14_gram13_checked

private def box27719_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram10_right.bind (run row27719Orientation.signs 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310))).map Grid.toRows)
private def box27719_14_gram20_run0 : Option (Grid 12) := box27719_14_gram20_run0Rows.map Grid.ofRows
private theorem box27719_14_gram20_run0_eq : (box27719_14_gram10_right.bind (run row27719Orientation.signs 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310)) = box27719_14_gram20_run0 := by decide +kernel

private theorem box27719_14_gram20_run : box27719_14_gram10_right.bind (run row27719Orientation.signs 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310) = box27719_14_gram20_run0 :=
  box27719_14_gram20_run0_eq

private def box27719_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram20_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27719_14_gram20_left : Option (Grid 12) := box27719_14_gram20_leftRows.map Grid.ofRows
private theorem box27719_14_gram20_left_eq : splitChild? row27719Orientation.signs box27719_14_gram20_run0 0 0 0 6 (141622774436082) false = box27719_14_gram20_left := by decide +kernel

private def box27719_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram20_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27719_14_gram20_right : Option (Grid 12) := box27719_14_gram20_rightRows.map Grid.ofRows
private theorem box27719_14_gram20_right_eq : splitChild? row27719Orientation.signs box27719_14_gram20_run0 0 0 0 6 (141622774436082) true = box27719_14_gram20_right := by decide +kernel

private def box27719_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram20_left.bind (run row27719Orientation.signs 12 0x63b9b3a8a386b36563b9b3a8a386ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_14_gram21_run0 : Option (Grid 12) := box27719_14_gram21_run0Rows.map Grid.ofRows
private theorem box27719_14_gram21_run0_eq : (box27719_14_gram20_left.bind (run row27719Orientation.signs 12 0x63b9b3a8a386b36563b9b3a8a386ba65b36596a3a6536310)) = box27719_14_gram21_run0 := by decide +kernel

private theorem box27719_14_gram21_run : box27719_14_gram20_left.bind (run row27719Orientation.signs 12 0x63b9b3a8a386b36563b9b3a8a386ba65b36596a3a6536310) = box27719_14_gram21_run0 :=
  box27719_14_gram21_run0_eq

private def box27719_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram21_run0 0 0 1 6 (98946982422611) false).map Grid.toRows)
private def box27719_14_gram21_left : Option (Grid 12) := box27719_14_gram21_leftRows.map Grid.ofRows
private theorem box27719_14_gram21_left_eq : splitChild? row27719Orientation.signs box27719_14_gram21_run0 0 0 1 6 (98946982422611) false = box27719_14_gram21_left := by decide +kernel

private def box27719_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram21_run0 0 0 1 6 (98946982422611) true).map Grid.toRows)
private def box27719_14_gram21_right : Option (Grid 12) := box27719_14_gram21_rightRows.map Grid.ofRows
private theorem box27719_14_gram21_right_eq : splitChild? row27719Orientation.signs box27719_14_gram21_run0 0 0 1 6 (98946982422611) true = box27719_14_gram21_right := by decide +kernel

private def box27719_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram21_left.bind (run row27719Orientation.signs 12 0x106363b1b36163b9b3a8a386ba65b365b165a65353616310))).map Grid.toRows)
private def box27719_14_gram22_run0 : Option (Grid 12) := box27719_14_gram22_run0Rows.map Grid.ofRows
private theorem box27719_14_gram22_run0_eq : (box27719_14_gram21_left.bind (run row27719Orientation.signs 12 0x106363b1b36163b9b3a8a386ba65b365b165a65353616310)) = box27719_14_gram22_run0 := by decide +kernel

private theorem box27719_14_gram22_run : box27719_14_gram21_left.bind (run row27719Orientation.signs 12 0x106363b1b36163b9b3a8a386ba65b365b165a65353616310) = box27719_14_gram22_run0 :=
  box27719_14_gram22_run0_eq

def box27719_14_gram22 : Tree 12 := .close 12 0x106363b1b36163b9b3a8a386ba65b365b165a65353616310
private theorem box27719_14_gram22_checked : box27719_14_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram22_run (by decide +kernel)

private def box27719_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram21_right.bind (run row27719Orientation.signs 11 0x10b3b031b310b083b0618061b3213210b165b2612160))).map Grid.toRows)
private def box27719_14_gram23_run0 : Option (Grid 12) := box27719_14_gram23_run0Rows.map Grid.ofRows
private theorem box27719_14_gram23_run0_eq : (box27719_14_gram21_right.bind (run row27719Orientation.signs 11 0x10b3b031b310b083b0618061b3213210b165b2612160)) = box27719_14_gram23_run0 := by decide +kernel

private theorem box27719_14_gram23_run : box27719_14_gram21_right.bind (run row27719Orientation.signs 11 0x10b3b031b310b083b0618061b3213210b165b2612160) = box27719_14_gram23_run0 :=
  box27719_14_gram23_run0_eq

def box27719_14_gram23 : Tree 12 := .close 11 0x10b3b031b310b083b0618061b3213210b165b2612160
private theorem box27719_14_gram23_checked : box27719_14_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram23_run (by decide +kernel)

def box27719_14_gram21 : Tree 12 := .split 12 0x63b9b3a8a386b36563b9b3a8a386ba65b36596a3a6536310 1 6 (98946982422611) box27719_14_gram22 box27719_14_gram23
private theorem box27719_14_gram21_checked : box27719_14_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram21_run box27719_14_gram21_left_eq box27719_14_gram21_right_eq box27719_14_gram22_checked box27719_14_gram23_checked

private theorem box27719_14_gram24_run : box27719_14_gram20_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram20_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram20_right

private def box27719_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram20_right 0 0 1 6 (98946982422611) false).map Grid.toRows)
private def box27719_14_gram24_left : Option (Grid 12) := box27719_14_gram24_leftRows.map Grid.ofRows
private theorem box27719_14_gram24_left_eq : splitChild? row27719Orientation.signs box27719_14_gram20_right 0 0 1 6 (98946982422611) false = box27719_14_gram24_left := by decide +kernel

private def box27719_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram20_right 0 0 1 6 (98946982422611) true).map Grid.toRows)
private def box27719_14_gram24_right : Option (Grid 12) := box27719_14_gram24_rightRows.map Grid.ofRows
private theorem box27719_14_gram24_right_eq : splitChild? row27719Orientation.signs box27719_14_gram20_right 0 0 1 6 (98946982422611) true = box27719_14_gram24_right := by decide +kernel

private def box27719_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram24_left.bind (run row27719Orientation.signs 3 0x96a3b1656310))).map Grid.toRows)
private def box27719_14_gram25_run0 : Option (Grid 12) := box27719_14_gram25_run0Rows.map Grid.ofRows
private theorem box27719_14_gram25_run0_eq : (box27719_14_gram24_left.bind (run row27719Orientation.signs 3 0x96a3b1656310)) = box27719_14_gram25_run0 := by decide +kernel

private theorem box27719_14_gram25_run : box27719_14_gram24_left.bind (run row27719Orientation.signs 3 0x96a3b1656310) = box27719_14_gram25_run0 :=
  box27719_14_gram25_run0_eq

private def box27719_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram25_run0 0 0 0 6 (152907215653819) false).map Grid.toRows)
private def box27719_14_gram25_left : Option (Grid 12) := box27719_14_gram25_leftRows.map Grid.ofRows
private theorem box27719_14_gram25_left_eq : splitChild? row27719Orientation.signs box27719_14_gram25_run0 0 0 0 6 (152907215653819) false = box27719_14_gram25_left := by decide +kernel

private def box27719_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram25_run0 0 0 0 6 (152907215653819) true).map Grid.toRows)
private def box27719_14_gram25_right : Option (Grid 12) := box27719_14_gram25_rightRows.map Grid.ofRows
private theorem box27719_14_gram25_right_eq : splitChild? row27719Orientation.signs box27719_14_gram25_run0 0 0 0 6 (152907215653819) true = box27719_14_gram25_right := by decide +kernel

private def box27719_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram25_left.bind (run row27719Orientation.signs 32 0x642042a7a463a26364b143b1403143b042b032b0b490b31063b943b9a3b8b3a8b031b32132b0a3b8b3a8a386ba65a653965340b1b361b2613261b06121606310))).map Grid.toRows)
private def box27719_14_gram26_run0 : Option (Grid 12) := box27719_14_gram26_run0Rows.map Grid.ofRows
private theorem box27719_14_gram26_run0_eq : (box27719_14_gram25_left.bind (run row27719Orientation.signs 32 0x642042a7a463a26364b143b1403143b042b032b0b490b31063b943b9a3b8b3a8b031b32132b0a3b8b3a8a386ba65a653965340b1b361b2613261b06121606310)) = box27719_14_gram26_run0 := by decide +kernel

private theorem box27719_14_gram26_run : box27719_14_gram25_left.bind (run row27719Orientation.signs 32 0x642042a7a463a26364b143b1403143b042b032b0b490b31063b943b9a3b8b3a8b031b32132b0a3b8b3a8a386ba65a653965340b1b361b2613261b06121606310) = box27719_14_gram26_run0 :=
  box27719_14_gram26_run0_eq

def box27719_14_gram26 : Tree 12 := .close 32 0x642042a7a463a26364b143b1403143b042b032b0b490b31063b943b9a3b8b3a8b031b32132b0a3b8b3a8a386ba65a653965340b1b361b2613261b06121606310
private theorem box27719_14_gram26_checked : box27719_14_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram26_run (by decide +kernel)

private def box27719_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram25_right.bind (run row27719Orientation.signs 4 0x84b1b49040b1b061))).map Grid.toRows)
private def box27719_14_gram27_run0 : Option (Grid 12) := box27719_14_gram27_run0Rows.map Grid.ofRows
private theorem box27719_14_gram27_run0_eq : (box27719_14_gram25_right.bind (run row27719Orientation.signs 4 0x84b1b49040b1b061)) = box27719_14_gram27_run0 := by decide +kernel

private theorem box27719_14_gram27_run : box27719_14_gram25_right.bind (run row27719Orientation.signs 4 0x84b1b49040b1b061) = box27719_14_gram27_run0 :=
  box27719_14_gram27_run0_eq

private def box27719_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram27_run0 0 0 1 6 (87908738490621) false).map Grid.toRows)
private def box27719_14_gram27_left : Option (Grid 12) := box27719_14_gram27_leftRows.map Grid.ofRows
private theorem box27719_14_gram27_left_eq : splitChild? row27719Orientation.signs box27719_14_gram27_run0 0 0 1 6 (87908738490621) false = box27719_14_gram27_left := by decide +kernel

private def box27719_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram27_run0 0 0 1 6 (87908738490621) true).map Grid.toRows)
private def box27719_14_gram27_right : Option (Grid 12) := box27719_14_gram27_rightRows.map Grid.ofRows
private theorem box27719_14_gram27_right_eq : splitChild? row27719Orientation.signs box27719_14_gram27_run0 0 0 1 6 (87908738490621) true = box27719_14_gram27_right := by decide +kernel

private def box27719_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram27_left.bind (run row27719Orientation.signs 22 0x42a7a486a2b5ba8386b184b164b142b1b361b2615261b490a3b8b3a8ba65b1658163a653b361b06121606310))).map Grid.toRows)
private def box27719_14_gram28_run0 : Option (Grid 12) := box27719_14_gram28_run0Rows.map Grid.ofRows
private theorem box27719_14_gram28_run0_eq : (box27719_14_gram27_left.bind (run row27719Orientation.signs 22 0x42a7a486a2b5ba8386b184b164b142b1b361b2615261b490a3b8b3a8ba65b1658163a653b361b06121606310)) = box27719_14_gram28_run0 := by decide +kernel

private theorem box27719_14_gram28_run : box27719_14_gram27_left.bind (run row27719Orientation.signs 22 0x42a7a486a2b5ba8386b184b164b142b1b361b2615261b490a3b8b3a8ba65b1658163a653b361b06121606310) = box27719_14_gram28_run0 :=
  box27719_14_gram28_run0_eq

def box27719_14_gram28 : Tree 12 := .close 22 0x42a7a486a2b5ba8386b184b164b142b1b361b2615261b490a3b8b3a8ba65b1658163a653b361b06121606310
private theorem box27719_14_gram28_checked : box27719_14_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram28_run (by decide +kernel)

private def box27719_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram27_right.bind (run row27719Orientation.signs 32 0x32a5a274a46343b2a47264b163b143b142b132b1b261526121b0b490531043b9a3b8b3a842a7a486a386a2b5ba65b1655263a65386b164b140b1b361b26152613261b061506121606310))).map Grid.toRows)
private def box27719_14_gram29_run0 : Option (Grid 12) := box27719_14_gram29_run0Rows.map Grid.ofRows
private theorem box27719_14_gram29_run0_eq : (box27719_14_gram27_right.bind (run row27719Orientation.signs 32 0x32a5a274a46343b2a47264b163b143b142b132b1b261526121b0b490531043b9a3b8b3a842a7a486a386a2b5ba65b1655263a65386b164b140b1b361b26152613261b061506121606310)) = box27719_14_gram29_run0 := by decide +kernel

private def box27719_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram29_run0.bind (run row27719Orientation.signs 5 0x32a5a274a46343b2a472))).map Grid.toRows)
private def box27719_14_gram29_run32 : Option (Grid 12) := box27719_14_gram29_run32Rows.map Grid.ofRows
private theorem box27719_14_gram29_run32_eq : (box27719_14_gram29_run0.bind (run row27719Orientation.signs 5 0x32a5a274a46343b2a472)) = box27719_14_gram29_run32 := by decide +kernel

private theorem box27719_14_gram29_run : box27719_14_gram27_right.bind (run row27719Orientation.signs 37 0x32a5a274a46343b2a47264b163b143b142b132b1b261526121b0b490531043b9a3b8b3a842a7a486a386a2b5ba65b1655263a65386b164b140b1b361b26152613261b061506121606310) = box27719_14_gram29_run32 :=
  run_from_eq row27719Orientation.signs 32 5 0x32a5a274a46343b2a47264b163b143b142b132b1b261526121b0b490531043b9a3b8b3a842a7a486a386a2b5ba65b1655263a65386b164b140b1b361b26152613261b061506121606310 box27719_14_gram29_run0_eq (box27719_14_gram29_run32_eq)

def box27719_14_gram29 : Tree 12 := .close 37 0x32a5a274a46343b2a47264b163b143b142b132b1b261526121b0b490531043b9a3b8b3a842a7a486a386a2b5ba65b1655263a65386b164b140b1b361b26152613261b061506121606310
private theorem box27719_14_gram29_checked : box27719_14_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram29_run (by decide +kernel)

def box27719_14_gram27 : Tree 12 := .split 4 0x84b1b49040b1b061 1 6 (87908738490621) box27719_14_gram28 box27719_14_gram29
private theorem box27719_14_gram27_checked : box27719_14_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram27_run box27719_14_gram27_left_eq box27719_14_gram27_right_eq box27719_14_gram28_checked box27719_14_gram29_checked

def box27719_14_gram25 : Tree 12 := .split 3 0x96a3b1656310 0 6 (152907215653819) box27719_14_gram26 box27719_14_gram27
private theorem box27719_14_gram25_checked : box27719_14_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram25_run box27719_14_gram25_left_eq box27719_14_gram25_right_eq box27719_14_gram26_checked box27719_14_gram27_checked

private def box27719_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram24_right.bind (run row27719Orientation.signs 16 0x84b164b1b490a38686b140b1b261b0613250b1655263a6535261506121606310))).map Grid.toRows)
private def box27719_14_gram30_run0 : Option (Grid 12) := box27719_14_gram30_run0Rows.map Grid.ofRows
private theorem box27719_14_gram30_run0_eq : (box27719_14_gram24_right.bind (run row27719Orientation.signs 16 0x84b164b1b490a38686b140b1b261b0613250b1655263a6535261506121606310)) = box27719_14_gram30_run0 := by decide +kernel

private theorem box27719_14_gram30_run : box27719_14_gram24_right.bind (run row27719Orientation.signs 16 0x84b164b1b490a38686b140b1b261b0613250b1655263a6535261506121606310) = box27719_14_gram30_run0 :=
  box27719_14_gram30_run0_eq

private def box27719_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram30_run0 0 0 0 6 (152907215653819) false).map Grid.toRows)
private def box27719_14_gram30_left : Option (Grid 12) := box27719_14_gram30_leftRows.map Grid.ofRows
private theorem box27719_14_gram30_left_eq : splitChild? row27719Orientation.signs box27719_14_gram30_run0 0 0 0 6 (152907215653819) false = box27719_14_gram30_left := by decide +kernel

private def box27719_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram30_run0 0 0 0 6 (152907215653819) true).map Grid.toRows)
private def box27719_14_gram30_right : Option (Grid 12) := box27719_14_gram30_rightRows.map Grid.ofRows
private theorem box27719_14_gram30_right_eq : splitChild? row27719Orientation.signs box27719_14_gram30_run0 0 0 0 6 (152907215653819) true = box27719_14_gram30_right := by decide +kernel

private def box27719_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram30_left.bind (run row27719Orientation.signs 30 0xb241b240b42042a7a486a6b5ba83b083a26384b164b142b14031b321b4904310321043b9a3b8b3a8ba65a65340b14361b261b0618061b32121606310))).map Grid.toRows)
private def box27719_14_gram31_run0 : Option (Grid 12) := box27719_14_gram31_run0Rows.map Grid.ofRows
private theorem box27719_14_gram31_run0_eq : (box27719_14_gram30_left.bind (run row27719Orientation.signs 30 0xb241b240b42042a7a486a6b5ba83b083a26384b164b142b14031b321b4904310321043b9a3b8b3a8ba65a65340b14361b261b0618061b32121606310)) = box27719_14_gram31_run0 := by decide +kernel

private theorem box27719_14_gram31_run : box27719_14_gram30_left.bind (run row27719Orientation.signs 30 0xb241b240b42042a7a486a6b5ba83b083a26384b164b142b14031b321b4904310321043b9a3b8b3a8ba65a65340b14361b261b0618061b32121606310) = box27719_14_gram31_run0 :=
  box27719_14_gram31_run0_eq

def box27719_14_gram31 : Tree 12 := .close 30 0xb241b240b42042a7a486a6b5ba83b083a26384b164b142b14031b321b4904310321043b9a3b8b3a8ba65a65340b14361b261b0618061b32121606310
private theorem box27719_14_gram31_checked : box27719_14_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27719_14_gram31_run (by decide +kernel)

private def box27719_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram30_right.bind (run row27719Orientation.signs 32 0x6420641042a7a4868463406284b164b142b14031b490431043b942a7a486a263406284b164b142b1b4903250b31042a7a486a386a2635263a6534361b261b061506121606310))).map Grid.toRows)
private def box27719_14_gram32_run0 : Option (Grid 12) := box27719_14_gram32_run0Rows.map Grid.ofRows
private theorem box27719_14_gram32_run0_eq : (box27719_14_gram30_right.bind (run row27719Orientation.signs 32 0x6420641042a7a4868463406284b164b142b14031b490431043b942a7a486a263406284b164b142b1b4903250b31042a7a486a386a2635263a6534361b261b061506121606310)) = box27719_14_gram32_run0 := by decide +kernel

private def box27719_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram32_run0.bind (run row27719Orientation.signs 3 0x6420641042a7))).map Grid.toRows)
private def box27719_14_gram32_run32 : Option (Grid 12) := box27719_14_gram32_run32Rows.map Grid.ofRows
private theorem box27719_14_gram32_run32_eq : (box27719_14_gram32_run0.bind (run row27719Orientation.signs 3 0x6420641042a7)) = box27719_14_gram32_run32 := by decide +kernel

private theorem box27719_14_gram32_run : box27719_14_gram30_right.bind (run row27719Orientation.signs 35 0x6420641042a7a4868463406284b164b142b14031b490431043b942a7a486a263406284b164b142b1b4903250b31042a7a486a386a2635263a6534361b261b061506121606310) = box27719_14_gram32_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0x6420641042a7a4868463406284b164b142b14031b490431043b942a7a486a263406284b164b142b1b4903250b31042a7a486a386a2635263a6534361b261b061506121606310 box27719_14_gram32_run0_eq (box27719_14_gram32_run32_eq)

def box27719_14_gram32 : Tree 12 := .close 35 0x6420641042a7a4868463406284b164b142b14031b490431043b942a7a486a263406284b164b142b1b4903250b31042a7a486a386a2635263a6534361b261b061506121606310
private theorem box27719_14_gram32_checked : box27719_14_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27719_14_gram32_run (by decide +kernel)

def box27719_14_gram30 : Tree 12 := .split 16 0x84b164b1b490a38686b140b1b261b0613250b1655263a6535261506121606310 0 6 (152907215653819) box27719_14_gram31 box27719_14_gram32
private theorem box27719_14_gram30_checked : box27719_14_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram30_run box27719_14_gram30_left_eq box27719_14_gram30_right_eq box27719_14_gram31_checked box27719_14_gram32_checked

def box27719_14_gram24 : Tree 12 := .split 0 0x0 1 6 (98946982422611) box27719_14_gram25 box27719_14_gram30
private theorem box27719_14_gram24_checked : box27719_14_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram24_run box27719_14_gram24_left_eq box27719_14_gram24_right_eq box27719_14_gram25_checked box27719_14_gram30_checked

def box27719_14_gram20 : Tree 12 := .split 16 0xba61a653648184b964b996a3a983b490b410a386a18684b1b061b06550616310 0 6 (141622774436082) box27719_14_gram21 box27719_14_gram24
private theorem box27719_14_gram20_checked : box27719_14_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_14_gram20_run box27719_14_gram20_left_eq box27719_14_gram20_right_eq box27719_14_gram21_checked box27719_14_gram24_checked

def box27719_14_gram10 : Tree 12 := .split 0 0x0 1 6 (76870494558632) box27719_14_gram11 box27719_14_gram20
theorem box27719_14_gram10_checked : box27719_14_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_14_gram10_run box27719_14_gram10_left_eq box27719_14_gram10_right_eq box27719_14_gram11_checked box27719_14_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
