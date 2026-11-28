module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_15_gram10_run : box27719_15_gram9_left.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram9_left :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram9_left

private def box27719_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram9_left 0 0 1 6 (77740127095028) false).map Grid.toRows)
private def box27719_15_gram10_left : Option (Grid 12) := box27719_15_gram10_leftRows.map Grid.ofRows
private theorem box27719_15_gram10_left_eq : splitChild? row27719Orientation.signs box27719_15_gram9_left 0 0 1 6 (77740127095028) false = box27719_15_gram10_left := by decide +kernel

private def box27719_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram9_left 0 0 1 6 (77740127095028) true).map Grid.toRows)
private def box27719_15_gram10_right : Option (Grid 12) := box27719_15_gram10_rightRows.map Grid.ofRows
private theorem box27719_15_gram10_right_eq : splitChild? row27719Orientation.signs box27719_15_gram9_left 0 0 1 6 (77740127095028) true = box27719_15_gram10_right := by decide +kernel

private def box27719_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram10_left.bind (run row27719Orientation.signs 8 0xb1a5ba65a653a386a186a165ba616310))).map Grid.toRows)
private def box27719_15_gram11_run0 : Option (Grid 12) := box27719_15_gram11_run0Rows.map Grid.ofRows
private theorem box27719_15_gram11_run0_eq : (box27719_15_gram10_left.bind (run row27719Orientation.signs 8 0xb1a5ba65a653a386a186a165ba616310)) = box27719_15_gram11_run0 := by decide +kernel

private theorem box27719_15_gram11_run : box27719_15_gram10_left.bind (run row27719Orientation.signs 8 0xb1a5ba65a653a386a186a165ba616310) = box27719_15_gram11_run0 :=
  box27719_15_gram11_run0_eq

private def box27719_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram11_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27719_15_gram11_left : Option (Grid 12) := box27719_15_gram11_leftRows.map Grid.ofRows
private theorem box27719_15_gram11_left_eq : splitChild? row27719Orientation.signs box27719_15_gram11_run0 0 0 0 6 (142265425513499) false = box27719_15_gram11_left := by decide +kernel

private def box27719_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram11_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27719_15_gram11_right : Option (Grid 12) := box27719_15_gram11_rightRows.map Grid.ofRows
private theorem box27719_15_gram11_right_eq : splitChild? row27719Orientation.signs box27719_15_gram11_run0 0 0 0 6 (142265425513499) true = box27719_15_gram11_right := by decide +kernel

private def box27719_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram11_left.bind (run row27719Orientation.signs 18 0x63b9b3a8b36563b9a3b8b36563b9b36563b9b36563b99683b36598b3b3a8ba65a6536310))).map Grid.toRows)
private def box27719_15_gram12_run0 : Option (Grid 12) := box27719_15_gram12_run0Rows.map Grid.ofRows
private theorem box27719_15_gram12_run0_eq : (box27719_15_gram11_left.bind (run row27719Orientation.signs 18 0x63b9b3a8b36563b9a3b8b36563b9b36563b9b36563b99683b36598b3b3a8ba65a6536310)) = box27719_15_gram12_run0 := by decide +kernel

private theorem box27719_15_gram12_run : box27719_15_gram11_left.bind (run row27719Orientation.signs 18 0x63b9b3a8b36563b9a3b8b36563b9b36563b9b36563b99683b36598b3b3a8ba65a6536310) = box27719_15_gram12_run0 :=
  box27719_15_gram12_run0_eq

private def box27719_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram12_run0 0 0 1 6 (55747005335960) false).map Grid.toRows)
private def box27719_15_gram12_left : Option (Grid 12) := box27719_15_gram12_leftRows.map Grid.ofRows
private theorem box27719_15_gram12_left_eq : splitChild? row27719Orientation.signs box27719_15_gram12_run0 0 0 1 6 (55747005335960) false = box27719_15_gram12_left := by decide +kernel

private def box27719_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram12_run0 0 0 1 6 (55747005335960) true).map Grid.toRows)
private def box27719_15_gram12_right : Option (Grid 12) := box27719_15_gram12_rightRows.map Grid.ofRows
private theorem box27719_15_gram12_right_eq : splitChild? row27719Orientation.signs box27719_15_gram12_run0 0 0 1 6 (55747005335960) true = box27719_15_gram12_right := by decide +kernel

private def box27719_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram12_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a6ba65a65353616310))).map Grid.toRows)
private def box27719_15_gram13_run0 : Option (Grid 12) := box27719_15_gram13_run0Rows.map Grid.ofRows
private theorem box27719_15_gram13_run0_eq : (box27719_15_gram12_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a6ba65a65353616310)) = box27719_15_gram13_run0 := by decide +kernel

private theorem box27719_15_gram13_run : box27719_15_gram12_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a6ba65a65353616310) = box27719_15_gram13_run0 :=
  box27719_15_gram13_run0_eq

def box27719_15_gram13 : Tree 12 := .close 8 0x613063b9b3a8b3a6ba65a65353616310
private theorem box27719_15_gram13_checked : box27719_15_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram13_run (by decide +kernel)

private def box27719_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram12_right.bind (run row27719Orientation.signs 16 0x613063b9b3a8ba63a653b361603163b9a3b8b3a853b6ba65b165a653b3616310))).map Grid.toRows)
private def box27719_15_gram14_run0 : Option (Grid 12) := box27719_15_gram14_run0Rows.map Grid.ofRows
private theorem box27719_15_gram14_run0_eq : (box27719_15_gram12_right.bind (run row27719Orientation.signs 16 0x613063b9b3a8ba63a653b361603163b9a3b8b3a853b6ba65b165a653b3616310)) = box27719_15_gram14_run0 := by decide +kernel

private theorem box27719_15_gram14_run : box27719_15_gram12_right.bind (run row27719Orientation.signs 16 0x613063b9b3a8ba63a653b361603163b9a3b8b3a853b6ba65b165a653b3616310) = box27719_15_gram14_run0 :=
  box27719_15_gram14_run0_eq

def box27719_15_gram14 : Tree 12 := .close 16 0x613063b9b3a8ba63a653b361603163b9a3b8b3a853b6ba65b165a653b3616310
private theorem box27719_15_gram14_checked : box27719_15_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram14_run (by decide +kernel)

def box27719_15_gram12 : Tree 12 := .split 18 0x63b9b3a8b36563b9a3b8b36563b9b36563b9b36563b99683b36598b3b3a8ba65a6536310 1 6 (55747005335960) box27719_15_gram13 box27719_15_gram14
private theorem box27719_15_gram12_checked : box27719_15_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram12_run box27719_15_gram12_left_eq box27719_15_gram12_right_eq box27719_15_gram13_checked box27719_15_gram14_checked

private def box27719_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram11_right.bind (run row27719Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27719_15_gram15_run0 : Option (Grid 12) := box27719_15_gram15_run0Rows.map Grid.ofRows
private theorem box27719_15_gram15_run0_eq : (box27719_15_gram11_right.bind (run row27719Orientation.signs 1 0xa983)) = box27719_15_gram15_run0 := by decide +kernel

private theorem box27719_15_gram15_run : box27719_15_gram11_right.bind (run row27719Orientation.signs 1 0xa983) = box27719_15_gram15_run0 :=
  box27719_15_gram15_run0_eq

private def box27719_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram15_run0 0 0 1 6 (55747005335960) false).map Grid.toRows)
private def box27719_15_gram15_left : Option (Grid 12) := box27719_15_gram15_leftRows.map Grid.ofRows
private theorem box27719_15_gram15_left_eq : splitChild? row27719Orientation.signs box27719_15_gram15_run0 0 0 1 6 (55747005335960) false = box27719_15_gram15_left := by decide +kernel

private def box27719_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram15_run0 0 0 1 6 (55747005335960) true).map Grid.toRows)
private def box27719_15_gram15_right : Option (Grid 12) := box27719_15_gram15_rightRows.map Grid.ofRows
private theorem box27719_15_gram15_right_eq : splitChild? row27719Orientation.signs box27719_15_gram15_run0 0 0 1 6 (55747005335960) true = box27719_15_gram15_right := by decide +kernel

private def box27719_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram15_left.bind (run row27719Orientation.signs 32 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1b081a361b261a05163b9b3a881a6a186b1a5216596a380a3a65386b1ba81a361a051b310531052b681a6a186b165a165a653b162b062b261b061506121606310))).map Grid.toRows)
private def box27719_15_gram16_run0 : Option (Grid 12) := box27719_15_gram16_run0Rows.map Grid.ofRows
private theorem box27719_15_gram16_run0_eq : (box27719_15_gram15_left.bind (run row27719Orientation.signs 32 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1b081a361b261a05163b9b3a881a6a186b1a5216596a380a3a65386b1ba81a361a051b310531052b681a6a186b165a165a653b162b062b261b061506121606310)) = box27719_15_gram16_run0 := by decide +kernel

private def box27719_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram16_run0.bind (run row27719Orientation.signs 32 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1))).map Grid.toRows)
private def box27719_15_gram16_run32 : Option (Grid 12) := box27719_15_gram16_run32Rows.map Grid.ofRows
private theorem box27719_15_gram16_run32_eq : (box27719_15_gram16_run0.bind (run row27719Orientation.signs 32 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1)) = box27719_15_gram16_run32 := by decide +kernel

private def box27719_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram16_run32.bind (run row27719Orientation.signs 16 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162))).map Grid.toRows)
private def box27719_15_gram16_run64 : Option (Grid 12) := box27719_15_gram16_run64Rows.map Grid.ofRows
private theorem box27719_15_gram16_run64_eq : (box27719_15_gram16_run32.bind (run row27719Orientation.signs 16 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162)) = box27719_15_gram16_run64 := by decide +kernel

private theorem box27719_15_gram16_run : box27719_15_gram15_left.bind (run row27719Orientation.signs 80 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1b081a361b261a05163b9b3a881a6a186b1a5216596a380a3a65386b1ba81a361a051b310531052b681a6a186b165a165a653b162b062b261b061506121606310) = box27719_15_gram16_run64 :=
  run_from_eq row27719Orientation.signs 32 48 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1b081a361b261a05163b9b3a881a6a186b1a5216596a380a3a65386b1ba81a361a051b310531052b681a6a186b165a165a653b162b062b261b061506121606310 box27719_15_gram16_run0_eq (run_from_eq row27719Orientation.signs 32 16 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1 box27719_15_gram16_run32_eq (box27719_15_gram16_run64_eq))

def box27719_15_gram16 : Tree 12 := .close 80 0x431043b940b2b062b081b261b42142b021b0b490b31042a7a2b543b240b2b162b062b081b26152613261a4b042b021b0b49042a752b681a6a2b580a3a083b162b06286b180b1b081b2615261a051a4b021b0b49081a6a186b1a580a3b06286b1b081a361b261a05163b9b3a881a6a186b1a5216596a380a3a65386b1ba81a361a051b310531052b681a6a186b165a165a653b162b062b261b061506121606310
private theorem box27719_15_gram16_checked : box27719_15_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram16_run (by decide +kernel)

private def box27719_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram15_right.bind (run row27719Orientation.signs 6 0xa05192b6b16596a3b0625061))).map Grid.toRows)
private def box27719_15_gram17_run0 : Option (Grid 12) := box27719_15_gram17_run0Rows.map Grid.ofRows
private theorem box27719_15_gram17_run0_eq : (box27719_15_gram15_right.bind (run row27719Orientation.signs 6 0xa05192b6b16596a3b0625061)) = box27719_15_gram17_run0 := by decide +kernel

private theorem box27719_15_gram17_run : box27719_15_gram15_right.bind (run row27719Orientation.signs 6 0xa05192b6b16596a3b0625061) = box27719_15_gram17_run0 :=
  box27719_15_gram17_run0_eq

private def box27719_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram17_run0 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram17_left : Option (Grid 12) := box27719_15_gram17_leftRows.map Grid.ofRows
private theorem box27719_15_gram17_left_eq : splitChild? row27719Orientation.signs box27719_15_gram17_run0 0 0 0 6 (153504330869489) false = box27719_15_gram17_left := by decide +kernel

private def box27719_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram17_run0 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram17_right : Option (Grid 12) := box27719_15_gram17_rightRows.map Grid.ofRows
private theorem box27719_15_gram17_right_eq : splitChild? row27719Orientation.signs box27719_15_gram17_run0 0 0 0 6 (153504330869489) true = box27719_15_gram17_right := by decide +kernel

private def box27719_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram17_left.bind (run row27719Orientation.signs 32 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a853b6ba6598b380a38163a65363b9a3b8b3a853b6b361b49063b9a3b8b3a8a2b5b36163b9a3b8b3a852b6a386ba6596a3a653b361b2615261b061a06121606310))).map Grid.toRows)
private def box27719_15_gram18_run0 : Option (Grid 12) := box27719_15_gram18_run0Rows.map Grid.ofRows
private theorem box27719_15_gram18_run0_eq : (box27719_15_gram17_left.bind (run row27719Orientation.signs 32 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a853b6ba6598b380a38163a65363b9a3b8b3a853b6b361b49063b9a3b8b3a8a2b5b36163b9a3b8b3a852b6a386ba6596a3a653b361b2615261b061a06121606310)) = box27719_15_gram18_run0 := by decide +kernel

private def box27719_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram18_run0.bind (run row27719Orientation.signs 32 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a8))).map Grid.toRows)
private def box27719_15_gram18_run32 : Option (Grid 12) := box27719_15_gram18_run32Rows.map Grid.ofRows
private theorem box27719_15_gram18_run32_eq : (box27719_15_gram18_run0.bind (run row27719Orientation.signs 32 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a8)) = box27719_15_gram18_run32 := by decide +kernel

private def box27719_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram18_run32.bind (run row27719Orientation.signs 32 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a8))).map Grid.toRows)
private def box27719_15_gram18_run64 : Option (Grid 12) := box27719_15_gram18_run64Rows.map Grid.ofRows
private theorem box27719_15_gram18_run64_eq : (box27719_15_gram18_run32.bind (run row27719Orientation.signs 32 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a8)) = box27719_15_gram18_run64 := by decide +kernel

private def box27719_15_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram18_run64.bind (run row27719Orientation.signs 21 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8))).map Grid.toRows)
private def box27719_15_gram18_run96 : Option (Grid 12) := box27719_15_gram18_run96Rows.map Grid.ofRows
private theorem box27719_15_gram18_run96_eq : (box27719_15_gram18_run64.bind (run row27719Orientation.signs 21 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8)) = box27719_15_gram18_run96 := by decide +kernel

private theorem box27719_15_gram18_run : box27719_15_gram17_left.bind (run row27719Orientation.signs 117 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a853b6ba6598b380a38163a65363b9a3b8b3a853b6b361b49063b9a3b8b3a8a2b5b36163b9a3b8b3a852b6a386ba6596a3a653b361b2615261b061a06121606310) = box27719_15_gram18_run96 :=
  run_from_eq row27719Orientation.signs 32 85 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a853b6ba6598b380a38163a65363b9a3b8b3a853b6b361b49063b9a3b8b3a8a2b5b36163b9a3b8b3a852b6a386ba6596a3a653b361b2615261b061a06121606310 box27719_15_gram18_run0_eq (run_from_eq row27719Orientation.signs 32 53 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a8 box27719_15_gram18_run32_eq (run_from_eq row27719Orientation.signs 32 21 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a8 box27719_15_gram18_run64_eq (box27719_15_gram18_run96_eq)))

def box27719_15_gram18 : Tree 12 := .close 117 0xb42121b0b490b240b42042a7b0839083a263a653b361326180614031a4b032b0b490431063b943b9a3b8b3a853b6ba6598b380a3b08390838163a65340b286b1b3618061a051503163b9a3b8b3a842a753b6ba6598b38163a65386b1b361a4b042b0b49063b9a3b8b3a853b6ba6580a3b083a08390838163a65343b286b1b361806142b032b0b49063b9a3b8b3a842a753b6ba6598b390838163a65386b1b36132618061a4b063b9b3a853b6ba6598b380a38163a65363b9a3b8b3a853b6b361b49063b9a3b8b3a8a2b5b36163b9a3b8b3a852b6a386ba6596a3a653b361b2615261b061a06121606310
private theorem box27719_15_gram18_checked : box27719_15_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram18_run (by decide +kernel)

private def box27719_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram17_right.bind (run row27719Orientation.signs 9 0xb3a880a3a051a386ba658163a65350616310))).map Grid.toRows)
private def box27719_15_gram19_run0 : Option (Grid 12) := box27719_15_gram19_run0Rows.map Grid.ofRows
private theorem box27719_15_gram19_run0_eq : (box27719_15_gram17_right.bind (run row27719Orientation.signs 9 0xb3a880a3a051a386ba658163a65350616310)) = box27719_15_gram19_run0 := by decide +kernel

private theorem box27719_15_gram19_run : box27719_15_gram17_right.bind (run row27719Orientation.signs 9 0xb3a880a3a051a386ba658163a65350616310) = box27719_15_gram19_run0 :=
  box27719_15_gram19_run0_eq

private def box27719_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram19_run0 0 0 1 6 (66743566215494) false).map Grid.toRows)
private def box27719_15_gram19_left : Option (Grid 12) := box27719_15_gram19_leftRows.map Grid.ofRows
private theorem box27719_15_gram19_left_eq : splitChild? row27719Orientation.signs box27719_15_gram19_run0 0 0 1 6 (66743566215494) false = box27719_15_gram19_left := by decide +kernel

private def box27719_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram19_run0 0 0 1 6 (66743566215494) true).map Grid.toRows)
private def box27719_15_gram19_right : Option (Grid 12) := box27719_15_gram19_rightRows.map Grid.ofRows
private theorem box27719_15_gram19_right_eq : splitChild? row27719Orientation.signs box27719_15_gram19_run0 0 0 1 6 (66743566215494) true = box27719_15_gram19_right := by decide +kernel

private def box27719_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram19_left.bind (run row27719Orientation.signs 32 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b186b1b361b261b0618061a051a4b0b4905310a3b8b3a852b691b6a386ba65b165a165a065a083a1638163a65386b1b3615361b2615261b0618061506121606310))).map Grid.toRows)
private def box27719_15_gram20_run0 : Option (Grid 12) := box27719_15_gram20_run0Rows.map Grid.ofRows
private theorem box27719_15_gram20_run0_eq : (box27719_15_gram19_left.bind (run row27719Orientation.signs 32 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b186b1b361b261b0618061a051a4b0b4905310a3b8b3a852b691b6a386ba65b165a165a065a083a1638163a65386b1b3615361b2615261b0618061506121606310)) = box27719_15_gram20_run0 := by decide +kernel

private def box27719_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram20_run0.bind (run row27719Orientation.signs 32 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b1))).map Grid.toRows)
private def box27719_15_gram20_run32 : Option (Grid 12) := box27719_15_gram20_run32Rows.map Grid.ofRows
private theorem box27719_15_gram20_run32_eq : (box27719_15_gram20_run0.bind (run row27719Orientation.signs 32 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b1)) = box27719_15_gram20_run32 := by decide +kernel

private def box27719_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram20_run32.bind (run row27719Orientation.signs 5 0xb94242b1b2419241b421))).map Grid.toRows)
private def box27719_15_gram20_run64 : Option (Grid 12) := box27719_15_gram20_run64Rows.map Grid.ofRows
private theorem box27719_15_gram20_run64_eq : (box27719_15_gram20_run32.bind (run row27719Orientation.signs 5 0xb94242b1b2419241b421)) = box27719_15_gram20_run64 := by decide +kernel

private theorem box27719_15_gram20_run : box27719_15_gram19_left.bind (run row27719Orientation.signs 69 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b186b1b361b261b0618061a051a4b0b4905310a3b8b3a852b691b6a386ba65b165a165a065a083a1638163a65386b1b3615361b2615261b0618061506121606310) = box27719_15_gram20_run64 :=
  run_from_eq row27719Orientation.signs 32 37 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b186b1b361b261b0618061a051a4b0b4905310a3b8b3a852b691b6a386ba65b165a165a065a083a1638163a65386b1b3615361b2615261b0618061506121606310 box27719_15_gram20_run0_eq (run_from_eq row27719Orientation.signs 32 5 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b1 box27719_15_gram20_run32_eq (box27719_15_gram20_run64_eq))

def box27719_15_gram20 : Tree 12 := .close 69 0xb94242b1b2419241b42192b042b021b0b49042a791b6a2b59683b083908340b242b1b361b26152618061a4b021b0b49063b9b3a842a752b6a2b5ba6598b380a39683a0838163a65398b186b1b361b261b0618061a051a4b0b4905310a3b8b3a852b691b6a386ba65b165a165a065a083a1638163a65386b1b3615361b2615261b0618061506121606310
private theorem box27719_15_gram20_checked : box27719_15_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram20_run (by decide +kernel)

private def box27719_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram19_right.bind (run row27719Orientation.signs 29 0xb42042a7a2b542b140b15261a4b021b0b490b083a083908380b1b361b261b061a051b3a8a386ba65b16598b38163a65386b1b361506121606310))).map Grid.toRows)
private def box27719_15_gram21_run0 : Option (Grid 12) := box27719_15_gram21_run0Rows.map Grid.ofRows
private theorem box27719_15_gram21_run0_eq : (box27719_15_gram19_right.bind (run row27719Orientation.signs 29 0xb42042a7a2b542b140b15261a4b021b0b490b083a083908380b1b361b261b061a051b3a8a386ba65b16598b38163a65386b1b361506121606310)) = box27719_15_gram21_run0 := by decide +kernel

private theorem box27719_15_gram21_run : box27719_15_gram19_right.bind (run row27719Orientation.signs 29 0xb42042a7a2b542b140b15261a4b021b0b490b083a083908380b1b361b261b061a051b3a8a386ba65b16598b38163a65386b1b361506121606310) = box27719_15_gram21_run0 :=
  box27719_15_gram21_run0_eq

def box27719_15_gram21 : Tree 12 := .close 29 0xb42042a7a2b542b140b15261a4b021b0b490b083a083908380b1b361b261b061a051b3a8a386ba65b16598b38163a65386b1b361506121606310
private theorem box27719_15_gram21_checked : box27719_15_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram21_run (by decide +kernel)

def box27719_15_gram19 : Tree 12 := .split 9 0xb3a880a3a051a386ba658163a65350616310 1 6 (66743566215494) box27719_15_gram20 box27719_15_gram21
private theorem box27719_15_gram19_checked : box27719_15_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram19_run box27719_15_gram19_left_eq box27719_15_gram19_right_eq box27719_15_gram20_checked box27719_15_gram21_checked

def box27719_15_gram17 : Tree 12 := .split 6 0xa05192b6b16596a3b0625061 0 6 (153504330869489) box27719_15_gram18 box27719_15_gram19
private theorem box27719_15_gram17_checked : box27719_15_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram17_run box27719_15_gram17_left_eq box27719_15_gram17_right_eq box27719_15_gram18_checked box27719_15_gram19_checked

def box27719_15_gram15 : Tree 12 := .split 1 0xa983 1 6 (55747005335960) box27719_15_gram16 box27719_15_gram17
private theorem box27719_15_gram15_checked : box27719_15_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram15_run box27719_15_gram15_left_eq box27719_15_gram15_right_eq box27719_15_gram16_checked box27719_15_gram17_checked

def box27719_15_gram11 : Tree 12 := .split 8 0xb1a5ba65a653a386a186a165ba616310 0 6 (142265425513499) box27719_15_gram12 box27719_15_gram15
private theorem box27719_15_gram11_checked : box27719_15_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram11_run box27719_15_gram11_left_eq box27719_15_gram11_right_eq box27719_15_gram12_checked box27719_15_gram15_checked

private def box27719_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram10_right.bind (run row27719Orientation.signs 17 0x6481ba6184b964b9b490b41096a3a983a65384b1b061a386a186b165b06550616310))).map Grid.toRows)
private def box27719_15_gram22_run0 : Option (Grid 12) := box27719_15_gram22_run0Rows.map Grid.ofRows
private theorem box27719_15_gram22_run0_eq : (box27719_15_gram10_right.bind (run row27719Orientation.signs 17 0x6481ba6184b964b9b490b41096a3a983a65384b1b061a386a186b165b06550616310)) = box27719_15_gram22_run0 := by decide +kernel

private theorem box27719_15_gram22_run : box27719_15_gram10_right.bind (run row27719Orientation.signs 17 0x6481ba6184b964b9b490b41096a3a983a65384b1b061a386a186b165b06550616310) = box27719_15_gram22_run0 :=
  box27719_15_gram22_run0_eq

private def box27719_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram22_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27719_15_gram22_left : Option (Grid 12) := box27719_15_gram22_leftRows.map Grid.ofRows
private theorem box27719_15_gram22_left_eq : splitChild? row27719Orientation.signs box27719_15_gram22_run0 0 0 0 6 (142265425513499) false = box27719_15_gram22_left := by decide +kernel

private def box27719_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram22_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27719_15_gram22_right : Option (Grid 12) := box27719_15_gram22_rightRows.map Grid.ofRows
private theorem box27719_15_gram22_right_eq : splitChild? row27719Orientation.signs box27719_15_gram22_run0 0 0 0 6 (142265425513499) true = box27719_15_gram22_right := by decide +kernel

private def box27719_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram22_left.bind (run row27719Orientation.signs 6 0x96a3ba65b3655263a6536310))).map Grid.toRows)
private def box27719_15_gram23_run0 : Option (Grid 12) := box27719_15_gram23_run0Rows.map Grid.ofRows
private theorem box27719_15_gram23_run0_eq : (box27719_15_gram22_left.bind (run row27719Orientation.signs 6 0x96a3ba65b3655263a6536310)) = box27719_15_gram23_run0 := by decide +kernel

private theorem box27719_15_gram23_run : box27719_15_gram22_left.bind (run row27719Orientation.signs 6 0x96a3ba65b3655263a6536310) = box27719_15_gram23_run0 :=
  box27719_15_gram23_run0_eq

private def box27719_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram23_run0 0 0 1 6 (99733248854096) false).map Grid.toRows)
private def box27719_15_gram23_left : Option (Grid 12) := box27719_15_gram23_leftRows.map Grid.ofRows
private theorem box27719_15_gram23_left_eq : splitChild? row27719Orientation.signs box27719_15_gram23_run0 0 0 1 6 (99733248854096) false = box27719_15_gram23_left := by decide +kernel

private def box27719_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram23_run0 0 0 1 6 (99733248854096) true).map Grid.toRows)
private def box27719_15_gram23_right : Option (Grid 12) := box27719_15_gram23_rightRows.map Grid.ofRows
private theorem box27719_15_gram23_right_eq : splitChild? row27719Orientation.signs box27719_15_gram23_run0 0 0 1 6 (99733248854096) true = box27719_15_gram23_right := by decide +kernel

private def box27719_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram23_left.bind (run row27719Orientation.signs 15 0x106363b1b36163b9b3a8a38686b1b36163b9b3a8ba65b165a653b3616310))).map Grid.toRows)
private def box27719_15_gram24_run0 : Option (Grid 12) := box27719_15_gram24_run0Rows.map Grid.ofRows
private theorem box27719_15_gram24_run0_eq : (box27719_15_gram23_left.bind (run row27719Orientation.signs 15 0x106363b1b36163b9b3a8a38686b1b36163b9b3a8ba65b165a653b3616310)) = box27719_15_gram24_run0 := by decide +kernel

private theorem box27719_15_gram24_run : box27719_15_gram23_left.bind (run row27719Orientation.signs 15 0x106363b1b36163b9b3a8a38686b1b36163b9b3a8ba65b165a653b3616310) = box27719_15_gram24_run0 :=
  box27719_15_gram24_run0_eq

def box27719_15_gram24 : Tree 12 := .close 15 0x106363b1b36163b9b3a8a38686b1b36163b9b3a8ba65b165a653b3616310
private theorem box27719_15_gram24_checked : box27719_15_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram24_run (by decide +kernel)

private def box27719_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram23_right.bind (run row27719Orientation.signs 31 0x604242b160b140b1b031b3a842a7a463a26364b143b1b490b31063b943b9a3b8b3a8a386b08386b1b0618061b321325063b9b3a8b165b261526150612160))).map Grid.toRows)
private def box27719_15_gram25_run0 : Option (Grid 12) := box27719_15_gram25_run0Rows.map Grid.ofRows
private theorem box27719_15_gram25_run0_eq : (box27719_15_gram23_right.bind (run row27719Orientation.signs 31 0x604242b160b140b1b031b3a842a7a463a26364b143b1b490b31063b943b9a3b8b3a8a386b08386b1b0618061b321325063b9b3a8b165b261526150612160)) = box27719_15_gram25_run0 := by decide +kernel

private theorem box27719_15_gram25_run : box27719_15_gram23_right.bind (run row27719Orientation.signs 31 0x604242b160b140b1b031b3a842a7a463a26364b143b1b490b31063b943b9a3b8b3a8a386b08386b1b0618061b321325063b9b3a8b165b261526150612160) = box27719_15_gram25_run0 :=
  box27719_15_gram25_run0_eq

def box27719_15_gram25 : Tree 12 := .close 31 0x604242b160b140b1b031b3a842a7a463a26364b143b1b490b31063b943b9a3b8b3a8a386b08386b1b0618061b321325063b9b3a8b165b261526150612160
private theorem box27719_15_gram25_checked : box27719_15_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram25_run (by decide +kernel)

def box27719_15_gram23 : Tree 12 := .split 6 0x96a3ba65b3655263a6536310 1 6 (99733248854096) box27719_15_gram24 box27719_15_gram25
private theorem box27719_15_gram23_checked : box27719_15_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram23_run box27719_15_gram23_left_eq box27719_15_gram23_right_eq box27719_15_gram24_checked box27719_15_gram25_checked

private def box27719_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram22_right.bind (run row27719Orientation.signs 2 0xba61a165))).map Grid.toRows)
private def box27719_15_gram26_run0 : Option (Grid 12) := box27719_15_gram26_run0Rows.map Grid.ofRows
private theorem box27719_15_gram26_run0_eq : (box27719_15_gram22_right.bind (run row27719Orientation.signs 2 0xba61a165)) = box27719_15_gram26_run0 := by decide +kernel

private theorem box27719_15_gram26_run : box27719_15_gram22_right.bind (run row27719Orientation.signs 2 0xba61a165) = box27719_15_gram26_run0 :=
  box27719_15_gram26_run0_eq

private def box27719_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram26_run0 0 0 1 6 (99733248854096) false).map Grid.toRows)
private def box27719_15_gram26_left : Option (Grid 12) := box27719_15_gram26_leftRows.map Grid.ofRows
private theorem box27719_15_gram26_left_eq : splitChild? row27719Orientation.signs box27719_15_gram26_run0 0 0 1 6 (99733248854096) false = box27719_15_gram26_left := by decide +kernel

private def box27719_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram26_run0 0 0 1 6 (99733248854096) true).map Grid.toRows)
private def box27719_15_gram26_right : Option (Grid 12) := box27719_15_gram26_rightRows.map Grid.ofRows
private theorem box27719_15_gram26_right_eq : splitChild? row27719Orientation.signs box27719_15_gram26_run0 0 0 1 6 (99733248854096) true = box27719_15_gram26_right := by decide +kernel

private def box27719_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram26_left.bind (run row27719Orientation.signs 2 0x86b1b165))).map Grid.toRows)
private def box27719_15_gram27_run0 : Option (Grid 12) := box27719_15_gram27_run0Rows.map Grid.ofRows
private theorem box27719_15_gram27_run0_eq : (box27719_15_gram26_left.bind (run row27719Orientation.signs 2 0x86b1b165)) = box27719_15_gram27_run0 := by decide +kernel

private theorem box27719_15_gram27_run : box27719_15_gram26_left.bind (run row27719Orientation.signs 2 0x86b1b165) = box27719_15_gram27_run0 :=
  box27719_15_gram27_run0_eq

private def box27719_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram27_run0 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram27_left : Option (Grid 12) := box27719_15_gram27_leftRows.map Grid.ofRows
private theorem box27719_15_gram27_left_eq : splitChild? row27719Orientation.signs box27719_15_gram27_run0 0 0 0 6 (153504330869489) false = box27719_15_gram27_left := by decide +kernel

private def box27719_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram27_run0 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram27_right : Option (Grid 12) := box27719_15_gram27_rightRows.map Grid.ofRows
private theorem box27719_15_gram27_right_eq : splitChild? row27719Orientation.signs box27719_15_gram27_run0 0 0 0 6 (153504330869489) true = box27719_15_gram27_right := by decide +kernel

private def box27719_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram27_left.bind (run row27719Orientation.signs 32 0x42a7a493a983a26343b042b032b0b49063b943b9a9b8a3b8b3a8a6b598b3ba8396839083b261403143b021b0b31043b9a3b898b3b031b32132b0b310b3a8a386ba65a653b2613261b061806121606310))).map Grid.toRows)
private def box27719_15_gram28_run0 : Option (Grid 12) := box27719_15_gram28_run0Rows.map Grid.ofRows
private theorem box27719_15_gram28_run0_eq : (box27719_15_gram27_left.bind (run row27719Orientation.signs 32 0x42a7a493a983a26343b042b032b0b49063b943b9a9b8a3b8b3a8a6b598b3ba8396839083b261403143b021b0b31043b9a3b898b3b031b32132b0b310b3a8a386ba65a653b2613261b061806121606310)) = box27719_15_gram28_run0 := by decide +kernel

private def box27719_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram28_run0.bind (run row27719Orientation.signs 8 0x42a7a493a983a26343b042b032b0b490))).map Grid.toRows)
private def box27719_15_gram28_run32 : Option (Grid 12) := box27719_15_gram28_run32Rows.map Grid.ofRows
private theorem box27719_15_gram28_run32_eq : (box27719_15_gram28_run0.bind (run row27719Orientation.signs 8 0x42a7a493a983a26343b042b032b0b490)) = box27719_15_gram28_run32 := by decide +kernel

private theorem box27719_15_gram28_run : box27719_15_gram27_left.bind (run row27719Orientation.signs 40 0x42a7a493a983a26343b042b032b0b49063b943b9a9b8a3b8b3a8a6b598b3ba8396839083b261403143b021b0b31043b9a3b898b3b031b32132b0b310b3a8a386ba65a653b2613261b061806121606310) = box27719_15_gram28_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0x42a7a493a983a26343b042b032b0b49063b943b9a9b8a3b8b3a8a6b598b3ba8396839083b261403143b021b0b31043b9a3b898b3b031b32132b0b310b3a8a386ba65a653b2613261b061806121606310 box27719_15_gram28_run0_eq (box27719_15_gram28_run32_eq)

def box27719_15_gram28 : Tree 12 := .close 40 0x42a7a493a983a26343b042b032b0b49063b943b9a9b8a3b8b3a8a6b598b3ba8396839083b261403143b021b0b31043b9a3b898b3b031b32132b0b310b3a8a386ba65a653b2613261b061806121606310
private theorem box27719_15_gram28_checked : box27719_15_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram28_run (by decide +kernel)

private theorem box27719_15_gram29_run : box27719_15_gram27_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram27_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram27_right

private def box27719_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram27_right 0 0 1 6 (88736687974562) false).map Grid.toRows)
private def box27719_15_gram29_left : Option (Grid 12) := box27719_15_gram29_leftRows.map Grid.ofRows
private theorem box27719_15_gram29_left_eq : splitChild? row27719Orientation.signs box27719_15_gram27_right 0 0 1 6 (88736687974562) false = box27719_15_gram29_left := by decide +kernel

private def box27719_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram27_right 0 0 1 6 (88736687974562) true).map Grid.toRows)
private def box27719_15_gram29_right : Option (Grid 12) := box27719_15_gram29_rightRows.map Grid.ofRows
private theorem box27719_15_gram29_right_eq : splitChild? row27719Orientation.signs box27719_15_gram27_right 0 0 1 6 (88736687974562) true = box27719_15_gram29_right := by decide +kernel

private def box27719_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram29_left.bind (run row27719Orientation.signs 30 0xb42042a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261403143b021b0b49043b9a3b8b3a8a386ba65b1658163a65340b1b361b06121606310))).map Grid.toRows)
private def box27719_15_gram30_run0 : Option (Grid 12) := box27719_15_gram30_run0Rows.map Grid.ofRows
private theorem box27719_15_gram30_run0_eq : (box27719_15_gram29_left.bind (run row27719Orientation.signs 30 0xb42042a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261403143b021b0b49043b9a3b8b3a8a386ba65b1658163a65340b1b361b06121606310)) = box27719_15_gram30_run0 := by decide +kernel

private theorem box27719_15_gram30_run : box27719_15_gram29_left.bind (run row27719Orientation.signs 30 0xb42042a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261403143b021b0b49043b9a3b8b3a8a386ba65b1658163a65340b1b361b06121606310) = box27719_15_gram30_run0 :=
  box27719_15_gram30_run0_eq

def box27719_15_gram30 : Tree 12 := .close 30 0xb42042a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261403143b021b0b49043b9a3b8b3a8a386ba65b1658163a65340b1b361b06121606310
private theorem box27719_15_gram30_checked : box27719_15_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram30_run (by decide +kernel)

private def box27719_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram29_right.bind (run row27719Orientation.signs 22 0x42a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261b490b3a8a386ba65b1658163a653b06121606310))).map Grid.toRows)
private def box27719_15_gram31_run0 : Option (Grid 12) := box27719_15_gram31_run0Rows.map Grid.ofRows
private theorem box27719_15_gram31_run0_eq : (box27719_15_gram29_right.bind (run row27719Orientation.signs 22 0x42a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261b490b3a8a386ba65b1658163a653b06121606310)) = box27719_15_gram31_run0 := by decide +kernel

private theorem box27719_15_gram31_run : box27719_15_gram29_right.bind (run row27719Orientation.signs 22 0x42a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261b490b3a8a386ba65b1658163a653b06121606310) = box27719_15_gram31_run0 :=
  box27719_15_gram31_run0_eq

def box27719_15_gram31 : Tree 12 := .close 22 0x42a7a486a6b5a2b5ba8386b184b164b142b1b361b2615261b490b3a8a386ba65b1658163a653b06121606310
private theorem box27719_15_gram31_checked : box27719_15_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram31_run (by decide +kernel)

def box27719_15_gram29 : Tree 12 := .split 0 0x0 1 6 (88736687974562) box27719_15_gram30 box27719_15_gram31
private theorem box27719_15_gram29_checked : box27719_15_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram29_run box27719_15_gram29_left_eq box27719_15_gram29_right_eq box27719_15_gram30_checked box27719_15_gram31_checked

def box27719_15_gram27 : Tree 12 := .split 2 0x86b1b165 0 6 (153504330869489) box27719_15_gram28 box27719_15_gram29
private theorem box27719_15_gram27_checked : box27719_15_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram27_run box27719_15_gram27_left_eq box27719_15_gram27_right_eq box27719_15_gram28_checked box27719_15_gram29_checked

private def box27719_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram26_right.bind (run row27719Orientation.signs 14 0xa98386b184b164b140b1b061a051b490a386b165b065a65350616310))).map Grid.toRows)
private def box27719_15_gram32_run0 : Option (Grid 12) := box27719_15_gram32_run0Rows.map Grid.ofRows
private theorem box27719_15_gram32_run0_eq : (box27719_15_gram26_right.bind (run row27719Orientation.signs 14 0xa98386b184b164b140b1b061a051b490a386b165b065a65350616310)) = box27719_15_gram32_run0 := by decide +kernel

private theorem box27719_15_gram32_run : box27719_15_gram26_right.bind (run row27719Orientation.signs 14 0xa98386b184b164b140b1b061a051b490a386b165b065a65350616310) = box27719_15_gram32_run0 :=
  box27719_15_gram32_run0_eq

private def box27719_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram32_run0 0 0 0 6 (153504330869489) false).map Grid.toRows)
private def box27719_15_gram32_left : Option (Grid 12) := box27719_15_gram32_leftRows.map Grid.ofRows
private theorem box27719_15_gram32_left_eq : splitChild? row27719Orientation.signs box27719_15_gram32_run0 0 0 0 6 (153504330869489) false = box27719_15_gram32_left := by decide +kernel

private def box27719_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram32_run0 0 0 0 6 (153504330869489) true).map Grid.toRows)
private def box27719_15_gram32_right : Option (Grid 12) := box27719_15_gram32_rightRows.map Grid.ofRows
private theorem box27719_15_gram32_right_eq : splitChild? row27719Orientation.signs box27719_15_gram32_run0 0 0 0 6 (153504330869489) true = box27719_15_gram32_right := by decide +kernel

private def box27719_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram32_left.bind (run row27719Orientation.signs 22 0x642042a7a463406264b142b1403143b942a7a486a26384b1b321b4904310321040b14361b261b06121606310))).map Grid.toRows)
private def box27719_15_gram33_run0 : Option (Grid 12) := box27719_15_gram33_run0Rows.map Grid.ofRows
private theorem box27719_15_gram33_run0_eq : (box27719_15_gram32_left.bind (run row27719Orientation.signs 22 0x642042a7a463406264b142b1403143b942a7a486a26384b1b321b4904310321040b14361b261b06121606310)) = box27719_15_gram33_run0 := by decide +kernel

private theorem box27719_15_gram33_run : box27719_15_gram32_left.bind (run row27719Orientation.signs 22 0x642042a7a463406264b142b1403143b942a7a486a26384b1b321b4904310321040b14361b261b06121606310) = box27719_15_gram33_run0 :=
  box27719_15_gram33_run0_eq

def box27719_15_gram33 : Tree 12 := .close 22 0x642042a7a463406264b142b1403143b942a7a486a26384b1b321b4904310321040b14361b261b06121606310
private theorem box27719_15_gram33_checked : box27719_15_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram33_run (by decide +kernel)

private def box27719_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram32_right.bind (run row27719Orientation.signs 32 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a8876440627642403143b9a3b842a7a486b764a263a063a953a053764284b164b142b143b0b4903250b3105310b3a842a7a486a386a2b5ba655263a653b2615261b061506121606310))).map Grid.toRows)
private def box27719_15_gram34_run0 : Option (Grid 12) := box27719_15_gram34_run0Rows.map Grid.ofRows
private theorem box27719_15_gram34_run0_eq : (box27719_15_gram32_right.bind (run row27719Orientation.signs 32 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a8876440627642403143b9a3b842a7a486b764a263a063a953a053764284b164b142b143b0b4903250b3105310b3a842a7a486a386a2b5ba655263a653b2615261b061506121606310)) = box27719_15_gram34_run0 := by decide +kernel

private def box27719_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram34_run0.bind (run row27719Orientation.signs 32 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a88764406276424031))).map Grid.toRows)
private def box27719_15_gram34_run32 : Option (Grid 12) := box27719_15_gram34_run32Rows.map Grid.ofRows
private theorem box27719_15_gram34_run32_eq : (box27719_15_gram34_run0.bind (run row27719Orientation.signs 32 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a88764406276424031)) = box27719_15_gram34_run32 := by decide +kernel

private def box27719_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram34_run32.bind (run row27719Orientation.signs 32 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b1))).map Grid.toRows)
private def box27719_15_gram34_run64 : Option (Grid 12) := box27719_15_gram34_run64Rows.map Grid.ofRows
private theorem box27719_15_gram34_run64_eq : (box27719_15_gram34_run32.bind (run row27719Orientation.signs 32 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b1)) = box27719_15_gram34_run64 := by decide +kernel

private def box27719_15_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram34_run64.bind (run row27719Orientation.signs 11 0xb0a4a074a4637062406264b142b14031b490a4706470))).map Grid.toRows)
private def box27719_15_gram34_run96 : Option (Grid 12) := box27719_15_gram34_run96Rows.map Grid.ofRows
private theorem box27719_15_gram34_run96_eq : (box27719_15_gram34_run64.bind (run row27719Orientation.signs 11 0xb0a4a074a4637062406264b142b14031b490a4706470)) = box27719_15_gram34_run96 := by decide +kernel

private theorem box27719_15_gram34_run : box27719_15_gram32_right.bind (run row27719Orientation.signs 107 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a8876440627642403143b9a3b842a7a486b764a263a063a953a053764284b164b142b143b0b4903250b3105310b3a842a7a486a386a2b5ba655263a653b2615261b061506121606310) = box27719_15_gram34_run96 :=
  run_from_eq row27719Orientation.signs 32 75 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a8876440627642403143b9a3b842a7a486b764a263a063a953a053764284b164b142b143b0b4903250b3105310b3a842a7a486a386a2b5ba655263a653b2615261b061506121606310 box27719_15_gram34_run0_eq (run_from_eq row27719Orientation.signs 32 43 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a88764406276424031 box27719_15_gram34_run32_eq (run_from_eq row27719Orientation.signs 32 11 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b1 box27719_15_gram34_run64_eq (box27719_15_gram34_run96_eq)))

def box27719_15_gram34 : Tree 12 := .close 107 0xb0a4a074a4637062406264b142b14031b490a47064707640431043b9a3b842a7a486a09576a390a3a0738463a47270624062b34173a0b490a9709740431042a7a48697b4a274736476a3846370624062764284b164b142b17341b490431042a7a48671b4736476a34062b742764284b164b142b1b49042a7a48673644062764284b164b142b14031b490431073a8876440627642403143b9a3b842a7a486b764a263a063a953a053764284b164b142b143b0b4903250b3105310b3a842a7a486a386a2b5ba655263a653b2615261b061506121606310
private theorem box27719_15_gram34_checked : box27719_15_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram34_run (by decide +kernel)

def box27719_15_gram32 : Tree 12 := .split 14 0xa98386b184b164b140b1b061a051b490a386b165b065a65350616310 0 6 (153504330869489) box27719_15_gram33 box27719_15_gram34
private theorem box27719_15_gram32_checked : box27719_15_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram32_run box27719_15_gram32_left_eq box27719_15_gram32_right_eq box27719_15_gram33_checked box27719_15_gram34_checked

def box27719_15_gram26 : Tree 12 := .split 2 0xba61a165 1 6 (99733248854096) box27719_15_gram27 box27719_15_gram32
private theorem box27719_15_gram26_checked : box27719_15_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram26_run box27719_15_gram26_left_eq box27719_15_gram26_right_eq box27719_15_gram27_checked box27719_15_gram32_checked

def box27719_15_gram22 : Tree 12 := .split 17 0x6481ba6184b964b9b490b41096a3a983a65384b1b061a386a186b165b06550616310 0 6 (142265425513499) box27719_15_gram23 box27719_15_gram26
private theorem box27719_15_gram22_checked : box27719_15_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram22_run box27719_15_gram22_left_eq box27719_15_gram22_right_eq box27719_15_gram23_checked box27719_15_gram26_checked

def box27719_15_gram10 : Tree 12 := .split 0 0x0 1 6 (77740127095028) box27719_15_gram11 box27719_15_gram22
theorem box27719_15_gram10_checked : box27719_15_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram10_run box27719_15_gram10_left_eq box27719_15_gram10_right_eq box27719_15_gram11_checked box27719_15_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
