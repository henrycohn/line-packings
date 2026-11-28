module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10.Bounds

/-! # Gram checks for row 27719 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram8_left.bind (run row27719Orientation.signs 1 0xa165))).map Grid.toRows)
private def box27719_10_gram9_run0 : Option (Grid 12) := box27719_10_gram9_run0Rows.map Grid.ofRows
private theorem box27719_10_gram9_run0_eq : (box27719_10_gram8_left.bind (run row27719Orientation.signs 1 0xa165)) = box27719_10_gram9_run0 := by decide +kernel

private theorem box27719_10_gram9_run : box27719_10_gram8_left.bind (run row27719Orientation.signs 1 0xa165) = box27719_10_gram9_run0 :=
  box27719_10_gram9_run0_eq

private def box27719_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram9_run0 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27719_10_gram9_left : Option (Grid 12) := box27719_10_gram9_leftRows.map Grid.ofRows
private theorem box27719_10_gram9_left_eq : splitChild? row27719Orientation.signs box27719_10_gram9_run0 0 0 0 6 (161990188302143) false = box27719_10_gram9_left := by decide +kernel

private def box27719_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram9_run0 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27719_10_gram9_right : Option (Grid 12) := box27719_10_gram9_rightRows.map Grid.ofRows
private theorem box27719_10_gram9_right_eq : splitChild? row27719Orientation.signs box27719_10_gram9_run0 0 0 0 6 (161990188302143) true = box27719_10_gram9_right := by decide +kernel

private theorem box27719_10_gram10_run : box27719_10_gram9_left.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram9_left :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram9_left

private def box27719_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram9_left 0 0 1 6 (73411554828950) false).map Grid.toRows)
private def box27719_10_gram10_left : Option (Grid 12) := box27719_10_gram10_leftRows.map Grid.ofRows
private theorem box27719_10_gram10_left_eq : splitChild? row27719Orientation.signs box27719_10_gram9_left 0 0 1 6 (73411554828950) false = box27719_10_gram10_left := by decide +kernel

private def box27719_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram9_left 0 0 1 6 (73411554828950) true).map Grid.toRows)
private def box27719_10_gram10_right : Option (Grid 12) := box27719_10_gram10_rightRows.map Grid.ofRows
private theorem box27719_10_gram10_right_eq : splitChild? row27719Orientation.signs box27719_10_gram9_left 0 0 1 6 (73411554828950) true = box27719_10_gram10_right := by decide +kernel

private def box27719_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310))).map Grid.toRows)
private def box27719_10_gram11_run0 : Option (Grid 12) := box27719_10_gram11_run0Rows.map Grid.ofRows
private theorem box27719_10_gram11_run0_eq : (box27719_10_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310)) = box27719_10_gram11_run0 := by decide +kernel

private theorem box27719_10_gram11_run : box27719_10_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310) = box27719_10_gram11_run0 :=
  box27719_10_gram11_run0_eq

private def box27719_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram11_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27719_10_gram11_left : Option (Grid 12) := box27719_10_gram11_leftRows.map Grid.ofRows
private theorem box27719_10_gram11_left_eq : splitChild? row27719Orientation.signs box27719_10_gram11_run0 0 0 0 6 (139059443395827) false = box27719_10_gram11_left := by decide +kernel

private def box27719_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram11_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27719_10_gram11_right : Option (Grid 12) := box27719_10_gram11_rightRows.map Grid.ofRows
private theorem box27719_10_gram11_right_eq : splitChild? row27719Orientation.signs box27719_10_gram11_run0 0 0 0 6 (139059443395827) true = box27719_10_gram11_right := by decide +kernel

private def box27719_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_10_gram12_run0 : Option (Grid 12) := box27719_10_gram12_run0Rows.map Grid.ofRows
private theorem box27719_10_gram12_run0_eq : (box27719_10_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310)) = box27719_10_gram12_run0 := by decide +kernel

private theorem box27719_10_gram12_run : box27719_10_gram11_left.bind (run row27719Orientation.signs 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310) = box27719_10_gram12_run0 :=
  box27719_10_gram12_run0_eq

def box27719_10_gram12 : Tree 12 := .close 10 0x613063b9b36563b9b3a8b3a5ba6596a3a6536310
private theorem box27719_10_gram12_checked : box27719_10_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram12_run (by decide +kernel)

private def box27719_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram11_right.bind (run row27719Orientation.signs 6 0x52b6a386a653b26121606310))).map Grid.toRows)
private def box27719_10_gram13_run0 : Option (Grid 12) := box27719_10_gram13_run0Rows.map Grid.ofRows
private theorem box27719_10_gram13_run0_eq : (box27719_10_gram11_right.bind (run row27719Orientation.signs 6 0x52b6a386a653b26121606310)) = box27719_10_gram13_run0 := by decide +kernel

private theorem box27719_10_gram13_run : box27719_10_gram11_right.bind (run row27719Orientation.signs 6 0x52b6a386a653b26121606310) = box27719_10_gram13_run0 :=
  box27719_10_gram13_run0_eq

private def box27719_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram13_run0 0 0 1 6 (51004867614646) false).map Grid.toRows)
private def box27719_10_gram13_left : Option (Grid 12) := box27719_10_gram13_leftRows.map Grid.ofRows
private theorem box27719_10_gram13_left_eq : splitChild? row27719Orientation.signs box27719_10_gram13_run0 0 0 1 6 (51004867614646) false = box27719_10_gram13_left := by decide +kernel

private def box27719_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram13_run0 0 0 1 6 (51004867614646) true).map Grid.toRows)
private def box27719_10_gram13_right : Option (Grid 12) := box27719_10_gram13_rightRows.map Grid.ofRows
private theorem box27719_10_gram13_right_eq : splitChild? row27719Orientation.signs box27719_10_gram13_run0 0 0 1 6 (51004867614646) true = box27719_10_gram13_right := by decide +kernel

private def box27719_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram13_left.bind (run row27719Orientation.signs 32 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3a653b162b06286b1b2615261b061a0519631b321a4b0b4905310321052b691b681a6a186b165a1652165a06596a3a083b162b062b261b0618061506121606310))).map Grid.toRows)
private def box27719_10_gram14_run0 : Option (Grid 12) := box27719_10_gram14_run0Rows.map Grid.ofRows
private theorem box27719_10_gram14_run0_eq : (box27719_10_gram13_left.bind (run row27719Orientation.signs 32 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3a653b162b06286b1b2615261b061a0519631b321a4b0b4905310321052b691b681a6a186b165a1652165a06596a3a083b162b062b261b0618061506121606310)) = box27719_10_gram14_run0 := by decide +kernel

private def box27719_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram14_run0.bind (run row27719Orientation.signs 27 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3))).map Grid.toRows)
private def box27719_10_gram14_run32 : Option (Grid 12) := box27719_10_gram14_run32Rows.map Grid.ofRows
private theorem box27719_10_gram14_run32_eq : (box27719_10_gram14_run0.bind (run row27719Orientation.signs 27 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3)) = box27719_10_gram14_run32 := by decide +kernel

private theorem box27719_10_gram14_run : box27719_10_gram13_left.bind (run row27719Orientation.signs 59 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3a653b162b06286b1b2615261b061a0519631b321a4b0b4905310321052b691b681a6a186b165a1652165a06596a3a083b162b062b261b0618061506121606310) = box27719_10_gram14_run32 :=
  run_from_eq row27719Orientation.signs 32 27 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3a653b162b06286b1b2615261b061a0519631b321a4b0b4905310321052b691b681a6a186b165a1652165a06596a3a083b162b062b261b0618061506121606310 box27719_10_gram14_run0_eq (box27719_10_gram14_run32_eq)

def box27719_10_gram14 : Tree 12 := .close 59 0xb42142b021b0b490b24042a7a2b5ba65a65340b2b162b062b0815361b261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216580a3a653b162b06286b1b2615261b061a0519631b321a4b0b4905310321052b691b681a6a186b165a1652165a06596a3a083b162b062b261b0618061506121606310
private theorem box27719_10_gram14_checked : box27719_10_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram14_run (by decide +kernel)

private def box27719_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram13_right.bind (run row27719Orientation.signs 32 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0b490a3b842a752b6a2b586b143b1b361b261b061a051a9b0a4b0b49063b9b3a852b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310))).map Grid.toRows)
private def box27719_10_gram15_run0 : Option (Grid 12) := box27719_10_gram15_run0Rows.map Grid.ofRows
private theorem box27719_10_gram15_run0_eq : (box27719_10_gram13_right.bind (run row27719Orientation.signs 32 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0b490a3b842a752b6a2b586b143b1b361b261b061a051a9b0a4b0b49063b9b3a852b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310)) = box27719_10_gram15_run0 := by decide +kernel

private def box27719_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram15_run0.bind (run row27719Orientation.signs 15 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0))).map Grid.toRows)
private def box27719_10_gram15_run32 : Option (Grid 12) := box27719_10_gram15_run32Rows.map Grid.ofRows
private theorem box27719_10_gram15_run32_eq : (box27719_10_gram15_run0.bind (run row27719Orientation.signs 15 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0)) = box27719_10_gram15_run32 := by decide +kernel

private theorem box27719_10_gram15_run : box27719_10_gram13_right.bind (run row27719Orientation.signs 47 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0b490a3b842a752b6a2b586b143b1b361b261b061a051a9b0a4b0b49063b9b3a852b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310) = box27719_10_gram15_run32 :=
  run_from_eq row27719Orientation.signs 32 15 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0b490a3b842a752b6a2b586b143b1b361b261b061a051a9b0a4b0b49063b9b3a852b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310 box27719_10_gram15_run0_eq (box27719_10_gram15_run32_eq)

def box27719_10_gram15 : Tree 12 := .close 47 0x431043b940b2b361b42163b942a7a490a940a2b5a083a953a472806142b0b490a3b842a752b6a2b586b143b1b361b261b061a051a9b0a4b0b49063b9b3a852b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310
private theorem box27719_10_gram15_checked : box27719_10_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram15_run (by decide +kernel)

def box27719_10_gram13 : Tree 12 := .split 6 0x52b6a386a653b26121606310 1 6 (51004867614646) box27719_10_gram14 box27719_10_gram15
private theorem box27719_10_gram13_checked : box27719_10_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram13_run box27719_10_gram13_left_eq box27719_10_gram13_right_eq box27719_10_gram14_checked box27719_10_gram15_checked

def box27719_10_gram11 : Tree 12 := .split 9 0xb1a5ba65a983a653a386a186a165ba616310 0 6 (139059443395827) box27719_10_gram12 box27719_10_gram13
private theorem box27719_10_gram11_checked : box27719_10_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram11_run box27719_10_gram11_left_eq box27719_10_gram11_right_eq box27719_10_gram12_checked box27719_10_gram13_checked

private def box27719_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram10_right.bind (run row27719Orientation.signs 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310))).map Grid.toRows)
private def box27719_10_gram16_run0 : Option (Grid 12) := box27719_10_gram16_run0Rows.map Grid.ofRows
private theorem box27719_10_gram16_run0_eq : (box27719_10_gram10_right.bind (run row27719Orientation.signs 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310)) = box27719_10_gram16_run0 := by decide +kernel

private theorem box27719_10_gram16_run : box27719_10_gram10_right.bind (run row27719Orientation.signs 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310) = box27719_10_gram16_run0 :=
  box27719_10_gram16_run0_eq

private def box27719_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram16_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27719_10_gram16_left : Option (Grid 12) := box27719_10_gram16_leftRows.map Grid.ofRows
private theorem box27719_10_gram16_left_eq : splitChild? row27719Orientation.signs box27719_10_gram16_run0 0 0 0 6 (139059443395827) false = box27719_10_gram16_left := by decide +kernel

private def box27719_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram16_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27719_10_gram16_right : Option (Grid 12) := box27719_10_gram16_rightRows.map Grid.ofRows
private theorem box27719_10_gram16_right_eq : splitChild? row27719Orientation.signs box27719_10_gram16_run0 0 0 0 6 (139059443395827) true = box27719_10_gram16_right := by decide +kernel

private def box27719_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram16_left.bind (run row27719Orientation.signs 30 0x10b3b061b031613063b9b3a8ba65b365b165b083a653613063b9a3b8b3a853b6a386b365806163b9b3a8a386b36563b9b3a8ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_10_gram17_run0 : Option (Grid 12) := box27719_10_gram17_run0Rows.map Grid.ofRows
private theorem box27719_10_gram17_run0_eq : (box27719_10_gram16_left.bind (run row27719Orientation.signs 30 0x10b3b061b031613063b9b3a8ba65b365b165b083a653613063b9a3b8b3a853b6a386b365806163b9b3a8a386b36563b9b3a8ba65b36596a3a6536310)) = box27719_10_gram17_run0 := by decide +kernel

private theorem box27719_10_gram17_run : box27719_10_gram16_left.bind (run row27719Orientation.signs 30 0x10b3b061b031613063b9b3a8ba65b365b165b083a653613063b9a3b8b3a853b6a386b365806163b9b3a8a386b36563b9b3a8ba65b36596a3a6536310) = box27719_10_gram17_run0 :=
  box27719_10_gram17_run0_eq

def box27719_10_gram17 : Tree 12 := .close 30 0x10b3b061b031613063b9b3a8ba65b365b165b083a653613063b9a3b8b3a853b6a386b365806163b9b3a8a386b36563b9b3a8ba65b36596a3a6536310
private theorem box27719_10_gram17_checked : box27719_10_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram17_run (by decide +kernel)

private def box27719_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram16_right.bind (run row27719Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27719_10_gram18_run0 : Option (Grid 12) := box27719_10_gram18_run0Rows.map Grid.ofRows
private theorem box27719_10_gram18_run0_eq : (box27719_10_gram16_right.bind (run row27719Orientation.signs 1 0x84b1)) = box27719_10_gram18_run0 := by decide +kernel

private theorem box27719_10_gram18_run : box27719_10_gram16_right.bind (run row27719Orientation.signs 1 0x84b1) = box27719_10_gram18_run0 :=
  box27719_10_gram18_run0_eq

private def box27719_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram18_run0 0 0 1 6 (95818242043254) false).map Grid.toRows)
private def box27719_10_gram18_left : Option (Grid 12) := box27719_10_gram18_leftRows.map Grid.ofRows
private theorem box27719_10_gram18_left_eq : splitChild? row27719Orientation.signs box27719_10_gram18_run0 0 0 1 6 (95818242043254) false = box27719_10_gram18_left := by decide +kernel

private def box27719_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram18_run0 0 0 1 6 (95818242043254) true).map Grid.toRows)
private def box27719_10_gram18_right : Option (Grid 12) := box27719_10_gram18_rightRows.map Grid.ofRows
private theorem box27719_10_gram18_right_eq : splitChild? row27719Orientation.signs box27719_10_gram18_run0 0 0 1 6 (95818242043254) true = box27719_10_gram18_right := by decide +kernel

private def box27719_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram18_left.bind (run row27719Orientation.signs 32 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b39683406284b164b142b1b361b49063b942a7a486a2b598b3968384b164b140b18061b490b31052b698b186b1b261b061b3a891b6ba65b1655263a6536481ba6121606310))).map Grid.toRows)
private def box27719_10_gram19_run0 : Option (Grid 12) := box27719_10_gram19_run0Rows.map Grid.ofRows
private theorem box27719_10_gram19_run0_eq : (box27719_10_gram18_left.bind (run row27719Orientation.signs 32 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b39683406284b164b142b1b361b49063b942a7a486a2b598b3968384b164b140b18061b490b31052b698b186b1b261b061b3a891b6ba65b1655263a6536481ba6121606310)) = box27719_10_gram19_run0 := by decide +kernel

private def box27719_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram19_run0.bind (run row27719Orientation.signs 20 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b396834062))).map Grid.toRows)
private def box27719_10_gram19_run32 : Option (Grid 12) := box27719_10_gram19_run32Rows.map Grid.ofRows
private theorem box27719_10_gram19_run32_eq : (box27719_10_gram19_run0.bind (run row27719Orientation.signs 20 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b396834062)) = box27719_10_gram19_run32 := by decide +kernel

private theorem box27719_10_gram19_run : box27719_10_gram18_left.bind (run row27719Orientation.signs 52 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b39683406284b164b142b1b361b49063b942a7a486a2b598b3968384b164b140b18061b490b31052b698b186b1b261b061b3a891b6ba65b1655263a6536481ba6121606310) = box27719_10_gram19_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b39683406284b164b142b1b361b49063b942a7a486a2b598b3968384b164b140b18061b490b31052b698b186b1b261b061b3a891b6ba65b1655263a6536481ba6121606310 box27719_10_gram19_run0_eq (box27719_10_gram19_run32_eq)

private def box27719_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram19_run32 0 0 0 6 (150524815848985) false).map Grid.toRows)
private def box27719_10_gram19_left : Option (Grid 12) := box27719_10_gram19_leftRows.map Grid.ofRows
private theorem box27719_10_gram19_left_eq : splitChild? row27719Orientation.signs box27719_10_gram19_run32 0 0 0 6 (150524815848985) false = box27719_10_gram19_left := by decide +kernel

private def box27719_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram19_run32 0 0 0 6 (150524815848985) true).map Grid.toRows)
private def box27719_10_gram19_right : Option (Grid 12) := box27719_10_gram19_rightRows.map Grid.ofRows
private theorem box27719_10_gram19_right_eq : splitChild? row27719Orientation.signs box27719_10_gram19_run32 0 0 0 6 (150524815848985) true = box27719_10_gram19_right := by decide +kernel

private def box27719_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram19_left.bind (run row27719Orientation.signs 15 0x604264b142b140b1b031b490b3a842a7ba65a263a6533261b06121606310))).map Grid.toRows)
private def box27719_10_gram20_run0 : Option (Grid 12) := box27719_10_gram20_run0Rows.map Grid.ofRows
private theorem box27719_10_gram20_run0_eq : (box27719_10_gram19_left.bind (run row27719Orientation.signs 15 0x604264b142b140b1b031b490b3a842a7ba65a263a6533261b06121606310)) = box27719_10_gram20_run0 := by decide +kernel

private theorem box27719_10_gram20_run : box27719_10_gram19_left.bind (run row27719Orientation.signs 15 0x604264b142b140b1b031b490b3a842a7ba65a263a6533261b06121606310) = box27719_10_gram20_run0 :=
  box27719_10_gram20_run0_eq

def box27719_10_gram20 : Tree 12 := .close 15 0x604264b142b140b1b031b490b3a842a7ba65a263a6533261b06121606310
private theorem box27719_10_gram20_checked : box27719_10_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram20_run (by decide +kernel)

private def box27719_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram19_right.bind (run row27719Orientation.signs 32 0x80b380a3a043a0b2a4724062b04264b142b1a051b341b2414031b421b490431043b9a3b8b3a842a743a6a486a2b5ba65a2745263a653a472406284b164b142b1b361b2615261b0615061b49021606310))).map Grid.toRows)
private def box27719_10_gram21_run0 : Option (Grid 12) := box27719_10_gram21_run0Rows.map Grid.ofRows
private theorem box27719_10_gram21_run0_eq : (box27719_10_gram19_right.bind (run row27719Orientation.signs 32 0x80b380a3a043a0b2a4724062b04264b142b1a051b341b2414031b421b490431043b9a3b8b3a842a743a6a486a2b5ba65a2745263a653a472406284b164b142b1b361b2615261b0615061b49021606310)) = box27719_10_gram21_run0 := by decide +kernel

private def box27719_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram21_run0.bind (run row27719Orientation.signs 8 0x80b380a3a043a0b2a4724062b04264b1))).map Grid.toRows)
private def box27719_10_gram21_run32 : Option (Grid 12) := box27719_10_gram21_run32Rows.map Grid.ofRows
private theorem box27719_10_gram21_run32_eq : (box27719_10_gram21_run0.bind (run row27719Orientation.signs 8 0x80b380a3a043a0b2a4724062b04264b1)) = box27719_10_gram21_run32 := by decide +kernel

private theorem box27719_10_gram21_run : box27719_10_gram19_right.bind (run row27719Orientation.signs 40 0x80b380a3a043a0b2a4724062b04264b142b1a051b341b2414031b421b490431043b9a3b8b3a842a743a6a486a2b5ba65a2745263a653a472406284b164b142b1b361b2615261b0615061b49021606310) = box27719_10_gram21_run32 :=
  run_from_eq row27719Orientation.signs 32 8 0x80b380a3a043a0b2a4724062b04264b142b1a051b341b2414031b421b490431043b9a3b8b3a842a743a6a486a2b5ba65a2745263a653a472406284b164b142b1b361b2615261b0615061b49021606310 box27719_10_gram21_run0_eq (box27719_10_gram21_run32_eq)

def box27719_10_gram21 : Tree 12 := .close 40 0x80b380a3a043a0b2a4724062b04264b142b1a051b341b2414031b421b490431043b9a3b8b3a842a743a6a486a2b5ba65a2745263a653a472406284b164b142b1b361b2615261b0615061b49021606310
private theorem box27719_10_gram21_checked : box27719_10_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram21_run (by decide +kernel)

def box27719_10_gram19 : Tree 12 := .split 52 0x63b942a7a486a386a2749683a472406284b164b142b1b361b49063b942a7a486a27498b39683406284b164b142b1b361b49063b942a7a486a2b598b3968384b164b140b18061b490b31052b698b186b1b261b061b3a891b6ba65b1655263a6536481ba6121606310 0 6 (150524815848985) box27719_10_gram20 box27719_10_gram21
private theorem box27719_10_gram19_checked : box27719_10_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram19_run box27719_10_gram19_left_eq box27719_10_gram19_right_eq box27719_10_gram20_checked box27719_10_gram21_checked

private def box27719_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram18_right.bind (run row27719Orientation.signs 27 0x6420641042a7a486406284b164b142b1b49042a7a486a26386b184b164b16481b261b061b4903250b165b06552635261506121606310))).map Grid.toRows)
private def box27719_10_gram22_run0 : Option (Grid 12) := box27719_10_gram22_run0Rows.map Grid.ofRows
private theorem box27719_10_gram22_run0_eq : (box27719_10_gram18_right.bind (run row27719Orientation.signs 27 0x6420641042a7a486406284b164b142b1b49042a7a486a26386b184b164b16481b261b061b4903250b165b06552635261506121606310)) = box27719_10_gram22_run0 := by decide +kernel

private theorem box27719_10_gram22_run : box27719_10_gram18_right.bind (run row27719Orientation.signs 27 0x6420641042a7a486406284b164b142b1b49042a7a486a26386b184b164b16481b261b061b4903250b165b06552635261506121606310) = box27719_10_gram22_run0 :=
  box27719_10_gram22_run0_eq

def box27719_10_gram22 : Tree 12 := .close 27 0x6420641042a7a486406284b164b142b1b49042a7a486a26386b184b164b16481b261b061b4903250b165b06552635261506121606310
private theorem box27719_10_gram22_checked : box27719_10_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram22_run (by decide +kernel)

def box27719_10_gram18 : Tree 12 := .split 1 0x84b1 1 6 (95818242043254) box27719_10_gram19 box27719_10_gram22
private theorem box27719_10_gram18_checked : box27719_10_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram18_run box27719_10_gram18_left_eq box27719_10_gram18_right_eq box27719_10_gram19_checked box27719_10_gram22_checked

def box27719_10_gram16 : Tree 12 := .split 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310 0 6 (139059443395827) box27719_10_gram17 box27719_10_gram18
private theorem box27719_10_gram16_checked : box27719_10_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram16_run box27719_10_gram16_left_eq box27719_10_gram16_right_eq box27719_10_gram17_checked box27719_10_gram18_checked

def box27719_10_gram10 : Tree 12 := .split 0 0x0 1 6 (73411554828950) box27719_10_gram11 box27719_10_gram16
private theorem box27719_10_gram10_checked : box27719_10_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram10_run box27719_10_gram10_left_eq box27719_10_gram10_right_eq box27719_10_gram11_checked box27719_10_gram16_checked

private theorem box27719_10_gram23_run : box27719_10_gram9_right.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram9_right :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram9_right

private def box27719_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram9_right 0 0 1 6 (74216944546446) false).map Grid.toRows)
private def box27719_10_gram23_left : Option (Grid 12) := box27719_10_gram23_leftRows.map Grid.ofRows
private theorem box27719_10_gram23_left_eq : splitChild? row27719Orientation.signs box27719_10_gram9_right 0 0 1 6 (74216944546446) false = box27719_10_gram23_left := by decide +kernel

private def box27719_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram9_right 0 0 1 6 (74216944546446) true).map Grid.toRows)
private def box27719_10_gram23_right : Option (Grid 12) := box27719_10_gram23_rightRows.map Grid.ofRows
private theorem box27719_10_gram23_right_eq : splitChild? row27719Orientation.signs box27719_10_gram9_right 0 0 1 6 (74216944546446) true = box27719_10_gram23_right := by decide +kernel

private def box27719_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram23_left.bind (run row27719Orientation.signs 3 0xa051a1655061))).map Grid.toRows)
private def box27719_10_gram24_run0 : Option (Grid 12) := box27719_10_gram24_run0Rows.map Grid.ofRows
private theorem box27719_10_gram24_run0_eq : (box27719_10_gram23_left.bind (run row27719Orientation.signs 3 0xa051a1655061)) = box27719_10_gram24_run0 := by decide +kernel

private theorem box27719_10_gram24_run : box27719_10_gram23_left.bind (run row27719Orientation.signs 3 0xa051a1655061) = box27719_10_gram24_run0 :=
  box27719_10_gram24_run0_eq

private def box27719_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram24_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27719_10_gram24_left : Option (Grid 12) := box27719_10_gram24_leftRows.map Grid.ofRows
private theorem box27719_10_gram24_left_eq : splitChild? row27719Orientation.signs box27719_10_gram24_run0 0 0 0 6 (184920933208458) false = box27719_10_gram24_left := by decide +kernel

private def box27719_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram24_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27719_10_gram24_right : Option (Grid 12) := box27719_10_gram24_rightRows.map Grid.ofRows
private theorem box27719_10_gram24_right_eq : splitChild? row27719Orientation.signs box27719_10_gram24_run0 0 0 0 6 (184920933208458) true = box27719_10_gram24_right := by decide +kernel

private def box27719_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram24_left.bind (run row27719Orientation.signs 3 0xa983a3866310))).map Grid.toRows)
private def box27719_10_gram25_run0 : Option (Grid 12) := box27719_10_gram25_run0Rows.map Grid.ofRows
private theorem box27719_10_gram25_run0_eq : (box27719_10_gram24_left.bind (run row27719Orientation.signs 3 0xa983a3866310)) = box27719_10_gram25_run0 := by decide +kernel

private theorem box27719_10_gram25_run : box27719_10_gram24_left.bind (run row27719Orientation.signs 3 0xa983a3866310) = box27719_10_gram25_run0 :=
  box27719_10_gram25_run0_eq

private def box27719_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram25_run0 0 0 1 6 (52212952190890) false).map Grid.toRows)
private def box27719_10_gram25_left : Option (Grid 12) := box27719_10_gram25_leftRows.map Grid.ofRows
private theorem box27719_10_gram25_left_eq : splitChild? row27719Orientation.signs box27719_10_gram25_run0 0 0 1 6 (52212952190890) false = box27719_10_gram25_left := by decide +kernel

private def box27719_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram25_run0 0 0 1 6 (52212952190890) true).map Grid.toRows)
private def box27719_10_gram25_right : Option (Grid 12) := box27719_10_gram25_rightRows.map Grid.ofRows
private theorem box27719_10_gram25_right_eq : splitChild? row27719Orientation.signs box27719_10_gram25_run0 0 0 1 6 (52212952190890) true = box27719_10_gram25_right := by decide +kernel

private def box27719_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram25_left.bind (run row27719Orientation.signs 32 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a3b8b3a8a186ba65b365b165a165b065a653b162ba615361b2615061635121606310))).map Grid.toRows)
private def box27719_10_gram26_run0 : Option (Grid 12) := box27719_10_gram26_run0Rows.map Grid.ofRows
private theorem box27719_10_gram26_run0_eq : (box27719_10_gram25_left.bind (run row27719Orientation.signs 32 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a3b8b3a8a186ba65b365b165a165b065a653b162ba615361b2615061635121606310)) = box27719_10_gram26_run0 := by decide +kernel

private def box27719_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram26_run0.bind (run row27719Orientation.signs 13 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0))).map Grid.toRows)
private def box27719_10_gram26_run32 : Option (Grid 12) := box27719_10_gram26_run32Rows.map Grid.ofRows
private theorem box27719_10_gram26_run32_eq : (box27719_10_gram26_run0.bind (run row27719Orientation.signs 13 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0)) = box27719_10_gram26_run32 := by decide +kernel

private theorem box27719_10_gram26_run : box27719_10_gram25_left.bind (run row27719Orientation.signs 45 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a3b8b3a8a186ba65b365b165a165b065a653b162ba615361b2615061635121606310) = box27719_10_gram26_run32 :=
  run_from_eq row27719Orientation.signs 32 13 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a3b8b3a8a186ba65b365b165a165b065a653b162ba615361b2615061635121606310 box27719_10_gram26_run0_eq (box27719_10_gram26_run32_eq)

def box27719_10_gram26 : Tree 12 := .close 45 0xb42121b0b490b24042a7a2b5b065b16242b1b261b061602121b0b490a49052b6ba65b065a953a653b162b2615261a0516021a9b021b05310a3b8b3a8a186ba65b365b165a165b065a653b162ba615361b2615061635121606310
private theorem box27719_10_gram26_checked : box27719_10_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram26_run (by decide +kernel)

private def box27719_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram25_right.bind (run row27719Orientation.signs 32 0xa490321052b6a953b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0a386a186816386b1b261b490b410816386b1b061b165b065506121606310))).map Grid.toRows)
private def box27719_10_gram27_run0 : Option (Grid 12) := box27719_10_gram27_run0Rows.map Grid.ofRows
private theorem box27719_10_gram27_run0_eq : (box27719_10_gram25_right.bind (run row27719Orientation.signs 32 0xa490321052b6a953b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0a386a186816386b1b261b490b410816386b1b061b165b065506121606310)) = box27719_10_gram27_run0 := by decide +kernel

private theorem box27719_10_gram27_run : box27719_10_gram25_right.bind (run row27719Orientation.signs 32 0xa490321052b6a953b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0a386a186816386b1b261b490b410816386b1b061b165b065506121606310) = box27719_10_gram27_run0 :=
  box27719_10_gram27_run0_eq

private def box27719_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram27_run0 0 0 0 6 (173455560755300) false).map Grid.toRows)
private def box27719_10_gram27_left : Option (Grid 12) := box27719_10_gram27_leftRows.map Grid.ofRows
private theorem box27719_10_gram27_left_eq : splitChild? row27719Orientation.signs box27719_10_gram27_run0 0 0 0 6 (173455560755300) false = box27719_10_gram27_left := by decide +kernel

private def box27719_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram27_run0 0 0 0 6 (173455560755300) true).map Grid.toRows)
private def box27719_10_gram27_right : Option (Grid 12) := box27719_10_gram27_rightRows.map Grid.ofRows
private theorem box27719_10_gram27_right_eq : splitChild? row27719Orientation.signs box27719_10_gram27_run0 0 0 0 6 (173455560755300) true = box27719_10_gram27_right := by decide +kernel

private def box27719_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram27_left.bind (run row27719Orientation.signs 29 0x60426431423140316421431043b942a7a2b543b240b2b421b32142b0b490a490321042a752b6a2b5ba65a083a653b2615261b061806121606310))).map Grid.toRows)
private def box27719_10_gram28_run0 : Option (Grid 12) := box27719_10_gram28_run0Rows.map Grid.ofRows
private theorem box27719_10_gram28_run0_eq : (box27719_10_gram27_left.bind (run row27719Orientation.signs 29 0x60426431423140316421431043b942a7a2b543b240b2b421b32142b0b490a490321042a752b6a2b5ba65a083a653b2615261b061806121606310)) = box27719_10_gram28_run0 := by decide +kernel

private theorem box27719_10_gram28_run : box27719_10_gram27_left.bind (run row27719Orientation.signs 29 0x60426431423140316421431043b942a7a2b543b240b2b421b32142b0b490a490321042a752b6a2b5ba65a083a653b2615261b061806121606310) = box27719_10_gram28_run0 :=
  box27719_10_gram28_run0_eq

def box27719_10_gram28 : Tree 12 := .close 29 0x60426431423140316421431043b942a7a2b543b240b2b421b32142b0b490a490321042a752b6a2b5ba65a083a653b2615261b061806121606310
private theorem box27719_10_gram28_checked : box27719_10_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram28_run (by decide +kernel)

private def box27719_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram27_right.bind (run row27719Orientation.signs 19 0x40314321321043b943b240b2b421b32121b0b490321042a7a26342b1b2613261b06121606310))).map Grid.toRows)
private def box27719_10_gram29_run0 : Option (Grid 12) := box27719_10_gram29_run0Rows.map Grid.ofRows
private theorem box27719_10_gram29_run0_eq : (box27719_10_gram27_right.bind (run row27719Orientation.signs 19 0x40314321321043b943b240b2b421b32121b0b490321042a7a26342b1b2613261b06121606310)) = box27719_10_gram29_run0 := by decide +kernel

private theorem box27719_10_gram29_run : box27719_10_gram27_right.bind (run row27719Orientation.signs 19 0x40314321321043b943b240b2b421b32121b0b490321042a7a26342b1b2613261b06121606310) = box27719_10_gram29_run0 :=
  box27719_10_gram29_run0_eq

def box27719_10_gram29 : Tree 12 := .close 19 0x40314321321043b943b240b2b421b32121b0b490321042a7a26342b1b2613261b06121606310
private theorem box27719_10_gram29_checked : box27719_10_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram29_run (by decide +kernel)

def box27719_10_gram27 : Tree 12 := .split 32 0xa490321052b6a953b261a051a9b021b0a386a186a983a65386b1ba61b261a05121b0a386a186816386b1b261b490b410816386b1b061b165b065506121606310 0 6 (173455560755300) box27719_10_gram28 box27719_10_gram29
private theorem box27719_10_gram27_checked : box27719_10_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram27_run box27719_10_gram27_left_eq box27719_10_gram27_right_eq box27719_10_gram28_checked box27719_10_gram29_checked

def box27719_10_gram25 : Tree 12 := .split 3 0xa983a3866310 1 6 (52212952190890) box27719_10_gram26 box27719_10_gram27
private theorem box27719_10_gram25_checked : box27719_10_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram25_run box27719_10_gram25_left_eq box27719_10_gram25_right_eq box27719_10_gram26_checked box27719_10_gram27_checked

private def box27719_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram24_right.bind (run row27719Orientation.signs 23 0x42a7a26342b16321a4b021b0b4903210a3863261b061a051602121b06310a186b165b065b2615061602121606120))).map Grid.toRows)
private def box27719_10_gram30_run0 : Option (Grid 12) := box27719_10_gram30_run0Rows.map Grid.ofRows
private theorem box27719_10_gram30_run0_eq : (box27719_10_gram24_right.bind (run row27719Orientation.signs 23 0x42a7a26342b16321a4b021b0b4903210a3863261b061a051602121b06310a186b165b065b2615061602121606120)) = box27719_10_gram30_run0 := by decide +kernel

private theorem box27719_10_gram30_run : box27719_10_gram24_right.bind (run row27719Orientation.signs 23 0x42a7a26342b16321a4b021b0b4903210a3863261b061a051602121b06310a186b165b065b2615061602121606120) = box27719_10_gram30_run0 :=
  box27719_10_gram30_run0_eq

def box27719_10_gram30 : Tree 12 := .close 23 0x42a7a26342b16321a4b021b0b4903210a3863261b061a051602121b06310a186b165b065b2615061602121606120
private theorem box27719_10_gram30_checked : box27719_10_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram30_run (by decide +kernel)

def box27719_10_gram24 : Tree 12 := .split 3 0xa051a1655061 0 6 (184920933208458) box27719_10_gram25 box27719_10_gram30
private theorem box27719_10_gram24_checked : box27719_10_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram24_run box27719_10_gram24_left_eq box27719_10_gram24_right_eq box27719_10_gram25_checked box27719_10_gram30_checked

private def box27719_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram23_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061))).map Grid.toRows)
private def box27719_10_gram31_run0 : Option (Grid 12) := box27719_10_gram31_run0Rows.map Grid.ofRows
private theorem box27719_10_gram31_run0_eq : (box27719_10_gram23_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061)) = box27719_10_gram31_run0 := by decide +kernel

private theorem box27719_10_gram31_run : box27719_10_gram23_right.bind (run row27719Orientation.signs 5 0x645154b1b165b0655061) = box27719_10_gram31_run0 :=
  box27719_10_gram31_run0_eq

private def box27719_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram31_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27719_10_gram31_left : Option (Grid 12) := box27719_10_gram31_leftRows.map Grid.ofRows
private theorem box27719_10_gram31_left_eq : splitChild? row27719Orientation.signs box27719_10_gram31_run0 0 0 0 6 (184920933208458) false = box27719_10_gram31_left := by decide +kernel

private def box27719_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram31_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27719_10_gram31_right : Option (Grid 12) := box27719_10_gram31_rightRows.map Grid.ofRows
private theorem box27719_10_gram31_right_eq : splitChild? row27719Orientation.signs box27719_10_gram31_run0 0 0 0 6 (184920933208458) true = box27719_10_gram31_right := by decide +kernel

private def box27719_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram31_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310))).map Grid.toRows)
private def box27719_10_gram32_run0 : Option (Grid 12) := box27719_10_gram32_run0Rows.map Grid.ofRows
private theorem box27719_10_gram32_run0_eq : (box27719_10_gram31_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310)) = box27719_10_gram32_run0 := by decide +kernel

private theorem box27719_10_gram32_run : box27719_10_gram31_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310) = box27719_10_gram32_run0 :=
  box27719_10_gram32_run0_eq

private def box27719_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram32_run0 0 0 1 6 (96220936902002) false).map Grid.toRows)
private def box27719_10_gram32_left : Option (Grid 12) := box27719_10_gram32_leftRows.map Grid.ofRows
private theorem box27719_10_gram32_left_eq : splitChild? row27719Orientation.signs box27719_10_gram32_run0 0 0 1 6 (96220936902002) false = box27719_10_gram32_left := by decide +kernel

private def box27719_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram32_run0 0 0 1 6 (96220936902002) true).map Grid.toRows)
private def box27719_10_gram32_right : Option (Grid 12) := box27719_10_gram32_rightRows.map Grid.ofRows
private theorem box27719_10_gram32_right_eq : splitChild? row27719Orientation.signs box27719_10_gram32_run0 0 0 1 6 (96220936902002) true = box27719_10_gram32_right := by decide +kernel

private def box27719_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram32_left.bind (run row27719Orientation.signs 9 0xb49084b986b184b1ba61b061b490b165b061))).map Grid.toRows)
private def box27719_10_gram33_run0 : Option (Grid 12) := box27719_10_gram33_run0Rows.map Grid.ofRows
private theorem box27719_10_gram33_run0_eq : (box27719_10_gram32_left.bind (run row27719Orientation.signs 9 0xb49084b986b184b1ba61b061b490b165b061)) = box27719_10_gram33_run0 := by decide +kernel

private theorem box27719_10_gram33_run : box27719_10_gram32_left.bind (run row27719Orientation.signs 9 0xb49084b986b184b1ba61b061b490b165b061) = box27719_10_gram33_run0 :=
  box27719_10_gram33_run0_eq

private def box27719_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram33_run0 0 0 0 6 (173455560755300) false).map Grid.toRows)
private def box27719_10_gram33_left : Option (Grid 12) := box27719_10_gram33_leftRows.map Grid.ofRows
private theorem box27719_10_gram33_left_eq : splitChild? row27719Orientation.signs box27719_10_gram33_run0 0 0 0 6 (173455560755300) false = box27719_10_gram33_left := by decide +kernel

private def box27719_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram33_run0 0 0 0 6 (173455560755300) true).map Grid.toRows)
private def box27719_10_gram33_right : Option (Grid 12) := box27719_10_gram33_rightRows.map Grid.ofRows
private theorem box27719_10_gram33_right_eq : splitChild? row27719Orientation.signs box27719_10_gram33_run0 0 0 0 6 (173455560755300) true = box27719_10_gram33_right := by decide +kernel

private def box27719_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram33_left.bind (run row27719Orientation.signs 16 0xb24142a7a48686b184b164b1b490a2b5ba658163a653b2615261b06121606310))).map Grid.toRows)
private def box27719_10_gram34_run0 : Option (Grid 12) := box27719_10_gram34_run0Rows.map Grid.ofRows
private theorem box27719_10_gram34_run0_eq : (box27719_10_gram33_left.bind (run row27719Orientation.signs 16 0xb24142a7a48686b184b164b1b490a2b5ba658163a653b2615261b06121606310)) = box27719_10_gram34_run0 := by decide +kernel

private theorem box27719_10_gram34_run : box27719_10_gram33_left.bind (run row27719Orientation.signs 16 0xb24142a7a48686b184b164b1b490a2b5ba658163a653b2615261b06121606310) = box27719_10_gram34_run0 :=
  box27719_10_gram34_run0_eq

def box27719_10_gram34 : Tree 12 := .close 16 0xb24142a7a48686b184b164b1b490a2b5ba658163a653b2615261b06121606310
private theorem box27719_10_gram34_checked : box27719_10_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram34_run (by decide +kernel)

private def box27719_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram33_right.bind (run row27719Orientation.signs 19 0xb42042a7a486a26386b184b164b140b16481b4903210a386816340b1b2613261b06121606310))).map Grid.toRows)
private def box27719_10_gram35_run0 : Option (Grid 12) := box27719_10_gram35_run0Rows.map Grid.ofRows
private theorem box27719_10_gram35_run0_eq : (box27719_10_gram33_right.bind (run row27719Orientation.signs 19 0xb42042a7a486a26386b184b164b140b16481b4903210a386816340b1b2613261b06121606310)) = box27719_10_gram35_run0 := by decide +kernel

private theorem box27719_10_gram35_run : box27719_10_gram33_right.bind (run row27719Orientation.signs 19 0xb42042a7a486a26386b184b164b140b16481b4903210a386816340b1b2613261b06121606310) = box27719_10_gram35_run0 :=
  box27719_10_gram35_run0_eq

def box27719_10_gram35 : Tree 12 := .close 19 0xb42042a7a486a26386b184b164b140b16481b4903210a386816340b1b2613261b06121606310
private theorem box27719_10_gram35_checked : box27719_10_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram35_run (by decide +kernel)

def box27719_10_gram33 : Tree 12 := .split 9 0xb49084b986b184b1ba61b061b490b165b061 0 6 (173455560755300) box27719_10_gram34 box27719_10_gram35
private theorem box27719_10_gram33_checked : box27719_10_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram33_run box27719_10_gram33_left_eq box27719_10_gram33_right_eq box27719_10_gram34_checked box27719_10_gram35_checked

private def box27719_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram32_right.bind (run row27719Orientation.signs 25 0x6240642042a7a263321021b4406242a7a486a26384b164b142b1b49084b9a38686b1b261b061b4903210b165b06121606310))).map Grid.toRows)
private def box27719_10_gram36_run0 : Option (Grid 12) := box27719_10_gram36_run0Rows.map Grid.ofRows
private theorem box27719_10_gram36_run0_eq : (box27719_10_gram32_right.bind (run row27719Orientation.signs 25 0x6240642042a7a263321021b4406242a7a486a26384b164b142b1b49084b9a38686b1b261b061b4903210b165b06121606310)) = box27719_10_gram36_run0 := by decide +kernel

private theorem box27719_10_gram36_run : box27719_10_gram32_right.bind (run row27719Orientation.signs 25 0x6240642042a7a263321021b4406242a7a486a26384b164b142b1b49084b9a38686b1b261b061b4903210b165b06121606310) = box27719_10_gram36_run0 :=
  box27719_10_gram36_run0_eq

def box27719_10_gram36 : Tree 12 := .close 25 0x6240642042a7a263321021b4406242a7a486a26384b164b142b1b49084b9a38686b1b261b061b4903210b165b06121606310
private theorem box27719_10_gram36_checked : box27719_10_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram36_run (by decide +kernel)

def box27719_10_gram32 : Tree 12 := .split 6 0x64b9965396a3a983a3866310 1 6 (96220936902002) box27719_10_gram33 box27719_10_gram36
private theorem box27719_10_gram32_checked : box27719_10_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram32_run box27719_10_gram32_left_eq box27719_10_gram32_right_eq box27719_10_gram33_checked box27719_10_gram36_checked

private theorem box27719_10_gram37_run : box27719_10_gram31_right.bind (run row27719Orientation.signs 0 0x0) = box27719_10_gram31_right :=
  run_from_zero row27719Orientation.signs 0 box27719_10_gram31_right

private def box27719_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram31_right 0 0 1 6 (96220936902002) false).map Grid.toRows)
private def box27719_10_gram37_left : Option (Grid 12) := box27719_10_gram37_leftRows.map Grid.ofRows
private theorem box27719_10_gram37_left_eq : splitChild? row27719Orientation.signs box27719_10_gram31_right 0 0 1 6 (96220936902002) false = box27719_10_gram37_left := by decide +kernel

private def box27719_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram31_right 0 0 1 6 (96220936902002) true).map Grid.toRows)
private def box27719_10_gram37_right : Option (Grid 12) := box27719_10_gram37_rightRows.map Grid.ofRows
private theorem box27719_10_gram37_right_eq : splitChild? row27719Orientation.signs box27719_10_gram31_right 0 0 1 6 (96220936902002) true = box27719_10_gram37_right := by decide +kernel

private def box27719_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram37_left.bind (run row27719Orientation.signs 16 0x321084b9b490b49386b143b1b32121b03210b261b06121b0b165b261b0612160))).map Grid.toRows)
private def box27719_10_gram38_run0 : Option (Grid 12) := box27719_10_gram38_run0Rows.map Grid.ofRows
private theorem box27719_10_gram38_run0_eq : (box27719_10_gram37_left.bind (run row27719Orientation.signs 16 0x321084b9b490b49386b143b1b32121b03210b261b06121b0b165b261b0612160)) = box27719_10_gram38_run0 := by decide +kernel

private theorem box27719_10_gram38_run : box27719_10_gram37_left.bind (run row27719Orientation.signs 16 0x321084b9b490b49386b143b1b32121b03210b261b06121b0b165b261b0612160) = box27719_10_gram38_run0 :=
  box27719_10_gram38_run0_eq

private def box27719_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram38_run0 0 0 0 6 (196386305661616) false).map Grid.toRows)
private def box27719_10_gram38_left : Option (Grid 12) := box27719_10_gram38_leftRows.map Grid.ofRows
private theorem box27719_10_gram38_left_eq : splitChild? row27719Orientation.signs box27719_10_gram38_run0 0 0 0 6 (196386305661616) false = box27719_10_gram38_left := by decide +kernel

private def box27719_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram38_run0 0 0 0 6 (196386305661616) true).map Grid.toRows)
private def box27719_10_gram38_right : Option (Grid 12) := box27719_10_gram38_rightRows.map Grid.ofRows
private theorem box27719_10_gram38_right_eq : splitChild? row27719Orientation.signs box27719_10_gram38_run0 0 0 0 6 (196386305661616) true = box27719_10_gram38_right := by decide +kernel

private def box27719_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram38_left.bind (run row27719Orientation.signs 15 0xb24142a7a486a26386b184b164b121b0b490a38681633261b06164316310))).map Grid.toRows)
private def box27719_10_gram39_run0 : Option (Grid 12) := box27719_10_gram39_run0Rows.map Grid.ofRows
private theorem box27719_10_gram39_run0_eq : (box27719_10_gram38_left.bind (run row27719Orientation.signs 15 0xb24142a7a486a26386b184b164b121b0b490a38681633261b06164316310)) = box27719_10_gram39_run0 := by decide +kernel

private theorem box27719_10_gram39_run : box27719_10_gram38_left.bind (run row27719Orientation.signs 15 0xb24142a7a486a26386b184b164b121b0b490a38681633261b06164316310) = box27719_10_gram39_run0 :=
  box27719_10_gram39_run0_eq

def box27719_10_gram39 : Tree 12 := .close 15 0xb24142a7a486a26386b184b164b121b0b490a38681633261b06164316310
private theorem box27719_10_gram39_checked : box27719_10_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram39_run (by decide +kernel)

private def box27719_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram38_right.bind (run row27719Orientation.signs 17 0x42a7a486a26386b184b164b142b1643121b0b490a386b16581633261b06161206310))).map Grid.toRows)
private def box27719_10_gram40_run0 : Option (Grid 12) := box27719_10_gram40_run0Rows.map Grid.ofRows
private theorem box27719_10_gram40_run0_eq : (box27719_10_gram38_right.bind (run row27719Orientation.signs 17 0x42a7a486a26386b184b164b142b1643121b0b490a386b16581633261b06161206310)) = box27719_10_gram40_run0 := by decide +kernel

private theorem box27719_10_gram40_run : box27719_10_gram38_right.bind (run row27719Orientation.signs 17 0x42a7a486a26386b184b164b142b1643121b0b490a386b16581633261b06161206310) = box27719_10_gram40_run0 :=
  box27719_10_gram40_run0_eq

def box27719_10_gram40 : Tree 12 := .close 17 0x42a7a486a26386b184b164b142b1643121b0b490a386b16581633261b06161206310
private theorem box27719_10_gram40_checked : box27719_10_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram40_run (by decide +kernel)

def box27719_10_gram38 : Tree 12 := .split 16 0x321084b9b490b49386b143b1b32121b03210b261b06121b0b165b261b0612160 0 6 (196386305661616) box27719_10_gram39 box27719_10_gram40
private theorem box27719_10_gram38_checked : box27719_10_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram38_run box27719_10_gram38_left_eq box27719_10_gram38_right_eq box27719_10_gram39_checked box27719_10_gram40_checked

private def box27719_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram37_right.bind (run row27719Orientation.signs 29 0x321042a7a486a26384b121b0321084b964b16481b26121b0b490b410a386849398b186b184b143b1b261b06192b691b6b365b165965321606310))).map Grid.toRows)
private def box27719_10_gram41_run0 : Option (Grid 12) := box27719_10_gram41_run0Rows.map Grid.ofRows
private theorem box27719_10_gram41_run0_eq : (box27719_10_gram37_right.bind (run row27719Orientation.signs 29 0x321042a7a486a26384b121b0321084b964b16481b26121b0b490b410a386849398b186b184b143b1b261b06192b691b6b365b165965321606310)) = box27719_10_gram41_run0 := by decide +kernel

private theorem box27719_10_gram41_run : box27719_10_gram37_right.bind (run row27719Orientation.signs 29 0x321042a7a486a26384b121b0321084b964b16481b26121b0b490b410a386849398b186b184b143b1b261b06192b691b6b365b165965321606310) = box27719_10_gram41_run0 :=
  box27719_10_gram41_run0_eq

private def box27719_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram41_run0 0 0 0 6 (196386305661616) false).map Grid.toRows)
private def box27719_10_gram41_left : Option (Grid 12) := box27719_10_gram41_leftRows.map Grid.ofRows
private theorem box27719_10_gram41_left_eq : splitChild? row27719Orientation.signs box27719_10_gram41_run0 0 0 0 6 (196386305661616) false = box27719_10_gram41_left := by decide +kernel

private def box27719_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_10_gram41_run0 0 0 0 6 (196386305661616) true).map Grid.toRows)
private def box27719_10_gram41_right : Option (Grid 12) := box27719_10_gram41_rightRows.map Grid.ofRows
private theorem box27719_10_gram41_right_eq : splitChild? row27719Orientation.signs box27719_10_gram41_run0 0 0 0 6 (196386305661616) true = box27719_10_gram41_right := by decide +kernel

private def box27719_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram41_left.bind (run row27719Orientation.signs 20 0x84a6a476a684a472764284b164b142b1b241b421b49042a7a274a2638163a47242b1b06121606310))).map Grid.toRows)
private def box27719_10_gram42_run0 : Option (Grid 12) := box27719_10_gram42_run0Rows.map Grid.ofRows
private theorem box27719_10_gram42_run0_eq : (box27719_10_gram41_left.bind (run row27719Orientation.signs 20 0x84a6a476a684a472764284b164b142b1b241b421b49042a7a274a2638163a47242b1b06121606310)) = box27719_10_gram42_run0 := by decide +kernel

private theorem box27719_10_gram42_run : box27719_10_gram41_left.bind (run row27719Orientation.signs 20 0x84a6a476a684a472764284b164b142b1b241b421b49042a7a274a2638163a47242b1b06121606310) = box27719_10_gram42_run0 :=
  box27719_10_gram42_run0_eq

def box27719_10_gram42 : Tree 12 := .close 20 0x84a6a476a684a472764284b164b142b1b241b421b49042a7a274a2638163a47242b1b06121606310
private theorem box27719_10_gram42_checked : box27719_10_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box27719_10_gram42_run (by decide +kernel)

private def box27719_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_10_gram41_right.bind (run row27719Orientation.signs 19 0xb294925342b15261b241b42192b021b0b490321042a7a26342b140b1b2613261b06121606310))).map Grid.toRows)
private def box27719_10_gram43_run0 : Option (Grid 12) := box27719_10_gram43_run0Rows.map Grid.ofRows
private theorem box27719_10_gram43_run0_eq : (box27719_10_gram41_right.bind (run row27719Orientation.signs 19 0xb294925342b15261b241b42192b021b0b490321042a7a26342b140b1b2613261b06121606310)) = box27719_10_gram43_run0 := by decide +kernel

private theorem box27719_10_gram43_run : box27719_10_gram41_right.bind (run row27719Orientation.signs 19 0xb294925342b15261b241b42192b021b0b490321042a7a26342b140b1b2613261b06121606310) = box27719_10_gram43_run0 :=
  box27719_10_gram43_run0_eq

def box27719_10_gram43 : Tree 12 := .close 19 0xb294925342b15261b241b42192b021b0b490321042a7a26342b140b1b2613261b06121606310
private theorem box27719_10_gram43_checked : box27719_10_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27719_10_gram43_run (by decide +kernel)

def box27719_10_gram41 : Tree 12 := .split 29 0x321042a7a486a26384b121b0321084b964b16481b26121b0b490b410a386849398b186b184b143b1b261b06192b691b6b365b165965321606310 0 6 (196386305661616) box27719_10_gram42 box27719_10_gram43
private theorem box27719_10_gram41_checked : box27719_10_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram41_run box27719_10_gram41_left_eq box27719_10_gram41_right_eq box27719_10_gram42_checked box27719_10_gram43_checked

def box27719_10_gram37 : Tree 12 := .split 0 0x0 1 6 (96220936902002) box27719_10_gram38 box27719_10_gram41
private theorem box27719_10_gram37_checked : box27719_10_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram37_run box27719_10_gram37_left_eq box27719_10_gram37_right_eq box27719_10_gram38_checked box27719_10_gram41_checked

def box27719_10_gram31 : Tree 12 := .split 5 0x645154b1b165b0655061 0 6 (184920933208458) box27719_10_gram32 box27719_10_gram37
private theorem box27719_10_gram31_checked : box27719_10_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram31_run box27719_10_gram31_left_eq box27719_10_gram31_right_eq box27719_10_gram32_checked box27719_10_gram37_checked

def box27719_10_gram23 : Tree 12 := .split 0 0x0 1 6 (74216944546446) box27719_10_gram24 box27719_10_gram31
private theorem box27719_10_gram23_checked : box27719_10_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_10_gram23_run box27719_10_gram23_left_eq box27719_10_gram23_right_eq box27719_10_gram24_checked box27719_10_gram31_checked

def box27719_10_gram9 : Tree 12 := .split 1 0xa165 0 6 (161990188302143) box27719_10_gram10 box27719_10_gram23
theorem box27719_10_gram9_checked : box27719_10_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_10_gram9_run box27719_10_gram9_left_eq box27719_10_gram9_right_eq box27719_10_gram10_checked box27719_10_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
