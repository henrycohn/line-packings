module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

/-! # Gram checks for row 27719 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram9_left.bind (run row27719Orientation.signs 1 0x8230))).map Grid.toRows)
private def box27719_11_gram10_run0 : Option (Grid 12) := box27719_11_gram10_run0Rows.map Grid.ofRows
private theorem box27719_11_gram10_run0_eq : (box27719_11_gram9_left.bind (run row27719Orientation.signs 1 0x8230)) = box27719_11_gram10_run0 := by decide +kernel

private theorem box27719_11_gram10_run : box27719_11_gram9_left.bind (run row27719Orientation.signs 1 0x8230) = box27719_11_gram10_run0 :=
  box27719_11_gram10_run0_eq

private def box27719_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram10_run0 0 0 1 6 (74273345197498) false).map Grid.toRows)
private def box27719_11_gram10_left : Option (Grid 12) := box27719_11_gram10_leftRows.map Grid.ofRows
private theorem box27719_11_gram10_left_eq : splitChild? row27719Orientation.signs box27719_11_gram10_run0 0 0 1 6 (74273345197498) false = box27719_11_gram10_left := by decide +kernel

private def box27719_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram10_run0 0 0 1 6 (74273345197498) true).map Grid.toRows)
private def box27719_11_gram10_right : Option (Grid 12) := box27719_11_gram10_rightRows.map Grid.ofRows
private theorem box27719_11_gram10_right_eq : splitChild? row27719Orientation.signs box27719_11_gram10_run0 0 0 1 6 (74273345197498) true = box27719_11_gram10_right := by decide +kernel

private def box27719_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310))).map Grid.toRows)
private def box27719_11_gram11_run0 : Option (Grid 12) := box27719_11_gram11_run0Rows.map Grid.ofRows
private theorem box27719_11_gram11_run0_eq : (box27719_11_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310)) = box27719_11_gram11_run0 := by decide +kernel

private theorem box27719_11_gram11_run : box27719_11_gram10_left.bind (run row27719Orientation.signs 9 0xb1a5ba65a983a653a386a186a165ba616310) = box27719_11_gram11_run0 :=
  box27719_11_gram11_run0_eq

private def box27719_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram11_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27719_11_gram11_left : Option (Grid 12) := box27719_11_gram11_leftRows.map Grid.ofRows
private theorem box27719_11_gram11_left_eq : splitChild? row27719Orientation.signs box27719_11_gram11_run0 0 0 0 6 (139699185165478) false = box27719_11_gram11_left := by decide +kernel

private def box27719_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram11_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27719_11_gram11_right : Option (Grid 12) := box27719_11_gram11_rightRows.map Grid.ofRows
private theorem box27719_11_gram11_right_eq : splitChild? row27719Orientation.signs box27719_11_gram11_run0 0 0 0 6 (139699185165478) true = box27719_11_gram11_right := by decide +kernel

private def box27719_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram11_left.bind (run row27719Orientation.signs 11 0x1063613063b9b36563b9b3a8b3a5ba6596a3a6536310))).map Grid.toRows)
private def box27719_11_gram12_run0 : Option (Grid 12) := box27719_11_gram12_run0Rows.map Grid.ofRows
private theorem box27719_11_gram12_run0_eq : (box27719_11_gram11_left.bind (run row27719Orientation.signs 11 0x1063613063b9b36563b9b3a8b3a5ba6596a3a6536310)) = box27719_11_gram12_run0 := by decide +kernel

private theorem box27719_11_gram12_run : box27719_11_gram11_left.bind (run row27719Orientation.signs 11 0x1063613063b9b36563b9b3a8b3a5ba6596a3a6536310) = box27719_11_gram12_run0 :=
  box27719_11_gram12_run0_eq

def box27719_11_gram12 : Tree 12 := .close 11 0x1063613063b9b36563b9b3a8b3a5ba6596a3a6536310
private theorem box27719_11_gram12_checked : box27719_11_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram12_run (by decide +kernel)

private def box27719_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram11_right.bind (run row27719Orientation.signs 4 0x52b6a386b2612160))).map Grid.toRows)
private def box27719_11_gram13_run0 : Option (Grid 12) := box27719_11_gram13_run0Rows.map Grid.ofRows
private theorem box27719_11_gram13_run0_eq : (box27719_11_gram11_right.bind (run row27719Orientation.signs 4 0x52b6a386b2612160)) = box27719_11_gram13_run0 := by decide +kernel

private theorem box27719_11_gram13_run : box27719_11_gram11_right.bind (run row27719Orientation.signs 4 0x52b6a386b2612160) = box27719_11_gram13_run0 :=
  box27719_11_gram13_run0_eq

private def box27719_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram13_run0 0 0 1 6 (51948717060130) false).map Grid.toRows)
private def box27719_11_gram13_left : Option (Grid 12) := box27719_11_gram13_leftRows.map Grid.ofRows
private theorem box27719_11_gram13_left_eq : splitChild? row27719Orientation.signs box27719_11_gram13_run0 0 0 1 6 (51948717060130) false = box27719_11_gram13_left := by decide +kernel

private def box27719_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram13_run0 0 0 1 6 (51948717060130) true).map Grid.toRows)
private def box27719_11_gram13_right : Option (Grid 12) := box27719_11_gram13_rightRows.map Grid.ofRows
private theorem box27719_11_gram13_right_eq : splitChild? row27719Orientation.signs box27719_11_gram13_run0 0 0 1 6 (51948717060130) true = box27719_11_gram13_right := by decide +kernel

private def box27719_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram13_left.bind (run row27719Orientation.signs 32 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3a653b162b06286b1a361b2615261b061a051b321a9b0a4b0b4905310321052b681a6a186b165a1652165a065a083a653b162b062b261b0618061506121606310))).map Grid.toRows)
private def box27719_11_gram14_run0 : Option (Grid 12) := box27719_11_gram14_run0Rows.map Grid.ofRows
private theorem box27719_11_gram14_run0_eq : (box27719_11_gram13_left.bind (run row27719Orientation.signs 32 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3a653b162b06286b1a361b2615261b061a051b321a9b0a4b0b4905310321052b681a6a186b165a1652165a065a083a653b162b062b261b0618061506121606310)) = box27719_11_gram14_run0 := by decide +kernel

private def box27719_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram14_run0.bind (run row27719Orientation.signs 32 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3))).map Grid.toRows)
private def box27719_11_gram14_run32 : Option (Grid 12) := box27719_11_gram14_run32Rows.map Grid.ofRows
private theorem box27719_11_gram14_run32_eq : (box27719_11_gram14_run0.bind (run row27719Orientation.signs 32 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3)) = box27719_11_gram14_run32 := by decide +kernel

private def box27719_11_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram14_run32.bind (run row27719Orientation.signs 9 0xb09490a3a083a95340b2b062b04280b1b081))).map Grid.toRows)
private def box27719_11_gram14_run64 : Option (Grid 12) := box27719_11_gram14_run64Rows.map Grid.ofRows
private theorem box27719_11_gram14_run64_eq : (box27719_11_gram14_run32.bind (run row27719Orientation.signs 9 0xb09490a3a083a95340b2b062b04280b1b081)) = box27719_11_gram14_run64 := by decide +kernel

private theorem box27719_11_gram14_run : box27719_11_gram13_left.bind (run row27719Orientation.signs 73 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3a653b162b06286b1a361b2615261b061a051b321a9b0a4b0b4905310321052b681a6a186b165a1652165a065a083a653b162b062b261b0618061506121606310) = box27719_11_gram14_run64 :=
  run_from_eq row27719Orientation.signs 32 41 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3a653b162b06286b1a361b2615261b061a051b321a9b0a4b0b4905310321052b681a6a186b165a1652165a065a083a653b162b062b261b0618061506121606310 box27719_11_gram14_run0_eq (run_from_eq row27719Orientation.signs 32 9 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3 box27719_11_gram14_run32_eq (box27719_11_gram14_run64_eq))

def box27719_11_gram14 : Tree 12 := .close 73 0xb09490a3a083a95340b2b062b04280b1b081b261b42142b021b0b490a94042a7a386a2b5a08340b2a472b162b06286b180b1b081b261a261a4b042b0b49063b9b3a842a752b681a6a2b5ba65216596a380a3a653b162b06286b1a361b2615261b061a051b321a9b0a4b0b4905310321052b681a6a186b165a1652165a065a083a653b162b062b261b0618061506121606310
private theorem box27719_11_gram14_checked : box27719_11_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram14_run (by decide +kernel)

private def box27719_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram13_right.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b042b0b49063b9a3b852b6968398b186b1b261b061a051b321a9b0321063b9b3a891b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310))).map Grid.toRows)
private def box27719_11_gram15_run0 : Option (Grid 12) := box27719_11_gram15_run0Rows.map Grid.ofRows
private theorem box27719_11_gram15_run0_eq : (box27719_11_gram13_right.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b042b0b49063b9a3b852b6968398b186b1b261b061a051b321a9b0321063b9b3a891b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310)) = box27719_11_gram15_run0 := by decide +kernel

private def box27719_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram15_run0.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b0))).map Grid.toRows)
private def box27719_11_gram15_run32 : Option (Grid 12) := box27719_11_gram15_run32Rows.map Grid.ofRows
private theorem box27719_11_gram15_run32_eq : (box27719_11_gram15_run0.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b0)) = box27719_11_gram15_run32 := by decide +kernel

private def box27719_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram15_run32.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3))).map Grid.toRows)
private def box27719_11_gram15_run64 : Option (Grid 12) := box27719_11_gram15_run64Rows.map Grid.ofRows
private theorem box27719_11_gram15_run64_eq : (box27719_11_gram15_run32.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3)) = box27719_11_gram15_run64 := by decide +kernel

private def box27719_11_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram15_run64.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163))).map Grid.toRows)
private def box27719_11_gram15_run96 : Option (Grid 12) := box27719_11_gram15_run96Rows.map Grid.ofRows
private theorem box27719_11_gram15_run96_eq : (box27719_11_gram15_run64.bind (run row27719Orientation.signs 32 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163)) = box27719_11_gram15_run96 := by decide +kernel

private def box27719_11_gram15_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram15_run96.bind (run row27719Orientation.signs 20 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b26182615261))).map Grid.toRows)
private def box27719_11_gram15_run128 : Option (Grid 12) := box27719_11_gram15_run128Rows.map Grid.ofRows
private theorem box27719_11_gram15_run128_eq : (box27719_11_gram15_run96.bind (run row27719Orientation.signs 20 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b26182615261)) = box27719_11_gram15_run128 := by decide +kernel

private theorem box27719_11_gram15_run : box27719_11_gram13_right.bind (run row27719Orientation.signs 148 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b042b0b49063b9a3b852b6968398b186b1b261b061a051b321a9b0321063b9b3a891b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310) = box27719_11_gram15_run128 :=
  run_from_eq row27719Orientation.signs 32 116 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b042b0b49063b9a3b852b6968398b186b1b261b061a051b321a9b0321063b9b3a891b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310 box27719_11_gram15_run0_eq (run_from_eq row27719Orientation.signs 32 84 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b0 box27719_11_gram15_run32_eq (run_from_eq row27719Orientation.signs 32 52 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3 box27719_11_gram15_run64_eq (run_from_eq row27719Orientation.signs 32 20 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163 box27719_11_gram15_run96_eq (box27719_11_gram15_run128_eq))))

def box27719_11_gram15 : Tree 12 := .close 148 0xb42142b0b4902130321032a842a7a2b521b4a27490a3b083a083a95340b2a47282b1b261826152618061b32142b0b490a490a940321042a7a38621b4a27490a380a3a0838163a95340b2a47286b1806142b0b490a490a94063b942a7a386a27496a390a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b361806142b0b490a490a94063b942a7a386a27496a3a0838163a95340b2a47286b1b3618061a490a94063b942a7a386a27496a38163a953a47286b1b361a49063b9a3b842a7a2b596a3a0838163a953b3618061a4b042b0b49063b9a3b852b6968398b186b1b261b061a051b321a9b0321063b9b3a891b6ba65b365b16596a3a083a653b062b2615261b061a0618061506121606310
private theorem box27719_11_gram15_checked : box27719_11_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram15_run (by decide +kernel)

def box27719_11_gram13 : Tree 12 := .split 4 0x52b6a386b2612160 1 6 (51948717060130) box27719_11_gram14 box27719_11_gram15
private theorem box27719_11_gram13_checked : box27719_11_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram13_run box27719_11_gram13_left_eq box27719_11_gram13_right_eq box27719_11_gram14_checked box27719_11_gram15_checked

def box27719_11_gram11 : Tree 12 := .split 9 0xb1a5ba65a983a653a386a186a165ba616310 0 6 (139699185165478) box27719_11_gram12 box27719_11_gram13
private theorem box27719_11_gram11_checked : box27719_11_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram11_run box27719_11_gram11_left_eq box27719_11_gram11_right_eq box27719_11_gram12_checked box27719_11_gram13_checked

private def box27719_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram10_right.bind (run row27719Orientation.signs 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310))).map Grid.toRows)
private def box27719_11_gram16_run0 : Option (Grid 12) := box27719_11_gram16_run0Rows.map Grid.ofRows
private theorem box27719_11_gram16_run0_eq : (box27719_11_gram10_right.bind (run row27719Orientation.signs 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310)) = box27719_11_gram16_run0 := by decide +kernel

private theorem box27719_11_gram16_run : box27719_11_gram10_right.bind (run row27719Orientation.signs 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310) = box27719_11_gram16_run0 :=
  box27719_11_gram16_run0_eq

private def box27719_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram16_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27719_11_gram16_left : Option (Grid 12) := box27719_11_gram16_leftRows.map Grid.ofRows
private theorem box27719_11_gram16_left_eq : splitChild? row27719Orientation.signs box27719_11_gram16_run0 0 0 0 6 (139699185165478) false = box27719_11_gram16_left := by decide +kernel

private def box27719_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram16_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27719_11_gram16_right : Option (Grid 12) := box27719_11_gram16_rightRows.map Grid.ofRows
private theorem box27719_11_gram16_right_eq : splitChild? row27719Orientation.signs box27719_11_gram16_run0 0 0 0 6 (139699185165478) true = box27719_11_gram16_right := by decide +kernel

private def box27719_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram16_left.bind (run row27719Orientation.signs 32 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653b2615061613063b9a3b853b6b365b1652160613063b9b3a8ba65b365a653806153b663b9a3b8b3a8a386b36563b9b365321063b9b3a8ba65b36596a3a6536310))).map Grid.toRows)
private def box27719_11_gram17_run0 : Option (Grid 12) := box27719_11_gram17_run0Rows.map Grid.ofRows
private theorem box27719_11_gram17_run0_eq : (box27719_11_gram16_left.bind (run row27719Orientation.signs 32 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653b2615061613063b9a3b853b6b365b1652160613063b9b3a8ba65b365a653806153b663b9a3b8b3a8a386b36563b9b365321063b9b3a8ba65b36596a3a6536310)) = box27719_11_gram17_run0 := by decide +kernel

private def box27719_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram17_run0.bind (run row27719Orientation.signs 17 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653))).map Grid.toRows)
private def box27719_11_gram17_run32 : Option (Grid 12) := box27719_11_gram17_run32Rows.map Grid.ofRows
private theorem box27719_11_gram17_run32_eq : (box27719_11_gram17_run0.bind (run row27719Orientation.signs 17 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653)) = box27719_11_gram17_run32 := by decide +kernel

private theorem box27719_11_gram17_run : box27719_11_gram16_left.bind (run row27719Orientation.signs 49 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653b2615061613063b9a3b853b6b365b1652160613063b9b3a8ba65b365a653806153b663b9a3b8b3a8a386b36563b9b365321063b9b3a8ba65b36596a3a6536310) = box27719_11_gram17_run32 :=
  run_from_eq row27719Orientation.signs 32 17 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653b2615061613063b9a3b853b6b365b1652160613063b9b3a8ba65b365a653806153b663b9a3b8b3a8a386b36563b9b365321063b9b3a8ba65b36596a3a6536310 box27719_11_gram17_run0_eq (box27719_11_gram17_run32_eq)

def box27719_11_gram17 : Tree 12 := .close 49 0x10b3b061b031b321326021603250613063b9b3a852b6ba65b365b165b0835263a653b2615061613063b9a3b853b6b365b1652160613063b9b3a8ba65b365a653806153b663b9a3b8b3a8a386b36563b9b365321063b9b3a8ba65b36596a3a6536310
private theorem box27719_11_gram17_checked : box27719_11_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram17_run (by decide +kernel)

private def box27719_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram16_right.bind (run row27719Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27719_11_gram18_run0 : Option (Grid 12) := box27719_11_gram18_run0Rows.map Grid.ofRows
private theorem box27719_11_gram18_run0_eq : (box27719_11_gram16_right.bind (run row27719Orientation.signs 1 0x84b1)) = box27719_11_gram18_run0 := by decide +kernel

private theorem box27719_11_gram18_run : box27719_11_gram16_right.bind (run row27719Orientation.signs 1 0x84b1) = box27719_11_gram18_run0 :=
  box27719_11_gram18_run0_eq

private def box27719_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram18_run0 0 0 1 6 (96597973334866) false).map Grid.toRows)
private def box27719_11_gram18_left : Option (Grid 12) := box27719_11_gram18_leftRows.map Grid.ofRows
private theorem box27719_11_gram18_left_eq : splitChild? row27719Orientation.signs box27719_11_gram18_run0 0 0 1 6 (96597973334866) false = box27719_11_gram18_left := by decide +kernel

private def box27719_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram18_run0 0 0 1 6 (96597973334866) true).map Grid.toRows)
private def box27719_11_gram18_right : Option (Grid 12) := box27719_11_gram18_rightRows.map Grid.ofRows
private theorem box27719_11_gram18_right_eq : splitChild? row27719Orientation.signs box27719_11_gram18_run0 0 0 1 6 (96597973334866) true = box27719_11_gram18_right := by decide +kernel

private def box27719_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram18_left.bind (run row27719Orientation.signs 10 0xa08384b164b18061b49086b1b061b1656481ba61))).map Grid.toRows)
private def box27719_11_gram19_run0 : Option (Grid 12) := box27719_11_gram19_run0Rows.map Grid.ofRows
private theorem box27719_11_gram19_run0_eq : (box27719_11_gram18_left.bind (run row27719Orientation.signs 10 0xa08384b164b18061b49086b1b061b1656481ba61)) = box27719_11_gram19_run0 := by decide +kernel

private theorem box27719_11_gram19_run : box27719_11_gram18_left.bind (run row27719Orientation.signs 10 0xa08384b164b18061b49086b1b061b1656481ba61) = box27719_11_gram19_run0 :=
  box27719_11_gram19_run0_eq

private def box27719_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram19_run0 0 0 0 6 (151119506641516) false).map Grid.toRows)
private def box27719_11_gram19_left : Option (Grid 12) := box27719_11_gram19_leftRows.map Grid.ofRows
private theorem box27719_11_gram19_left_eq : splitChild? row27719Orientation.signs box27719_11_gram19_run0 0 0 0 6 (151119506641516) false = box27719_11_gram19_left := by decide +kernel

private def box27719_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram19_run0 0 0 0 6 (151119506641516) true).map Grid.toRows)
private def box27719_11_gram19_right : Option (Grid 12) := box27719_11_gram19_rightRows.map Grid.ofRows
private theorem box27719_11_gram19_right_eq : splitChild? row27719Orientation.signs box27719_11_gram19_run0 0 0 0 6 (151119506641516) true = box27719_11_gram19_right := by decide +kernel

private def box27719_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram19_left.bind (run row27719Orientation.signs 21 0x42a7a463a26343b132b0b49063b943b9a3b8b3a8ba65a653965342b1b3615361b2613261b06121606310))).map Grid.toRows)
private def box27719_11_gram20_run0 : Option (Grid 12) := box27719_11_gram20_run0Rows.map Grid.ofRows
private theorem box27719_11_gram20_run0_eq : (box27719_11_gram19_left.bind (run row27719Orientation.signs 21 0x42a7a463a26343b132b0b49063b943b9a3b8b3a8ba65a653965342b1b3615361b2613261b06121606310)) = box27719_11_gram20_run0 := by decide +kernel

private theorem box27719_11_gram20_run : box27719_11_gram19_left.bind (run row27719Orientation.signs 21 0x42a7a463a26343b132b0b49063b943b9a3b8b3a8ba65a653965342b1b3615361b2613261b06121606310) = box27719_11_gram20_run0 :=
  box27719_11_gram20_run0_eq

def box27719_11_gram20 : Tree 12 := .close 21 0x42a7a463a26343b132b0b49063b943b9a3b8b3a8ba65a653965342b1b3615361b2613261b06121606310
private theorem box27719_11_gram20_checked : box27719_11_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram20_run (by decide +kernel)

private def box27719_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram19_right.bind (run row27719Orientation.signs 32 0x42a7a2b5a493ba83a95342b1b341b490a940431043b9a9b8a3b898b343b2a472406264b142b1a051b490b3105310b3a842a7a486a2b5ba65a1655263a653b26152613261b061506121606310))).map Grid.toRows)
private def box27719_11_gram21_run0 : Option (Grid 12) := box27719_11_gram21_run0Rows.map Grid.ofRows
private theorem box27719_11_gram21_run0_eq : (box27719_11_gram19_right.bind (run row27719Orientation.signs 32 0x42a7a2b5a493ba83a95342b1b341b490a940431043b9a9b8a3b898b343b2a472406264b142b1a051b490b3105310b3a842a7a486a2b5ba65a1655263a653b26152613261b061506121606310)) = box27719_11_gram21_run0 := by decide +kernel

private def box27719_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram21_run0.bind (run row27719Orientation.signs 6 0x42a7a2b5a493ba83a95342b1))).map Grid.toRows)
private def box27719_11_gram21_run32 : Option (Grid 12) := box27719_11_gram21_run32Rows.map Grid.ofRows
private theorem box27719_11_gram21_run32_eq : (box27719_11_gram21_run0.bind (run row27719Orientation.signs 6 0x42a7a2b5a493ba83a95342b1)) = box27719_11_gram21_run32 := by decide +kernel

private theorem box27719_11_gram21_run : box27719_11_gram19_right.bind (run row27719Orientation.signs 38 0x42a7a2b5a493ba83a95342b1b341b490a940431043b9a9b8a3b898b343b2a472406264b142b1a051b490b3105310b3a842a7a486a2b5ba65a1655263a653b26152613261b061506121606310) = box27719_11_gram21_run32 :=
  run_from_eq row27719Orientation.signs 32 6 0x42a7a2b5a493ba83a95342b1b341b490a940431043b9a9b8a3b898b343b2a472406264b142b1a051b490b3105310b3a842a7a486a2b5ba65a1655263a653b26152613261b061506121606310 box27719_11_gram21_run0_eq (box27719_11_gram21_run32_eq)

def box27719_11_gram21 : Tree 12 := .close 38 0x42a7a2b5a493ba83a95342b1b341b490a940431043b9a9b8a3b898b343b2a472406264b142b1a051b490b3105310b3a842a7a486a2b5ba65a1655263a653b26152613261b061506121606310
private theorem box27719_11_gram21_checked : box27719_11_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram21_run (by decide +kernel)

def box27719_11_gram19 : Tree 12 := .split 10 0xa08384b164b18061b49086b1b061b1656481ba61 0 6 (151119506641516) box27719_11_gram20 box27719_11_gram21
private theorem box27719_11_gram19_checked : box27719_11_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram19_run box27719_11_gram19_left_eq box27719_11_gram19_right_eq box27719_11_gram20_checked box27719_11_gram21_checked

private def box27719_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram18_right.bind (run row27719Orientation.signs 32 0x42a7a4868463a263a47284b142b1b2614310321021b4406264b142b14361b49042a7a486a386a26386b184b164b140b16481b261b061b4903250a386b165b0655263a6535261b061506121606310))).map Grid.toRows)
private def box27719_11_gram22_run0 : Option (Grid 12) := box27719_11_gram22_run0Rows.map Grid.ofRows
private theorem box27719_11_gram22_run0_eq : (box27719_11_gram18_right.bind (run row27719Orientation.signs 32 0x42a7a4868463a263a47284b142b1b2614310321021b4406264b142b14361b49042a7a486a386a26386b184b164b140b16481b261b061b4903250a386b165b0655263a6535261b061506121606310)) = box27719_11_gram22_run0 := by decide +kernel

private def box27719_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram22_run0.bind (run row27719Orientation.signs 7 0x42a7a4868463a263a47284b142b1))).map Grid.toRows)
private def box27719_11_gram22_run32 : Option (Grid 12) := box27719_11_gram22_run32Rows.map Grid.ofRows
private theorem box27719_11_gram22_run32_eq : (box27719_11_gram22_run0.bind (run row27719Orientation.signs 7 0x42a7a4868463a263a47284b142b1)) = box27719_11_gram22_run32 := by decide +kernel

private theorem box27719_11_gram22_run : box27719_11_gram18_right.bind (run row27719Orientation.signs 39 0x42a7a4868463a263a47284b142b1b2614310321021b4406264b142b14361b49042a7a486a386a26386b184b164b140b16481b261b061b4903250a386b165b0655263a6535261b061506121606310) = box27719_11_gram22_run32 :=
  run_from_eq row27719Orientation.signs 32 7 0x42a7a4868463a263a47284b142b1b2614310321021b4406264b142b14361b49042a7a486a386a26386b184b164b140b16481b261b061b4903250a386b165b0655263a6535261b061506121606310 box27719_11_gram22_run0_eq (box27719_11_gram22_run32_eq)

def box27719_11_gram22 : Tree 12 := .close 39 0x42a7a4868463a263a47284b142b1b2614310321021b4406264b142b14361b49042a7a486a386a26386b184b164b140b16481b261b061b4903250a386b165b0655263a6535261b061506121606310
private theorem box27719_11_gram22_checked : box27719_11_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram22_run (by decide +kernel)

def box27719_11_gram18 : Tree 12 := .split 1 0x84b1 1 6 (96597973334866) box27719_11_gram19 box27719_11_gram22
private theorem box27719_11_gram18_checked : box27719_11_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram18_run box27719_11_gram18_left_eq box27719_11_gram18_right_eq box27719_11_gram19_checked box27719_11_gram22_checked

def box27719_11_gram16 : Tree 12 := .split 14 0xba6184b964b996a3a983a653b490b410a386a186b061b06550616310 0 6 (139699185165478) box27719_11_gram17 box27719_11_gram18
private theorem box27719_11_gram16_checked : box27719_11_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram16_run box27719_11_gram16_left_eq box27719_11_gram16_right_eq box27719_11_gram17_checked box27719_11_gram18_checked

def box27719_11_gram10 : Tree 12 := .split 1 0x8230 1 6 (74273345197498) box27719_11_gram11 box27719_11_gram16
theorem box27719_11_gram10_checked : box27719_11_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram10_run box27719_11_gram10_left_eq box27719_11_gram10_right_eq box27719_11_gram11_checked box27719_11_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
