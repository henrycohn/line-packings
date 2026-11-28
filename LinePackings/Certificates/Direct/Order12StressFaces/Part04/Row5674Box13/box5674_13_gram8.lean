module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_13_gram8_run : box5674_13_gram7_left.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram7_left :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram7_left

private def box5674_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram7_left 0 0 3 9 (-169400943625679) false).map Grid.toRows)
private def box5674_13_gram8_left : Option (Grid 12) := box5674_13_gram8_leftRows.map Grid.ofRows
private theorem box5674_13_gram8_left_eq : splitChild? row5674Orientation.signs box5674_13_gram7_left 0 0 3 9 (-169400943625679) false = box5674_13_gram8_left := by decide +kernel

private def box5674_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram7_left 0 0 3 9 (-169400943625679) true).map Grid.toRows)
private def box5674_13_gram8_right : Option (Grid 12) := box5674_13_gram8_rightRows.map Grid.ofRows
private theorem box5674_13_gram8_right_eq : splitChild? row5674Orientation.signs box5674_13_gram7_left 0 0 3 9 (-169400943625679) true = box5674_13_gram8_right := by decide +kernel

private def box5674_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram8_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram9_run0 : Option (Grid 12) := box5674_13_gram9_run0Rows.map Grid.ofRows
private theorem box5674_13_gram9_run0_eq : (box5674_13_gram8_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram9_run0 := by decide +kernel

private theorem box5674_13_gram9_run : box5674_13_gram8_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram9_run0 :=
  box5674_13_gram9_run0_eq

def box5674_13_gram9 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram9_checked : box5674_13_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram9_run (by decide +kernel)

private def box5674_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram8_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_13_gram10_run0 : Option (Grid 12) := box5674_13_gram10_run0Rows.map Grid.ofRows
private theorem box5674_13_gram10_run0_eq : (box5674_13_gram8_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_13_gram10_run0 := by decide +kernel

private theorem box5674_13_gram10_run : box5674_13_gram8_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_13_gram10_run0 :=
  box5674_13_gram10_run0_eq

private def box5674_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram10_run0 0 0 7 9 (-140980850685607) false).map Grid.toRows)
private def box5674_13_gram10_left : Option (Grid 12) := box5674_13_gram10_leftRows.map Grid.ofRows
private theorem box5674_13_gram10_left_eq : splitChild? row5674Orientation.signs box5674_13_gram10_run0 0 0 7 9 (-140980850685607) false = box5674_13_gram10_left := by decide +kernel

private def box5674_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram10_run0 0 0 7 9 (-140980850685607) true).map Grid.toRows)
private def box5674_13_gram10_right : Option (Grid 12) := box5674_13_gram10_rightRows.map Grid.ofRows
private theorem box5674_13_gram10_right_eq : splitChild? row5674Orientation.signs box5674_13_gram10_run0 0 0 7 9 (-140980850685607) true = box5674_13_gram10_right := by decide +kernel

private def box5674_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram10_left.bind (run row5674Orientation.signs 1 0x98a7))).map Grid.toRows)
private def box5674_13_gram11_run0 : Option (Grid 12) := box5674_13_gram11_run0Rows.map Grid.ofRows
private theorem box5674_13_gram11_run0_eq : (box5674_13_gram10_left.bind (run row5674Orientation.signs 1 0x98a7)) = box5674_13_gram11_run0 := by decide +kernel

private theorem box5674_13_gram11_run : box5674_13_gram10_left.bind (run row5674Orientation.signs 1 0x98a7) = box5674_13_gram11_run0 :=
  box5674_13_gram11_run0_eq

private def box5674_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram11_run0 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5674_13_gram11_left : Option (Grid 12) := box5674_13_gram11_leftRows.map Grid.ofRows
private theorem box5674_13_gram11_left_eq : splitChild? row5674Orientation.signs box5674_13_gram11_run0 0 0 1 9 (47988577691840) false = box5674_13_gram11_left := by decide +kernel

private def box5674_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram11_run0 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5674_13_gram11_right : Option (Grid 12) := box5674_13_gram11_rightRows.map Grid.ofRows
private theorem box5674_13_gram11_right_eq : splitChild? row5674Orientation.signs box5674_13_gram11_run0 0 0 1 9 (47988577691840) true = box5674_13_gram11_right := by decide +kernel

private def box5674_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram11_left.bind (run row5674Orientation.signs 8 0x95b880918031987081948091987080918041803140318194b293b932439140919261))).map Grid.toRows)
private def box5674_13_gram12_run0 : Option (Grid 12) := box5674_13_gram12_run0Rows.map Grid.ofRows
private theorem box5674_13_gram12_run0_eq : (box5674_13_gram11_left.bind (run row5674Orientation.signs 8 0x95b880918031987081948091987080918041803140318194b293b932439140919261)) = box5674_13_gram12_run0 := by decide +kernel

private def box5674_13_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram12_run0.bind (run row5674Orientation.signs 8 0x95b880918031987081948091987080918041))).map Grid.toRows)
private def box5674_13_gram12_run8 : Option (Grid 12) := box5674_13_gram12_run8Rows.map Grid.ofRows
private theorem box5674_13_gram12_run8_eq : (box5674_13_gram12_run0.bind (run row5674Orientation.signs 8 0x95b880918031987081948091987080918041)) = box5674_13_gram12_run8 := by decide +kernel

private def box5674_13_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram12_run8.bind (run row5674Orientation.signs 1 0x95b8))).map Grid.toRows)
private def box5674_13_gram12_run16 : Option (Grid 12) := box5674_13_gram12_run16Rows.map Grid.ofRows
private theorem box5674_13_gram12_run16_eq : (box5674_13_gram12_run8.bind (run row5674Orientation.signs 1 0x95b8)) = box5674_13_gram12_run16 := by decide +kernel

private theorem box5674_13_gram12_run : box5674_13_gram11_left.bind (run row5674Orientation.signs 17 0x95b880918031987081948091987080918041803140318194b293b932439140919261) = box5674_13_gram12_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x95b880918031987081948091987080918041803140318194b293b932439140919261 box5674_13_gram12_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x95b880918031987081948091987080918041 box5674_13_gram12_run8_eq (box5674_13_gram12_run16_eq))

private def box5674_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram12_run16 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5674_13_gram12_left : Option (Grid 12) := box5674_13_gram12_leftRows.map Grid.ofRows
private theorem box5674_13_gram12_left_eq : splitChild? row5674Orientation.signs box5674_13_gram12_run16 0 0 3 9 (-149621422520732) false = box5674_13_gram12_left := by decide +kernel

private def box5674_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram12_run16 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5674_13_gram12_right : Option (Grid 12) := box5674_13_gram12_rightRows.map Grid.ofRows
private theorem box5674_13_gram12_right_eq : splitChild? row5674Orientation.signs box5674_13_gram12_run16 0 0 3 9 (-149621422520732) true = box5674_13_gram12_right := by decide +kernel

private def box5674_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram12_left.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397b3967693b2939063b932439190319870))).map Grid.toRows)
private def box5674_13_gram13_run0 : Option (Grid 12) := box5674_13_gram13_run0Rows.map Grid.ofRows
private theorem box5674_13_gram13_run0_eq : (box5674_13_gram12_left.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397b3967693b2939063b932439190319870)) = box5674_13_gram13_run0 := by decide +kernel

private def box5674_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run0.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397))).map Grid.toRows)
private def box5674_13_gram13_run8 : Option (Grid 12) := box5674_13_gram13_run8Rows.map Grid.ofRows
private theorem box5674_13_gram13_run8_eq : (box5674_13_gram13_run0.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397)) = box5674_13_gram13_run8 := by decide +kernel

private def box5674_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run8.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b932))).map Grid.toRows)
private def box5674_13_gram13_run16 : Option (Grid 12) := box5674_13_gram13_run16Rows.map Grid.ofRows
private theorem box5674_13_gram13_run16_eq : (box5674_13_gram13_run8.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b932)) = box5674_13_gram13_run16 := by decide +kernel

private def box5674_13_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run16.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b932603292613261))).map Grid.toRows)
private def box5674_13_gram13_run24 : Option (Grid 12) := box5674_13_gram13_run24Rows.map Grid.ofRows
private theorem box5674_13_gram13_run24_eq : (box5674_13_gram13_run16.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b932603292613261)) = box5674_13_gram13_run24 := by decide +kernel

private def box5674_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run24.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396))).map Grid.toRows)
private def box5674_13_gram13_run32 : Option (Grid 12) := box5674_13_gram13_run32Rows.map Grid.ofRows
private theorem box5674_13_gram13_run32_eq : (box5674_13_gram13_run24.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396)) = box5674_13_gram13_run32 := by decide +kernel

private def box5674_13_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run32.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062))).map Grid.toRows)
private def box5674_13_gram13_run40 : Option (Grid 12) := box5674_13_gram13_run40Rows.map Grid.ofRows
private theorem box5674_13_gram13_run40_eq : (box5674_13_gram13_run32.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062)) = box5674_13_gram13_run40 := by decide +kernel

private def box5674_13_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run40.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b932))).map Grid.toRows)
private def box5674_13_gram13_run48 : Option (Grid 12) := box5674_13_gram13_run48Rows.map Grid.ofRows
private theorem box5674_13_gram13_run48_eq : (box5674_13_gram13_run40.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b062b291b031b396b184b162b062b932)) = box5674_13_gram13_run48 := by decide +kernel

private def box5674_13_gram13_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram13_run48.bind (run row5674Orientation.signs 5 0x6320321021b6b184b430))).map Grid.toRows)
private def box5674_13_gram13_run56 : Option (Grid 12) := box5674_13_gram13_run56Rows.map Grid.ofRows
private theorem box5674_13_gram13_run56_eq : (box5674_13_gram13_run48.bind (run row5674Orientation.signs 5 0x6320321021b6b184b430)) = box5674_13_gram13_run56 := by decide +kernel

private theorem box5674_13_gram13_run : box5674_13_gram12_left.bind (run row5674Orientation.signs 61 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397b3967693b2939063b932439190319870) = box5674_13_gram13_run56 :=
  run_from_eq row5674Orientation.signs 8 53 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397b3967693b2939063b932439190319870 box5674_13_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 45 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397 box5674_13_gram13_run8_eq (run_from_eq row5674Orientation.signs 8 37 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b932 box5674_13_gram13_run16_eq (run_from_eq row5674Orientation.signs 8 29 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b932603292613261 box5674_13_gram13_run24_eq (run_from_eq row5674Orientation.signs 8 21 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396 box5674_13_gram13_run32_eq (run_from_eq row5674Orientation.signs 8 13 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062 box5674_13_gram13_run40_eq (run_from_eq row5674Orientation.signs 8 5 0x6320321021b6b184b430b062b291b031b396b184b162b062b932 box5674_13_gram13_run48_eq (box5674_13_gram13_run56_eq)))))))

def box5674_13_gram13 : Tree 12 := .close 61 0x6320321021b6b184b430b062b291b031b396b184b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210a097b0a6b396b2a3ba939063b062b93260329261326121903210b396a295a693b263a063b9324091926132614031219095b8a697a397b3967693b2939063b932439190319870
private theorem box5674_13_gram13_checked : box5674_13_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram13_run (by decide +kernel)

private def box5674_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram12_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b9329261213095b8a397b3963296a295b293b9329870))).map Grid.toRows)
private def box5674_13_gram14_run0 : Option (Grid 12) := box5674_13_gram14_run0Rows.map Grid.ofRows
private theorem box5674_13_gram14_run0_eq : (box5674_13_gram12_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b9329261213095b8a397b3963296a295b293b9329870)) = box5674_13_gram14_run0 := by decide +kernel

private def box5674_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram14_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b93292612130))).map Grid.toRows)
private def box5674_13_gram14_run8 : Option (Grid 12) := box5674_13_gram14_run8Rows.map Grid.ofRows
private theorem box5674_13_gram14_run8_eq : (box5674_13_gram14_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b93292612130)) = box5674_13_gram14_run8 := by decide +kernel

private def box5674_13_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram14_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3))).map Grid.toRows)
private def box5674_13_gram14_run16 : Option (Grid 12) := box5674_13_gram14_run16Rows.map Grid.ofRows
private theorem box5674_13_gram14_run16_eq : (box5674_13_gram14_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3)) = box5674_13_gram14_run16 := by decide +kernel

private def box5674_13_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram14_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a132))).map Grid.toRows)
private def box5674_13_gram14_run24 : Option (Grid 12) := box5674_13_gram14_run24Rows.map Grid.ofRows
private theorem box5674_13_gram14_run24_eq : (box5674_13_gram14_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a132)) = box5674_13_gram14_run24 := by decide +kernel

private def box5674_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram14_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295))).map Grid.toRows)
private def box5674_13_gram14_run32 : Option (Grid 12) := box5674_13_gram14_run32Rows.map Grid.ofRows
private theorem box5674_13_gram14_run32_eq : (box5674_13_gram14_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295)) = box5674_13_gram14_run32 := by decide +kernel

private def box5674_13_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram14_run32.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2))).map Grid.toRows)
private def box5674_13_gram14_run40 : Option (Grid 12) := box5674_13_gram14_run40Rows.map Grid.ofRows
private theorem box5674_13_gram14_run40_eq : (box5674_13_gram14_run32.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3ba93729395a2b3a2)) = box5674_13_gram14_run40 := by decide +kernel

private def box5674_13_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram14_run40.bind (run row5674Orientation.signs 1 0x72a9))).map Grid.toRows)
private def box5674_13_gram14_run48 : Option (Grid 12) := box5674_13_gram14_run48Rows.map Grid.ofRows
private theorem box5674_13_gram14_run48_eq : (box5674_13_gram14_run40.bind (run row5674Orientation.signs 1 0x72a9)) = box5674_13_gram14_run48 := by decide +kernel

private theorem box5674_13_gram14_run : box5674_13_gram12_right.bind (run row5674Orientation.signs 49 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b9329261213095b8a397b3963296a295b293b9329870) = box5674_13_gram14_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b9329261213095b8a397b3963296a295b293b9329870 box5674_13_gram14_run0_eq (run_from_eq row5674Orientation.signs 8 33 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b93292612130 box5674_13_gram14_run8_eq (run_from_eq row5674Orientation.signs 8 25 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3 box5674_13_gram14_run16_eq (run_from_eq row5674Orientation.signs 8 17 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a132 box5674_13_gram14_run24_eq (run_from_eq row5674Orientation.signs 8 9 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295 box5674_13_gram14_run32_eq (run_from_eq row5674Orientation.signs 8 1 0x72a992a5a295a2b3b2a3ba93729395a2b3a2 box5674_13_gram14_run40_eq (box5674_13_gram14_run48_eq))))))

def box5674_13_gram14 : Tree 12 := .close 49 0x72a992a5a295a2b3b2a3ba93729395a2b3a2b932926195212130321051a93296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a295a2b3b2a3ba93a293a1935062b9329261213095b8a397b3963296a295b293b9329870
private theorem box5674_13_gram14_checked : box5674_13_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram14_run (by decide +kernel)

def box5674_13_gram12 : Tree 12 := .split 17 0x95b880918031987081948091987080918041803140318194b293b932439140919261 3 9 (-149621422520732) box5674_13_gram13 box5674_13_gram14
private theorem box5674_13_gram12_checked : box5674_13_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram12_run box5674_13_gram12_left_eq box5674_13_gram12_right_eq box5674_13_gram13_checked box5674_13_gram14_checked

private theorem box5674_13_gram15_run : box5674_13_gram11_right.bind (run row5674Orientation.signs 0 0x0) = box5674_13_gram11_right :=
  run_from_zero row5674Orientation.signs 0 box5674_13_gram11_right

private def box5674_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram11_right 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5674_13_gram15_left : Option (Grid 12) := box5674_13_gram15_leftRows.map Grid.ofRows
private theorem box5674_13_gram15_left_eq : splitChild? row5674Orientation.signs box5674_13_gram11_right 0 0 3 9 (-149621422520732) false = box5674_13_gram15_left := by decide +kernel

private def box5674_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram11_right 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5674_13_gram15_right : Option (Grid 12) := box5674_13_gram15_rightRows.map Grid.ofRows
private theorem box5674_13_gram15_right_eq : splitChild? row5674Orientation.signs box5674_13_gram11_right 0 0 3 9 (-149621422520732) true = box5674_13_gram15_right := by decide +kernel

private def box5674_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram15_left.bind (run row5674Orientation.signs 8 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b2936193609390638043b932439140919031))).map Grid.toRows)
private def box5674_13_gram16_run0 : Option (Grid 12) := box5674_13_gram16_run0Rows.map Grid.ofRows
private theorem box5674_13_gram16_run0_eq : (box5674_13_gram15_left.bind (run row5674Orientation.signs 8 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b2936193609390638043b932439140919031)) = box5674_13_gram16_run0 := by decide +kernel

private def box5674_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram16_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b293))).map Grid.toRows)
private def box5674_13_gram16_run8 : Option (Grid 12) := box5674_13_gram16_run8Rows.map Grid.ofRows
private theorem box5674_13_gram16_run8_eq : (box5674_13_gram16_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b293)) = box5674_13_gram16_run8 := by decide +kernel

private def box5674_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram16_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b430b396819440b3b062b93298703210b396b243))).map Grid.toRows)
private def box5674_13_gram16_run16 : Option (Grid 12) := box5674_13_gram16_run16Rows.map Grid.ofRows
private theorem box5674_13_gram16_run16_eq : (box5674_13_gram16_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b430b396819440b3b062b93298703210b396b243)) = box5674_13_gram16_run16 := by decide +kernel

private def box5674_13_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram16_run16.bind (run row5674Orientation.signs 5 0x321021b6b184b430b396))).map Grid.toRows)
private def box5674_13_gram16_run24 : Option (Grid 12) := box5674_13_gram16_run24Rows.map Grid.ofRows
private theorem box5674_13_gram16_run24_eq : (box5674_13_gram16_run16.bind (run row5674Orientation.signs 5 0x321021b6b184b430b396)) = box5674_13_gram16_run24 := by decide +kernel

private theorem box5674_13_gram16_run : box5674_13_gram15_left.bind (run row5674Orientation.signs 29 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b2936193609390638043b932439140919031) = box5674_13_gram16_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b2936193609390638043b932439140919031 box5674_13_gram16_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b293 box5674_13_gram16_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x321021b6b184b430b396819440b3b062b93298703210b396b243 box5674_13_gram16_run16_eq (box5674_13_gram16_run24_eq)))

def box5674_13_gram16 : Tree 12 := .close 29 0x321021b6b184b430b396819440b3b062b93298703210b396b243b93242913261804142902190b396b2936193609390638043b932439140919031
private theorem box5674_13_gram16_checked : box5674_13_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram16_run (by decide +kernel)

private def box5674_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram15_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3ba93b293213053a9a397b3963296b932))).map Grid.toRows)
private def box5674_13_gram17_run0 : Option (Grid 12) := box5674_13_gram17_run0Rows.map Grid.ofRows
private theorem box5674_13_gram17_run0_eq : (box5674_13_gram15_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3ba93b293213053a9a397b3963296b932)) = box5674_13_gram17_run0 := by decide +kernel

private def box5674_13_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram17_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3))).map Grid.toRows)
private def box5674_13_gram17_run8 : Option (Grid 12) := box5674_13_gram17_run8Rows.map Grid.ofRows
private theorem box5674_13_gram17_run8_eq : (box5674_13_gram17_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3)) = box5674_13_gram17_run8 := by decide +kernel

private def box5674_13_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram17_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_13_gram17_run16 : Option (Grid 12) := box5674_13_gram17_run16Rows.map Grid.ofRows
private theorem box5674_13_gram17_run16_eq : (box5674_13_gram17_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3)) = box5674_13_gram17_run16 := by decide +kernel

private def box5674_13_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram17_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_13_gram17_run24 : Option (Grid 12) := box5674_13_gram17_run24Rows.map Grid.ofRows
private theorem box5674_13_gram17_run24_eq : (box5674_13_gram17_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba93)) = box5674_13_gram17_run24 := by decide +kernel

private def box5674_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram17_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_13_gram17_run32 : Option (Grid 12) := box5674_13_gram17_run32Rows.map Grid.ofRows
private theorem box5674_13_gram17_run32_eq : (box5674_13_gram17_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba93)) = box5674_13_gram17_run32 := by decide +kernel

private def box5674_13_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram17_run32.bind (run row5674Orientation.signs 5 0x72a992a5a295a2b3b2a3))).map Grid.toRows)
private def box5674_13_gram17_run40 : Option (Grid 12) := box5674_13_gram17_run40Rows.map Grid.ofRows
private theorem box5674_13_gram17_run40_eq : (box5674_13_gram17_run32.bind (run row5674Orientation.signs 5 0x72a992a5a295a2b3b2a3)) = box5674_13_gram17_run40 := by decide +kernel

private theorem box5674_13_gram17_run : box5674_13_gram15_right.bind (run row5674Orientation.signs 45 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3ba93b293213053a9a397b3963296b932) = box5674_13_gram17_run40 :=
  run_from_eq row5674Orientation.signs 8 37 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3ba93b293213053a9a397b3963296b932 box5674_13_gram17_run0_eq (run_from_eq row5674Orientation.signs 8 29 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3 box5674_13_gram17_run8_eq (run_from_eq row5674Orientation.signs 8 21 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3 box5674_13_gram17_run16_eq (run_from_eq row5674Orientation.signs 8 13 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba93 box5674_13_gram17_run24_eq (run_from_eq row5674Orientation.signs 8 5 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba93 box5674_13_gram17_run32_eq (box5674_13_gram17_run40_eq)))))

def box5674_13_gram17 : Tree 12 := .close 45 0x72a992a5a295a2b3b2a3729395a2b3a2ba32a295a2b3b2a3ba9395a2b3a2b9323210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a29595b3a2b3ba93b293213053a9a397b3963296b932
private theorem box5674_13_gram17_checked : box5674_13_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram17_run (by decide +kernel)

def box5674_13_gram15 : Tree 12 := .split 0 0x0 3 9 (-149621422520732) box5674_13_gram16 box5674_13_gram17
private theorem box5674_13_gram15_checked : box5674_13_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram15_run box5674_13_gram15_left_eq box5674_13_gram15_right_eq box5674_13_gram16_checked box5674_13_gram17_checked

def box5674_13_gram11 : Tree 12 := .split 1 0x98a7 1 9 (47988577691840) box5674_13_gram12 box5674_13_gram15
private theorem box5674_13_gram11_checked : box5674_13_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram11_run box5674_13_gram11_left_eq box5674_13_gram11_right_eq box5674_13_gram12_checked box5674_13_gram15_checked

private def box5674_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram10_right.bind (run row5674Orientation.signs 5 0x7163a063a697a3977693))).map Grid.toRows)
private def box5674_13_gram18_run0 : Option (Grid 12) := box5674_13_gram18_run0Rows.map Grid.ofRows
private theorem box5674_13_gram18_run0_eq : (box5674_13_gram10_right.bind (run row5674Orientation.signs 5 0x7163a063a697a3977693)) = box5674_13_gram18_run0 := by decide +kernel

private theorem box5674_13_gram18_run : box5674_13_gram10_right.bind (run row5674Orientation.signs 5 0x7163a063a697a3977693) = box5674_13_gram18_run0 :=
  box5674_13_gram18_run0_eq

private def box5674_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram18_run0 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5674_13_gram18_left : Option (Grid 12) := box5674_13_gram18_leftRows.map Grid.ofRows
private theorem box5674_13_gram18_left_eq : splitChild? row5674Orientation.signs box5674_13_gram18_run0 0 0 1 9 (47988577691840) false = box5674_13_gram18_left := by decide +kernel

private def box5674_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram18_run0 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5674_13_gram18_right : Option (Grid 12) := box5674_13_gram18_rightRows.map Grid.ofRows
private theorem box5674_13_gram18_right_eq : splitChild? row5674Orientation.signs box5674_13_gram18_run0 0 0 1 9 (47988577691840) true = box5674_13_gram18_right := by decide +kernel

private def box5674_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram18_left.bind (run row5674Orientation.signs 8 0x8041819440319870a295b293439140919261))).map Grid.toRows)
private def box5674_13_gram19_run0 : Option (Grid 12) := box5674_13_gram19_run0Rows.map Grid.ofRows
private theorem box5674_13_gram19_run0_eq : (box5674_13_gram18_left.bind (run row5674Orientation.signs 8 0x8041819440319870a295b293439140919261)) = box5674_13_gram19_run0 := by decide +kernel

private def box5674_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram19_run0.bind (run row5674Orientation.signs 1 0x8041))).map Grid.toRows)
private def box5674_13_gram19_run8 : Option (Grid 12) := box5674_13_gram19_run8Rows.map Grid.ofRows
private theorem box5674_13_gram19_run8_eq : (box5674_13_gram19_run0.bind (run row5674Orientation.signs 1 0x8041)) = box5674_13_gram19_run8 := by decide +kernel

private theorem box5674_13_gram19_run : box5674_13_gram18_left.bind (run row5674Orientation.signs 9 0x8041819440319870a295b293439140919261) = box5674_13_gram19_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x8041819440319870a295b293439140919261 box5674_13_gram19_run0_eq (box5674_13_gram19_run8_eq)

private def box5674_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram19_run8 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5674_13_gram19_left : Option (Grid 12) := box5674_13_gram19_leftRows.map Grid.ofRows
private theorem box5674_13_gram19_left_eq : splitChild? row5674Orientation.signs box5674_13_gram19_run8 0 0 3 9 (-149621422520732) false = box5674_13_gram19_left := by decide +kernel

private def box5674_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram19_run8 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5674_13_gram19_right : Option (Grid 12) := box5674_13_gram19_rightRows.map Grid.ofRows
private theorem box5674_13_gram19_right_eq : splitChild? row5674Orientation.signs box5674_13_gram19_run8 0 0 3 9 (-149621422520732) true = box5674_13_gram19_right := by decide +kernel

private def box5674_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram19_left.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697a097b396769390638043b93243919031))).map Grid.toRows)
private def box5674_13_gram20_run0 : Option (Grid 12) := box5674_13_gram20_run0Rows.map Grid.ofRows
private theorem box5674_13_gram20_run0_eq : (box5674_13_gram19_left.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697a097b396769390638043b93243919031)) = box5674_13_gram20_run0 := by decide +kernel

private def box5674_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run0.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697))).map Grid.toRows)
private def box5674_13_gram20_run8 : Option (Grid 12) := box5674_13_gram20_run8Rows.map Grid.ofRows
private theorem box5674_13_gram20_run8_eq : (box5674_13_gram20_run0.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697)) = box5674_13_gram20_run8 := by decide +kernel

private def box5674_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run8.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b9326032326121909870))).map Grid.toRows)
private def box5674_13_gram20_run16 : Option (Grid 12) := box5674_13_gram20_run16Rows.map Grid.ofRows
private theorem box5674_13_gram20_run16_eq : (box5674_13_gram20_run8.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b9326032326121909870)) = box5674_13_gram20_run16 := by decide +kernel

private def box5674_13_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run16.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194))).map Grid.toRows)
private def box5674_13_gram20_run24 : Option (Grid 12) := box5674_13_gram20_run24Rows.map Grid.ofRows
private theorem box5674_13_gram20_run24_eq : (box5674_13_gram20_run16.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194)) = box5674_13_gram20_run24 := by decide +kernel

private def box5674_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run24.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932))).map Grid.toRows)
private def box5674_13_gram20_run32 : Option (Grid 12) := box5674_13_gram20_run32Rows.map Grid.ofRows
private theorem box5674_13_gram20_run32_eq : (box5674_13_gram20_run24.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932)) = box5674_13_gram20_run32 := by decide +kernel

private def box5674_13_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run32.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b2913261))).map Grid.toRows)
private def box5674_13_gram20_run40 : Option (Grid 12) := box5674_13_gram20_run40Rows.map Grid.ofRows
private theorem box5674_13_gram20_run40_eq : (box5674_13_gram20_run32.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b2913261)) = box5674_13_gram20_run40 := by decide +kernel

private def box5674_13_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run40.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291))).map Grid.toRows)
private def box5674_13_gram20_run48 : Option (Grid 12) := box5674_13_gram20_run48Rows.map Grid.ofRows
private theorem box5674_13_gram20_run48_eq : (box5674_13_gram20_run40.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291)) = box5674_13_gram20_run48 := by decide +kernel

private def box5674_13_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run48.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b9619261))).map Grid.toRows)
private def box5674_13_gram20_run56 : Option (Grid 12) := box5674_13_gram20_run56Rows.map Grid.ofRows
private theorem box5674_13_gram20_run56_eq : (box5674_13_gram20_run48.bind (run row5674Orientation.signs 8 0x321021b6b1842190b430b062b291b9619261)) = box5674_13_gram20_run56 := by decide +kernel

private def box5674_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram20_run56.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_13_gram20_run64 : Option (Grid 12) := box5674_13_gram20_run64Rows.map Grid.ofRows
private theorem box5674_13_gram20_run64_eq : (box5674_13_gram20_run56.bind (run row5674Orientation.signs 1 0x3210)) = box5674_13_gram20_run64 := by decide +kernel

private theorem box5674_13_gram20_run : box5674_13_gram19_left.bind (run row5674Orientation.signs 65 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697a097b396769390638043b93243919031) = box5674_13_gram20_run64 :=
  run_from_eq row5674Orientation.signs 8 57 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697a097b396769390638043b93243919031 box5674_13_gram20_run0_eq (run_from_eq row5674Orientation.signs 8 49 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697 box5674_13_gram20_run8_eq (run_from_eq row5674Orientation.signs 8 41 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b9326032326121909870 box5674_13_gram20_run16_eq (run_from_eq row5674Orientation.signs 8 33 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194 box5674_13_gram20_run24_eq (run_from_eq row5674Orientation.signs 8 25 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932 box5674_13_gram20_run32_eq (run_from_eq row5674Orientation.signs 8 17 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b2913261 box5674_13_gram20_run40_eq (run_from_eq row5674Orientation.signs 8 9 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291 box5674_13_gram20_run48_eq (run_from_eq row5674Orientation.signs 8 1 0x321021b6b1842190b430b062b291b9619261 box5674_13_gram20_run56_eq (box5674_13_gram20_run64_eq))))))))

def box5674_13_gram20 : Tree 12 := .close 65 0x321021b6b1842190b430b062b291b96192613261b031b9212190b1849063b162b291b430b396b184b062b9326032b29132612190b4303210b0a6b396b184b062b932603292612190b4303210b0a6b3968194b2639063b062b93260323261219098703210b26340919261326140312190a697a097b396769390638043b93243919031
private theorem box5674_13_gram20_checked : box5674_13_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram20_run (by decide +kernel)

private def box5674_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram19_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b932409192612130a697a39732967693b293a2939063))).map Grid.toRows)
private def box5674_13_gram21_run0 : Option (Grid 12) := box5674_13_gram21_run0Rows.map Grid.ofRows
private theorem box5674_13_gram21_run0_eq : (box5674_13_gram19_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b932409192612130a697a39732967693b293a2939063)) = box5674_13_gram21_run0 := by decide +kernel

private def box5674_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b93240919261))).map Grid.toRows)
private def box5674_13_gram21_run8 : Option (Grid 12) := box5674_13_gram21_run8Rows.map Grid.ofRows
private theorem box5674_13_gram21_run8_eq : (box5674_13_gram21_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b93240919261)) = box5674_13_gram21_run8 := by decide +kernel

private def box5674_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210))).map Grid.toRows)
private def box5674_13_gram21_run16 : Option (Grid 12) := box5674_13_gram21_run16Rows.map Grid.ofRows
private theorem box5674_13_gram21_run16_eq : (box5674_13_gram21_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210)) = box5674_13_gram21_run16 := by decide +kernel

private def box5674_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293))).map Grid.toRows)
private def box5674_13_gram21_run24 : Option (Grid 12) := box5674_13_gram21_run24Rows.map Grid.ofRows
private theorem box5674_13_gram21_run24_eq : (box5674_13_gram21_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293)) = box5674_13_gram21_run24 := by decide +kernel

private def box5674_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210))).map Grid.toRows)
private def box5674_13_gram21_run32 : Option (Grid 12) := box5674_13_gram21_run32Rows.map Grid.ofRows
private theorem box5674_13_gram21_run32_eq : (box5674_13_gram21_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210)) = box5674_13_gram21_run32 := by decide +kernel

private def box5674_13_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba939063))).map Grid.toRows)
private def box5674_13_gram21_run40 : Option (Grid 12) := box5674_13_gram21_run40Rows.map Grid.ofRows
private theorem box5674_13_gram21_run40_eq : (box5674_13_gram21_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba939063)) = box5674_13_gram21_run40 := by decide +kernel

private def box5674_13_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b062))).map Grid.toRows)
private def box5674_13_gram21_run48 : Option (Grid 12) := box5674_13_gram21_run48Rows.map Grid.ofRows
private theorem box5674_13_gram21_run48_eq : (box5674_13_gram21_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b062)) = box5674_13_gram21_run48 := by decide +kernel

private def box5674_13_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b430))).map Grid.toRows)
private def box5674_13_gram21_run56 : Option (Grid 12) := box5674_13_gram21_run56Rows.map Grid.ofRows
private theorem box5674_13_gram21_run56_eq : (box5674_13_gram21_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b430)) = box5674_13_gram21_run56 := by decide +kernel

private def box5674_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296))).map Grid.toRows)
private def box5674_13_gram21_run64 : Option (Grid 12) := box5674_13_gram21_run64Rows.map Grid.ofRows
private theorem box5674_13_gram21_run64_eq : (box5674_13_gram21_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296)) = box5674_13_gram21_run64 := by decide +kernel

private def box5674_13_gram21_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run64.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1))).map Grid.toRows)
private def box5674_13_gram21_run72 : Option (Grid 12) := box5674_13_gram21_run72Rows.map Grid.ofRows
private theorem box5674_13_gram21_run72_eq : (box5674_13_gram21_run64.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a37593729353b295b192b1)) = box5674_13_gram21_run72 := by decide +kernel

private def box5674_13_gram21_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram21_run72.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_13_gram21_run80 : Option (Grid 12) := box5674_13_gram21_run80Rows.map Grid.ofRows
private theorem box5674_13_gram21_run80_eq : (box5674_13_gram21_run72.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_13_gram21_run80 := by decide +kernel

private theorem box5674_13_gram21_run : box5674_13_gram19_right.bind (run row5674Orientation.signs 81 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b932409192612130a697a39732967693b293a2939063) = box5674_13_gram21_run80 :=
  run_from_eq row5674Orientation.signs 8 73 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b932409192612130a697a39732967693b293a2939063 box5674_13_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 65 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b93240919261 box5674_13_gram21_run8_eq (run_from_eq row5674Orientation.signs 8 57 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210 box5674_13_gram21_run16_eq (run_from_eq row5674Orientation.signs 8 49 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293 box5674_13_gram21_run24_eq (run_from_eq row5674Orientation.signs 8 41 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210 box5674_13_gram21_run32_eq (run_from_eq row5674Orientation.signs 8 33 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba939063 box5674_13_gram21_run40_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b062 box5674_13_gram21_run48_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b430 box5674_13_gram21_run56_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296 box5674_13_gram21_run64_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a2b395a37593729353b295b192b1 box5674_13_gram21_run72_eq (box5674_13_gram21_run80_eq))))))))))

def box5674_13_gram21 : Tree 12 := .close 81 0x72a5a295a2b395a37593729353b295b192b1b961b261b231b92121303210b3963296b18451b3ba93b162b932b2919261b43021305320321053a9b3963296b184b0625062b0919261b430b184b2a3ba93906395a2b162b062b9326032b43021303210b0a6b39632968194a2b3b2a3ba93a293a063b062b93260329261987021303210b3963296a295804395a2b932409192612130a697a39732967693b293a2939063
private theorem box5674_13_gram21_checked : box5674_13_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram21_run (by decide +kernel)

def box5674_13_gram19 : Tree 12 := .split 9 0x8041819440319870a295b293439140919261 3 9 (-149621422520732) box5674_13_gram20 box5674_13_gram21
private theorem box5674_13_gram19_checked : box5674_13_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram19_run box5674_13_gram19_left_eq box5674_13_gram19_right_eq box5674_13_gram20_checked box5674_13_gram21_checked

private def box5674_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram18_right.bind (run row5674Orientation.signs 4 0x8041403180434391))).map Grid.toRows)
private def box5674_13_gram22_run0 : Option (Grid 12) := box5674_13_gram22_run0Rows.map Grid.ofRows
private theorem box5674_13_gram22_run0_eq : (box5674_13_gram18_right.bind (run row5674Orientation.signs 4 0x8041403180434391)) = box5674_13_gram22_run0 := by decide +kernel

private theorem box5674_13_gram22_run : box5674_13_gram18_right.bind (run row5674Orientation.signs 4 0x8041403180434391) = box5674_13_gram22_run0 :=
  box5674_13_gram22_run0_eq

private def box5674_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram22_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5674_13_gram22_left : Option (Grid 12) := box5674_13_gram22_leftRows.map Grid.ofRows
private theorem box5674_13_gram22_left_eq : splitChild? row5674Orientation.signs box5674_13_gram22_run0 0 0 3 9 (-149621422520732) false = box5674_13_gram22_left := by decide +kernel

private def box5674_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram22_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5674_13_gram22_right : Option (Grid 12) := box5674_13_gram22_rightRows.map Grid.ofRows
private theorem box5674_13_gram22_right_eq : splitChild? row5674Orientation.signs box5674_13_gram22_run0 0 0 3 9 (-149621422520732) true = box5674_13_gram22_right := by decide +kernel

private def box5674_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram22_left.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293a1936093917390638043439140919031))).map Grid.toRows)
private def box5674_13_gram23_run0 : Option (Grid 12) := box5674_13_gram23_run0Rows.map Grid.ofRows
private theorem box5674_13_gram23_run0_eq : (box5674_13_gram22_left.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293a1936093917390638043439140919031)) = box5674_13_gram23_run0 := by decide +kernel

private def box5674_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run0.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293))).map Grid.toRows)
private def box5674_13_gram23_run8 : Option (Grid 12) := box5674_13_gram23_run8Rows.map Grid.ofRows
private theorem box5674_13_gram23_run8_eq : (box5674_13_gram23_run0.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293)) = box5674_13_gram23_run8 := by decide +kernel

private def box5674_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run8.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031))).map Grid.toRows)
private def box5674_13_gram23_run16 : Option (Grid 12) := box5674_13_gram23_run16Rows.map Grid.ofRows
private theorem box5674_13_gram23_run16_eq : (box5674_13_gram23_run8.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031)) = box5674_13_gram23_run16 := by decide +kernel

private def box5674_13_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run16.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163))).map Grid.toRows)
private def box5674_13_gram23_run24 : Option (Grid 12) := box5674_13_gram23_run24Rows.map Grid.ofRows
private theorem box5674_13_gram23_run24_eq : (box5674_13_gram23_run16.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163)) = box5674_13_gram23_run24 := by decide +kernel

private def box5674_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run24.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6))).map Grid.toRows)
private def box5674_13_gram23_run32 : Option (Grid 12) := box5674_13_gram23_run32Rows.map Grid.ofRows
private theorem box5674_13_gram23_run32_eq : (box5674_13_gram23_run24.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6)) = box5674_13_gram23_run32 := by decide +kernel

private def box5674_13_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run32.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291))).map Grid.toRows)
private def box5674_13_gram23_run40 : Option (Grid 12) := box5674_13_gram23_run40Rows.map Grid.ofRows
private theorem box5674_13_gram23_run40_eq : (box5674_13_gram23_run32.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291)) = box5674_13_gram23_run40 := by decide +kernel

private def box5674_13_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run40.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b3))).map Grid.toRows)
private def box5674_13_gram23_run48 : Option (Grid 12) := box5674_13_gram23_run48Rows.map Grid.ofRows
private theorem box5674_13_gram23_run48_eq : (box5674_13_gram23_run40.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b3)) = box5674_13_gram23_run48 := by decide +kernel

private def box5674_13_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run48.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b261))).map Grid.toRows)
private def box5674_13_gram23_run56 : Option (Grid 12) := box5674_13_gram23_run56Rows.map Grid.ofRows
private theorem box5674_13_gram23_run56_eq : (box5674_13_gram23_run48.bind (run row5674Orientation.signs 8 0x90a5a0b3b04350b250a2a092b062ba52a291b261)) = box5674_13_gram23_run56 := by decide +kernel

private def box5674_13_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram23_run56.bind (run row5674Orientation.signs 2 0x90a5a0b3))).map Grid.toRows)
private def box5674_13_gram23_run64 : Option (Grid 12) := box5674_13_gram23_run64Rows.map Grid.ofRows
private theorem box5674_13_gram23_run64_eq : (box5674_13_gram23_run56.bind (run row5674Orientation.signs 2 0x90a5a0b3)) = box5674_13_gram23_run64 := by decide +kernel

private theorem box5674_13_gram23_run : box5674_13_gram22_left.bind (run row5674Orientation.signs 66 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293a1936093917390638043439140919031) = box5674_13_gram23_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293a1936093917390638043439140919031 box5674_13_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293 box5674_13_gram23_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031 box5674_13_gram23_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163 box5674_13_gram23_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6 box5674_13_gram23_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291 box5674_13_gram23_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b3 box5674_13_gram23_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x90a5a0b3b04350b250a2a092b062ba52a291b261 box5674_13_gram23_run56_eq (box5674_13_gram23_run64_eq))))))))

def box5674_13_gram23 : Tree 12 := .close 66 0x90a5a0b3b04350b250a2a092b062ba52a291b26195212190b230b130b396a295b184a1b351b3b04395a2b162b062b9324391a291409190312190b4305320321051a9b0a6b396a176a29581946193609391737163b243b0625062b9324391429140919031429021909870a697a397a0977693b293a1936093917390638043439140919031
private theorem box5674_13_gram23_checked : box5674_13_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram23_run (by decide +kernel)

private def box5674_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram22_right.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396a295b293a293a193b9322130a3973296))).map Grid.toRows)
private def box5674_13_gram24_run0 : Option (Grid 12) := box5674_13_gram24_run0Rows.map Grid.ofRows
private theorem box5674_13_gram24_run0_eq : (box5674_13_gram22_right.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396a295b293a293a193b9322130a3973296)) = box5674_13_gram24_run0 := by decide +kernel

private def box5674_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_run0.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396))).map Grid.toRows)
private def box5674_13_gram24_run8 : Option (Grid 12) := box5674_13_gram24_run8Rows.map Grid.ofRows
private theorem box5674_13_gram24_run8_eq : (box5674_13_gram24_run0.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396)) = box5674_13_gram24_run8 := by decide +kernel

private def box5674_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_run8.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295))).map Grid.toRows)
private def box5674_13_gram24_run16 : Option (Grid 12) := box5674_13_gram24_run16Rows.map Grid.ofRows
private theorem box5674_13_gram24_run16_eq : (box5674_13_gram24_run8.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295)) = box5674_13_gram24_run16 := by decide +kernel

private def box5674_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_run16.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba939063))).map Grid.toRows)
private def box5674_13_gram24_run24 : Option (Grid 12) := box5674_13_gram24_run24Rows.map Grid.ofRows
private theorem box5674_13_gram24_run24_eq : (box5674_13_gram24_run16.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba939063)) = box5674_13_gram24_run24 := by decide +kernel

private def box5674_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_run24.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b9329870))).map Grid.toRows)
private def box5674_13_gram24_run32 : Option (Grid 12) := box5674_13_gram24_run32Rows.map Grid.ofRows
private theorem box5674_13_gram24_run32_eq : (box5674_13_gram24_run24.bind (run row5674Orientation.signs 8 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b9329870)) = box5674_13_gram24_run32 := by decide +kernel

private def box5674_13_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_run32.bind (run row5674Orientation.signs 7 0xa132603221303210b396a2958194))).map Grid.toRows)
private def box5674_13_gram24_run40 : Option (Grid 12) := box5674_13_gram24_run40Rows.map Grid.ofRows
private theorem box5674_13_gram24_run40_eq : (box5674_13_gram24_run32.bind (run row5674Orientation.signs 7 0xa132603221303210b396a2958194)) = box5674_13_gram24_run40 := by decide +kernel

private theorem box5674_13_gram24_run : box5674_13_gram22_right.bind (run row5674Orientation.signs 47 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396a295b293a293a193b9322130a3973296) = box5674_13_gram24_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396a295b293a293a193b9322130a3973296 box5674_13_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 31 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396 box5674_13_gram24_run8_eq (run_from_eq row5674Orientation.signs 8 23 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295 box5674_13_gram24_run16_eq (run_from_eq row5674Orientation.signs 8 15 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba939063 box5674_13_gram24_run24_eq (run_from_eq row5674Orientation.signs 8 7 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b9329870 box5674_13_gram24_run32_eq (box5674_13_gram24_run40_eq)))))

private def box5674_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram24_run40 0 0 7 9 (-129650994827279) false).map Grid.toRows)
private def box5674_13_gram24_left : Option (Grid 12) := box5674_13_gram24_leftRows.map Grid.ofRows
private theorem box5674_13_gram24_left_eq : splitChild? row5674Orientation.signs box5674_13_gram24_run40 0 0 7 9 (-129650994827279) false = box5674_13_gram24_left := by decide +kernel

private def box5674_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram24_run40 0 0 7 9 (-129650994827279) true).map Grid.toRows)
private def box5674_13_gram24_right : Option (Grid 12) := box5674_13_gram24_rightRows.map Grid.ofRows
private theorem box5674_13_gram24_right_eq : splitChild? row5674Orientation.signs box5674_13_gram24_run40 0 0 7 9 (-129650994827279) true = box5674_13_gram24_right := by decide +kernel

private def box5674_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3ba9395a2b3a2b932a2b3b2a3ba93a397))).map Grid.toRows)
private def box5674_13_gram25_run0 : Option (Grid 12) := box5674_13_gram25_run0Rows.map Grid.ofRows
private theorem box5674_13_gram25_run0_eq : (box5674_13_gram24_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3ba9395a2b3a2b932a2b3b2a3ba93a397)) = box5674_13_gram25_run0 := by decide +kernel

private def box5674_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram25_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3))).map Grid.toRows)
private def box5674_13_gram25_run8 : Option (Grid 12) := box5674_13_gram25_run8Rows.map Grid.ofRows
private theorem box5674_13_gram25_run8_eq : (box5674_13_gram25_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3)) = box5674_13_gram25_run8 := by decide +kernel

private def box5674_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram25_run8.bind (run row5674Orientation.signs 2 0x329692a5))).map Grid.toRows)
private def box5674_13_gram25_run16 : Option (Grid 12) := box5674_13_gram25_run16Rows.map Grid.ofRows
private theorem box5674_13_gram25_run16_eq : (box5674_13_gram25_run8.bind (run row5674Orientation.signs 2 0x329692a5)) = box5674_13_gram25_run16 := by decide +kernel

private theorem box5674_13_gram25_run : box5674_13_gram24_left.bind (run row5674Orientation.signs 18 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3ba9395a2b3a2b932a2b3b2a3ba93a397) = box5674_13_gram25_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3ba9395a2b3a2b932a2b3b2a3ba93a397 box5674_13_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3 box5674_13_gram25_run8_eq (box5674_13_gram25_run16_eq))

def box5674_13_gram25 : Tree 12 := .close 18 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3ba9395a2b3a2b932a2b3b2a3ba93a397
private theorem box5674_13_gram25_checked : box5674_13_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram25_run (by decide +kernel)

private def box5674_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram24_right.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3b2a3ba937693729395a2b162b932a491))).map Grid.toRows)
private def box5674_13_gram26_run0 : Option (Grid 12) := box5674_13_gram26_run0Rows.map Grid.ofRows
private theorem box5674_13_gram26_run0_eq : (box5674_13_gram24_right.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3b2a3ba937693729395a2b162b932a491)) = box5674_13_gram26_run0 := by decide +kernel

private def box5674_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run0.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3))).map Grid.toRows)
private def box5674_13_gram26_run8 : Option (Grid 12) := box5674_13_gram26_run8Rows.map Grid.ofRows
private theorem box5674_13_gram26_run8_eq : (box5674_13_gram26_run0.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3)) = box5674_13_gram26_run8 := by decide +kernel

private def box5674_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run8.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041))).map Grid.toRows)
private def box5674_13_gram26_run16 : Option (Grid 12) := box5674_13_gram26_run16Rows.map Grid.ofRows
private theorem box5674_13_gram26_run16_eq : (box5674_13_gram26_run8.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041)) = box5674_13_gram26_run16 := by decide +kernel

private def box5674_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run16.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3))).map Grid.toRows)
private def box5674_13_gram26_run24 : Option (Grid 12) := box5674_13_gram26_run24Rows.map Grid.ofRows
private theorem box5674_13_gram26_run24_eq : (box5674_13_gram26_run16.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3)) = box5674_13_gram26_run24 := by decide +kernel

private def box5674_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run24.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062))).map Grid.toRows)
private def box5674_13_gram26_run32 : Option (Grid 12) := box5674_13_gram26_run32Rows.map Grid.ofRows
private theorem box5674_13_gram26_run32_eq : (box5674_13_gram26_run24.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062)) = box5674_13_gram26_run32 := by decide +kernel

private def box5674_13_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run32.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184))).map Grid.toRows)
private def box5674_13_gram26_run40 : Option (Grid 12) := box5674_13_gram26_run40Rows.map Grid.ofRows
private theorem box5674_13_gram26_run40_eq : (box5674_13_gram26_run32.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184)) = box5674_13_gram26_run40 := by decide +kernel

private def box5674_13_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run40.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b031))).map Grid.toRows)
private def box5674_13_gram26_run48 : Option (Grid 12) := box5674_13_gram26_run48Rows.map Grid.ofRows
private theorem box5674_13_gram26_run48_eq : (box5674_13_gram26_run40.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b031)) = box5674_13_gram26_run48 := by decide +kernel

private def box5674_13_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run48.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a2958194))).map Grid.toRows)
private def box5674_13_gram26_run56 : Option (Grid 12) := box5674_13_gram26_run56Rows.map Grid.ofRows
private theorem box5674_13_gram26_run56_eq : (box5674_13_gram26_run48.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a2958194)) = box5674_13_gram26_run56 := by decide +kernel

private def box5674_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run56.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590))).map Grid.toRows)
private def box5674_13_gram26_run64 : Option (Grid 12) := box5674_13_gram26_run64Rows.map Grid.ofRows
private theorem box5674_13_gram26_run64_eq : (box5674_13_gram26_run56.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590)) = box5674_13_gram26_run64 := by decide +kernel

private def box5674_13_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run64.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3))).map Grid.toRows)
private def box5674_13_gram26_run72 : Option (Grid 12) := box5674_13_gram26_run72Rows.map Grid.ofRows
private theorem box5674_13_gram26_run72_eq : (box5674_13_gram26_run64.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3)) = box5674_13_gram26_run72 := by decide +kernel

private def box5674_13_gram26_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run72.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297))).map Grid.toRows)
private def box5674_13_gram26_run80 : Option (Grid 12) := box5674_13_gram26_run80Rows.map Grid.ofRows
private theorem box5674_13_gram26_run80_eq : (box5674_13_gram26_run72.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297)) = box5674_13_gram26_run80 := by decide +kernel

private def box5674_13_gram26_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram26_run80.bind (run row5674Orientation.signs 2 0xa1b3a1b2))).map Grid.toRows)
private def box5674_13_gram26_run88 : Option (Grid 12) := box5674_13_gram26_run88Rows.map Grid.ofRows
private theorem box5674_13_gram26_run88_eq : (box5674_13_gram26_run80.bind (run row5674Orientation.signs 2 0xa1b3a1b2)) = box5674_13_gram26_run88 := by decide +kernel

private theorem box5674_13_gram26_run : box5674_13_gram24_right.bind (run row5674Orientation.signs 90 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3b2a3ba937693729395a2b162b932a491) = box5674_13_gram26_run88 :=
  run_from_eq row5674Orientation.signs 8 82 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3b2a3ba937693729395a2b162b932a491 box5674_13_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 74 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3 box5674_13_gram26_run8_eq (run_from_eq row5674Orientation.signs 8 66 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041 box5674_13_gram26_run16_eq (run_from_eq row5674Orientation.signs 8 58 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3 box5674_13_gram26_run24_eq (run_from_eq row5674Orientation.signs 8 50 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062 box5674_13_gram26_run32_eq (run_from_eq row5674Orientation.signs 8 42 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184 box5674_13_gram26_run40_eq (run_from_eq row5674Orientation.signs 8 34 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b031 box5674_13_gram26_run48_eq (run_from_eq row5674Orientation.signs 8 26 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a2958194 box5674_13_gram26_run56_eq (run_from_eq row5674Orientation.signs 8 18 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590 box5674_13_gram26_run64_eq (run_from_eq row5674Orientation.signs 8 10 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3 box5674_13_gram26_run72_eq (run_from_eq row5674Orientation.signs 8 2 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297 box5674_13_gram26_run80_eq (box5674_13_gram26_run88_eq)))))))))))

def box5674_13_gram26 : Tree 12 := .close 90 0xa1b3a1b2b3a2ba3232b1b261b23121303210a297329792b6b39672a5a295b184a2b3a1b3b9a3b2a3ba93729395a2b162b9327590b430213032103297b39672a5a29581949063b04395a250a2b062b9326032b03175909870213092b6b3963296a295b184a2b3b9a3b2a3ba93804395a2b162b062b932b43043a992b6b0a6b396a2b3b9a3b2a3ba93a493a063b062b932a4918041403143a9a697a397b396a295a2b3a1b3b2a3ba937693729395a2b162b932a491
private theorem box5674_13_gram26_checked : box5674_13_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram26_run (by decide +kernel)

def box5674_13_gram24 : Tree 12 := .split 47 0xa132603221303210b396a2958194a2b3a1b3b2a3ba9395a2b162b932987021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3ba93b29395a2b93221303210b396a295b293a293a193b9322130a3973296 7 9 (-129650994827279) box5674_13_gram25 box5674_13_gram26
private theorem box5674_13_gram24_checked : box5674_13_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram24_run box5674_13_gram24_left_eq box5674_13_gram24_right_eq box5674_13_gram25_checked box5674_13_gram26_checked

def box5674_13_gram22 : Tree 12 := .split 4 0x8041403180434391 3 9 (-149621422520732) box5674_13_gram23 box5674_13_gram24
private theorem box5674_13_gram22_checked : box5674_13_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram22_run box5674_13_gram22_left_eq box5674_13_gram22_right_eq box5674_13_gram23_checked box5674_13_gram24_checked

def box5674_13_gram18 : Tree 12 := .split 5 0x7163a063a697a3977693 1 9 (47988577691840) box5674_13_gram19 box5674_13_gram22
private theorem box5674_13_gram18_checked : box5674_13_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram18_run box5674_13_gram18_left_eq box5674_13_gram18_right_eq box5674_13_gram19_checked box5674_13_gram22_checked

def box5674_13_gram10 : Tree 12 := .split 1 0x9063 7 9 (-140980850685607) box5674_13_gram11 box5674_13_gram18
private theorem box5674_13_gram10_checked : box5674_13_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram10_run box5674_13_gram10_left_eq box5674_13_gram10_right_eq box5674_13_gram11_checked box5674_13_gram18_checked

def box5674_13_gram8 : Tree 12 := .split 0 0x0 3 9 (-169400943625679) box5674_13_gram9 box5674_13_gram10
theorem box5674_13_gram8_checked : box5674_13_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram8_run box5674_13_gram8_left_eq box5674_13_gram8_right_eq box5674_13_gram9_checked box5674_13_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
