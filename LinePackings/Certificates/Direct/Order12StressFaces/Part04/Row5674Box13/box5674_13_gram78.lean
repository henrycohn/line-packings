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
private def box5674_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram58_right.bind (run row5674Orientation.signs 2 0x76939073))).map Grid.toRows)
private def box5674_13_gram78_run0 : Option (Grid 12) := box5674_13_gram78_run0Rows.map Grid.ofRows
private theorem box5674_13_gram78_run0_eq : (box5674_13_gram58_right.bind (run row5674Orientation.signs 2 0x76939073)) = box5674_13_gram78_run0 := by decide +kernel

private theorem box5674_13_gram78_run : box5674_13_gram58_right.bind (run row5674Orientation.signs 2 0x76939073) = box5674_13_gram78_run0 :=
  box5674_13_gram78_run0_eq

private def box5674_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram78_run0 0 0 1 9 (47645956276586) false).map Grid.toRows)
private def box5674_13_gram78_left : Option (Grid 12) := box5674_13_gram78_leftRows.map Grid.ofRows
private theorem box5674_13_gram78_left_eq : splitChild? row5674Orientation.signs box5674_13_gram78_run0 0 0 1 9 (47645956276586) false = box5674_13_gram78_left := by decide +kernel

private def box5674_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram78_run0 0 0 1 9 (47645956276586) true).map Grid.toRows)
private def box5674_13_gram78_right : Option (Grid 12) := box5674_13_gram78_rightRows.map Grid.ofRows
private theorem box5674_13_gram78_right_eq : splitChild? row5674Orientation.signs box5674_13_gram78_run0 0 0 1 9 (47645956276586) true = box5674_13_gram78_right := by decide +kernel

private def box5674_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram78_left.bind (run row5674Orientation.signs 8 0x80419261326132108194b2934031219098707196804343914091926132612190))).map Grid.toRows)
private def box5674_13_gram79_run0 : Option (Grid 12) := box5674_13_gram79_run0Rows.map Grid.ofRows
private theorem box5674_13_gram79_run0_eq : (box5674_13_gram78_left.bind (run row5674Orientation.signs 8 0x80419261326132108194b2934031219098707196804343914091926132612190)) = box5674_13_gram79_run0 := by decide +kernel

private def box5674_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram79_run0.bind (run row5674Orientation.signs 8 0x80419261326132108194b29340312190))).map Grid.toRows)
private def box5674_13_gram79_run8 : Option (Grid 12) := box5674_13_gram79_run8Rows.map Grid.ofRows
private theorem box5674_13_gram79_run8_eq : (box5674_13_gram79_run0.bind (run row5674Orientation.signs 8 0x80419261326132108194b29340312190)) = box5674_13_gram79_run8 := by decide +kernel

private theorem box5674_13_gram79_run : box5674_13_gram78_left.bind (run row5674Orientation.signs 16 0x80419261326132108194b2934031219098707196804343914091926132612190) = box5674_13_gram79_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x80419261326132108194b2934031219098707196804343914091926132612190 box5674_13_gram79_run0_eq (box5674_13_gram79_run8_eq)

private def box5674_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram79_run8 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5674_13_gram79_left : Option (Grid 12) := box5674_13_gram79_leftRows.map Grid.ofRows
private theorem box5674_13_gram79_left_eq : splitChild? row5674Orientation.signs box5674_13_gram79_run8 0 0 3 9 (-149621422520732) false = box5674_13_gram79_left := by decide +kernel

private def box5674_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram79_run8 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5674_13_gram79_right : Option (Grid 12) := box5674_13_gram79_rightRows.map Grid.ofRows
private theorem box5674_13_gram79_right_eq : splitChild? row5674Orientation.signs box5674_13_gram79_run8 0 0 3 9 (-149621422520732) true = box5674_13_gram79_right := by decide +kernel

private def box5674_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram79_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796b3967693b293907390638043b9324391))).map Grid.toRows)
private def box5674_13_gram80_run0 : Option (Grid 12) := box5674_13_gram80_run0Rows.map Grid.ofRows
private theorem box5674_13_gram80_run0_eq : (box5674_13_gram79_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796b3967693b293907390638043b9324391)) = box5674_13_gram80_run0 := by decide +kernel

private def box5674_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796))).map Grid.toRows)
private def box5674_13_gram80_run8 : Option (Grid 12) := box5674_13_gram80_run8Rows.map Grid.ofRows
private theorem box5674_13_gram80_run8_eq : (box5674_13_gram80_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796)) = box5674_13_gram80_run8 := by decide +kernel

private def box5674_13_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062))).map Grid.toRows)
private def box5674_13_gram80_run16 : Option (Grid 12) := box5674_13_gram80_run16Rows.map Grid.ofRows
private theorem box5674_13_gram80_run16_eq : (box5674_13_gram80_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062)) = box5674_13_gram80_run16 := by decide +kernel

private def box5674_13_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b9329261))).map Grid.toRows)
private def box5674_13_gram80_run24 : Option (Grid 12) := box5674_13_gram80_run24Rows.map Grid.ofRows
private theorem box5674_13_gram80_run24_eq : (box5674_13_gram80_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b9329261)) = box5674_13_gram80_run24 := by decide +kernel

private def box5674_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430))).map Grid.toRows)
private def box5674_13_gram80_run32 : Option (Grid 12) := box5674_13_gram80_run32Rows.map Grid.ofRows
private theorem box5674_13_gram80_run32_eq : (box5674_13_gram80_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430)) = box5674_13_gram80_run32 := by decide +kernel

private def box5674_13_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b184))).map Grid.toRows)
private def box5674_13_gram80_run40 : Option (Grid 12) := box5674_13_gram80_run40Rows.map Grid.ofRows
private theorem box5674_13_gram80_run40_eq : (box5674_13_gram80_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b184)) = box5674_13_gram80_run40 := by decide +kernel

private def box5674_13_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b184))).map Grid.toRows)
private def box5674_13_gram80_run48 : Option (Grid 12) := box5674_13_gram80_run48Rows.map Grid.ofRows
private theorem box5674_13_gram80_run48_eq : (box5674_13_gram80_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b291b961b92174b8b184)) = box5674_13_gram80_run48 := by decide +kernel

private def box5674_13_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram80_run48.bind (run row5674Orientation.signs 3 0x30b1b031b396))).map Grid.toRows)
private def box5674_13_gram80_run56 : Option (Grid 12) := box5674_13_gram80_run56Rows.map Grid.ofRows
private theorem box5674_13_gram80_run56_eq : (box5674_13_gram80_run48.bind (run row5674Orientation.signs 3 0x30b1b031b396)) = box5674_13_gram80_run56 := by decide +kernel

private theorem box5674_13_gram80_run : box5674_13_gram79_left.bind (run row5674Orientation.signs 59 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796b3967693b293907390638043b9324391) = box5674_13_gram80_run56 :=
  run_from_eq row5674Orientation.signs 8 51 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796b3967693b293907390638043b9324391 box5674_13_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 43 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796 box5674_13_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 35 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062 box5674_13_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 27 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b9329261 box5674_13_gram80_run24_eq (run_from_eq row5674Orientation.signs 8 19 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430 box5674_13_gram80_run32_eq (run_from_eq row5674Orientation.signs 8 11 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b184 box5674_13_gram80_run40_eq (run_from_eq row5674Orientation.signs 8 3 0x30b1b031b396b1848174b062b291b961b92174b8b184 box5674_13_gram80_run48_eq (box5674_13_gram80_run56_eq)))))))

def box5674_13_gram80 : Tree 12 := .close 59 0x30b1b031b396b1848174b062b291b961b92174b8b1848174b162b291b43074b8b796b396b1848174b073b062b932b29132612190b430321074b8b796b396b184b062b93292612190b4303210b3968194b073b263b062b932409192613261403121909870b796b3967693b293907390638043b9324391
private theorem box5674_13_gram80_checked : box5674_13_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram80_run (by decide +kernel)

private def box5674_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram79_right.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091926121909870b7967693b2939063b932))).map Grid.toRows)
private def box5674_13_gram81_run0 : Option (Grid 12) := box5674_13_gram81_run0Rows.map Grid.ofRows
private theorem box5674_13_gram81_run0_eq : (box5674_13_gram79_right.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091926121909870b7967693b2939063b932)) = box5674_13_gram81_run0 := by decide +kernel

private def box5674_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram81_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091))).map Grid.toRows)
private def box5674_13_gram81_run8 : Option (Grid 12) := box5674_13_gram81_run8Rows.map Grid.ofRows
private theorem box5674_13_gram81_run8_eq : (box5674_13_gram81_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091)) = box5674_13_gram81_run8 := by decide +kernel

private def box5674_13_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram81_run8.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210))).map Grid.toRows)
private def box5674_13_gram81_run16 : Option (Grid 12) := box5674_13_gram81_run16Rows.map Grid.ofRows
private theorem box5674_13_gram81_run16_eq : (box5674_13_gram81_run8.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210)) = box5674_13_gram81_run16 := by decide +kernel

private def box5674_13_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram81_run16.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184))).map Grid.toRows)
private def box5674_13_gram81_run24 : Option (Grid 12) := box5674_13_gram81_run24Rows.map Grid.ofRows
private theorem box5674_13_gram81_run24_eq : (box5674_13_gram81_run16.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184)) = box5674_13_gram81_run24 := by decide +kernel

private def box5674_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram81_run24.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091))).map Grid.toRows)
private def box5674_13_gram81_run32 : Option (Grid 12) := box5674_13_gram81_run32Rows.map Grid.ofRows
private theorem box5674_13_gram81_run32_eq : (box5674_13_gram81_run24.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091)) = box5674_13_gram81_run32 := by decide +kernel

private def box5674_13_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram81_run32.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062))).map Grid.toRows)
private def box5674_13_gram81_run40 : Option (Grid 12) := box5674_13_gram81_run40Rows.map Grid.ofRows
private theorem box5674_13_gram81_run40_eq : (box5674_13_gram81_run32.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b1848174b43074b8b162b062)) = box5674_13_gram81_run40 := by decide +kernel

private def box5674_13_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram81_run40.bind (run row5674Orientation.signs 3 0x62b1b2612130))).map Grid.toRows)
private def box5674_13_gram81_run48 : Option (Grid 12) := box5674_13_gram81_run48Rows.map Grid.ofRows
private theorem box5674_13_gram81_run48_eq : (box5674_13_gram81_run40.bind (run row5674Orientation.signs 3 0x62b1b2612130)) = box5674_13_gram81_run48 := by decide +kernel

private theorem box5674_13_gram81_run : box5674_13_gram79_right.bind (run row5674Orientation.signs 51 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091926121909870b7967693b2939063b932) = box5674_13_gram81_run48 :=
  run_from_eq row5674Orientation.signs 8 43 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091926121909870b7967693b2939063b932 box5674_13_gram81_run0_eq (run_from_eq row5674Orientation.signs 8 35 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091 box5674_13_gram81_run8_eq (run_from_eq row5674Orientation.signs 8 27 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210 box5674_13_gram81_run16_eq (run_from_eq row5674Orientation.signs 8 19 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184 box5674_13_gram81_run24_eq (run_from_eq row5674Orientation.signs 8 11 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091 box5674_13_gram81_run32_eq (run_from_eq row5674Orientation.signs 8 3 0x62b1b2612130321021b6b1848174b43074b8b162b062 box5674_13_gram81_run40_eq (box5674_13_gram81_run48_eq))))))

def box5674_13_gram81 : Tree 12 := .close 51 0x62b1b2612130321021b6b1848174b43074b8b162b062b291b031b430b1848174b062b932b091b4302130321074b8b796b3963296b184b293b073b162b9329261b43021303210b796b39632968194b073b062b9324091926121909870b7967693b2939063b932
private theorem box5674_13_gram81_checked : box5674_13_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram81_run (by decide +kernel)

def box5674_13_gram79 : Tree 12 := .split 16 0x80419261326132108194b2934031219098707196804343914091926132612190 3 9 (-149621422520732) box5674_13_gram80 box5674_13_gram81
private theorem box5674_13_gram79_checked : box5674_13_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram79_run box5674_13_gram79_left_eq box5674_13_gram79_right_eq box5674_13_gram80_checked box5674_13_gram81_checked

private def box5674_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram78_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_13_gram82_run0 : Option (Grid 12) := box5674_13_gram82_run0Rows.map Grid.ofRows
private theorem box5674_13_gram82_run0_eq : (box5674_13_gram78_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_13_gram82_run0 := by decide +kernel

private theorem box5674_13_gram82_run : box5674_13_gram78_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_13_gram82_run0 :=
  box5674_13_gram82_run0_eq

private def box5674_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram82_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5674_13_gram82_left : Option (Grid 12) := box5674_13_gram82_leftRows.map Grid.ofRows
private theorem box5674_13_gram82_left_eq : splitChild? row5674Orientation.signs box5674_13_gram82_run0 0 0 3 9 (-149621422520732) false = box5674_13_gram82_left := by decide +kernel

private def box5674_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram82_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5674_13_gram82_right : Option (Grid 12) := box5674_13_gram82_rightRows.map Grid.ofRows
private theorem box5674_13_gram82_right_eq : splitChild? row5674Orientation.signs box5674_13_gram82_run0 0 0 3 9 (-149621422520732) true = box5674_13_gram82_right := by decide +kernel

private def box5674_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram82_left.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693b293719361939063b932439140919031))).map Grid.toRows)
private def box5674_13_gram83_run0 : Option (Grid 12) := box5674_13_gram83_run0Rows.map Grid.ofRows
private theorem box5674_13_gram83_run0_eq : (box5674_13_gram82_left.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693b293719361939063b932439140919031)) = box5674_13_gram83_run0 := by decide +kernel

private def box5674_13_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram83_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693))).map Grid.toRows)
private def box5674_13_gram83_run8 : Option (Grid 12) := box5674_13_gram83_run8Rows.map Grid.ofRows
private theorem box5674_13_gram83_run8_eq : (box5674_13_gram83_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693)) = box5674_13_gram83_run8 := by decide +kernel

private def box5674_13_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram83_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b932))).map Grid.toRows)
private def box5674_13_gram83_run16 : Option (Grid 12) := box5674_13_gram83_run16Rows.map Grid.ofRows
private theorem box5674_13_gram83_run16_eq : (box5674_13_gram83_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b932)) = box5674_13_gram83_run16 := by decide +kernel

private def box5674_13_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram83_run16.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062))).map Grid.toRows)
private def box5674_13_gram83_run24 : Option (Grid 12) := box5674_13_gram83_run24Rows.map Grid.ofRows
private theorem box5674_13_gram83_run24_eq : (box5674_13_gram83_run16.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b43074b8b796b39640b3b062)) = box5674_13_gram83_run24 := by decide +kernel

private def box5674_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram83_run24.bind (run row5674Orientation.signs 3 0x321021b6b184))).map Grid.toRows)
private def box5674_13_gram83_run32 : Option (Grid 12) := box5674_13_gram83_run32Rows.map Grid.ofRows
private theorem box5674_13_gram83_run32_eq : (box5674_13_gram83_run24.bind (run row5674Orientation.signs 3 0x321021b6b184)) = box5674_13_gram83_run32 := by decide +kernel

private theorem box5674_13_gram83_run : box5674_13_gram82_left.bind (run row5674Orientation.signs 35 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693b293719361939063b932439140919031) = box5674_13_gram83_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693b293719361939063b932439140919031 box5674_13_gram83_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693 box5674_13_gram83_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b932 box5674_13_gram83_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b6b18481747490b43074b8b796b39640b3b062 box5674_13_gram83_run24_eq (box5674_13_gram83_run32_eq))))

def box5674_13_gram83 : Tree 12 := .close 35 0x321021b6b18481747490b43074b8b796b39640b3b062b932b4303210b396b073b243b062b93242914091429021906097b796b3967693b293719361939063b932439140919031
private theorem box5674_13_gram83_checked : box5674_13_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram83_run (by decide +kernel)

private def box5674_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram82_right.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b93221303210b293716340912130329676939063))).map Grid.toRows)
private def box5674_13_gram84_run0 : Option (Grid 12) := box5674_13_gram84_run0Rows.map Grid.ofRows
private theorem box5674_13_gram84_run0_eq : (box5674_13_gram82_right.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b93221303210b293716340912130329676939063)) = box5674_13_gram84_run0 := by decide +kernel

private def box5674_13_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_run0.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b9322130))).map Grid.toRows)
private def box5674_13_gram84_run8 : Option (Grid 12) := box5674_13_gram84_run8Rows.map Grid.ofRows
private theorem box5674_13_gram84_run8_eq : (box5674_13_gram84_run0.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b9322130)) = box5674_13_gram84_run8 := by decide +kernel

private def box5674_13_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_run8.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293))).map Grid.toRows)
private def box5674_13_gram84_run16 : Option (Grid 12) := box5674_13_gram84_run16Rows.map Grid.ofRows
private theorem box5674_13_gram84_run16_eq : (box5674_13_gram84_run8.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293)) = box5674_13_gram84_run16 := by decide +kernel

private def box5674_13_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_run16.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8))).map Grid.toRows)
private def box5674_13_gram84_run24 : Option (Grid 12) := box5674_13_gram84_run24Rows.map Grid.ofRows
private theorem box5674_13_gram84_run24_eq : (box5674_13_gram84_run16.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8)) = box5674_13_gram84_run24 := by decide +kernel

private def box5674_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_run24.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291))).map Grid.toRows)
private def box5674_13_gram84_run32 : Option (Grid 12) := box5674_13_gram84_run32Rows.map Grid.ofRows
private theorem box5674_13_gram84_run32_eq : (box5674_13_gram84_run24.bind (run row5674Orientation.signs 8 0x74b8b184b062b291b430b396b1848174b062b932b291)) = box5674_13_gram84_run32 := by decide +kernel

private def box5674_13_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_run32.bind (run row5674Orientation.signs 3 0x74b8b184b062))).map Grid.toRows)
private def box5674_13_gram84_run40 : Option (Grid 12) := box5674_13_gram84_run40Rows.map Grid.ofRows
private theorem box5674_13_gram84_run40_eq : (box5674_13_gram84_run32.bind (run row5674Orientation.signs 3 0x74b8b184b062)) = box5674_13_gram84_run40 := by decide +kernel

private theorem box5674_13_gram84_run : box5674_13_gram82_right.bind (run row5674Orientation.signs 43 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b93221303210b293716340912130329676939063) = box5674_13_gram84_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b93221303210b293716340912130329676939063 box5674_13_gram84_run0_eq (run_from_eq row5674Orientation.signs 8 27 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b9322130 box5674_13_gram84_run8_eq (run_from_eq row5674Orientation.signs 8 19 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293 box5674_13_gram84_run16_eq (run_from_eq row5674Orientation.signs 8 11 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8 box5674_13_gram84_run24_eq (run_from_eq row5674Orientation.signs 8 3 0x74b8b184b062b291b430b396b1848174b062b932b291 box5674_13_gram84_run32_eq (box5674_13_gram84_run40_eq)))))

private def box5674_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram84_run40 0 0 7 9 (-84331571393968) false).map Grid.toRows)
private def box5674_13_gram84_left : Option (Grid 12) := box5674_13_gram84_leftRows.map Grid.ofRows
private theorem box5674_13_gram84_left_eq : splitChild? row5674Orientation.signs box5674_13_gram84_run40 0 0 7 9 (-84331571393968) false = box5674_13_gram84_left := by decide +kernel

private def box5674_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram84_run40 0 0 7 9 (-84331571393968) true).map Grid.toRows)
private def box5674_13_gram84_right : Option (Grid 12) := box5674_13_gram84_rightRows.map Grid.ofRows
private theorem box5674_13_gram84_right_eq : splitChild? row5674Orientation.signs box5674_13_gram84_run40 0 0 7 9 (-84331571393968) true = box5674_13_gram84_right := by decide +kernel

private def box5674_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796b396b18481747693b062b932b291b430))).map Grid.toRows)
private def box5674_13_gram85_run0 : Option (Grid 12) := box5674_13_gram85_run0Rows.map Grid.ofRows
private theorem box5674_13_gram85_run0_eq : (box5674_13_gram84_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796b396b18481747693b062b932b291b430)) = box5674_13_gram85_run0 := by decide +kernel

private def box5674_13_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796))).map Grid.toRows)
private def box5674_13_gram85_run8 : Option (Grid 12) := box5674_13_gram85_run8Rows.map Grid.ofRows
private theorem box5674_13_gram85_run8_eq : (box5674_13_gram85_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796)) = box5674_13_gram85_run8 := by decide +kernel

private def box5674_13_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163))).map Grid.toRows)
private def box5674_13_gram85_run16 : Option (Grid 12) := box5674_13_gram85_run16Rows.map Grid.ofRows
private theorem box5674_13_gram85_run16_eq : (box5674_13_gram85_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163)) = box5674_13_gram85_run16 := by decide +kernel

private def box5674_13_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932))).map Grid.toRows)
private def box5674_13_gram85_run24 : Option (Grid 12) := box5674_13_gram85_run24Rows.map Grid.ofRows
private theorem box5674_13_gram85_run24_eq : (box5674_13_gram85_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932)) = box5674_13_gram85_run24 := by decide +kernel

private def box5674_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932))).map Grid.toRows)
private def box5674_13_gram85_run32 : Option (Grid 12) := box5674_13_gram85_run32Rows.map Grid.ofRows
private theorem box5674_13_gram85_run32_eq : (box5674_13_gram85_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932)) = box5674_13_gram85_run32 := by decide +kernel

private def box5674_13_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062))).map Grid.toRows)
private def box5674_13_gram85_run40 : Option (Grid 12) := box5674_13_gram85_run40Rows.map Grid.ofRows
private theorem box5674_13_gram85_run40_eq : (box5674_13_gram85_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062)) = box5674_13_gram85_run40 := by decide +kernel

private def box5674_13_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b430))).map Grid.toRows)
private def box5674_13_gram85_run48 : Option (Grid 12) := box5674_13_gram85_run48Rows.map Grid.ofRows
private theorem box5674_13_gram85_run48_eq : (box5674_13_gram85_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b430)) = box5674_13_gram85_run48 := by decide +kernel

private def box5674_13_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b231))).map Grid.toRows)
private def box5674_13_gram85_run56 : Option (Grid 12) := box5674_13_gram85_run56Rows.map Grid.ofRows
private theorem box5674_13_gram85_run56_eq : (box5674_13_gram85_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729395b253b2b261b231)) = box5674_13_gram85_run56 := by decide +kernel

private def box5674_13_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram85_run56.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_13_gram85_run64 : Option (Grid 12) := box5674_13_gram85_run64Rows.map Grid.ofRows
private theorem box5674_13_gram85_run64_eq : (box5674_13_gram85_run56.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_13_gram85_run64 := by decide +kernel

private theorem box5674_13_gram85_run : box5674_13_gram84_left.bind (run row5674Orientation.signs 65 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796b396b18481747693b062b932b291b430) = box5674_13_gram85_run64 :=
  run_from_eq row5674Orientation.signs 8 57 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796b396b18481747693b062b932b291b430 box5674_13_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 49 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796 box5674_13_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 41 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163 box5674_13_gram85_run16_eq (run_from_eq row5674Orientation.signs 8 33 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932 box5674_13_gram85_run24_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932 box5674_13_gram85_run32_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062 box5674_13_gram85_run40_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b430 box5674_13_gram85_run48_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a2b37593729395b253b2b261b231 box5674_13_gram85_run56_eq (box5674_13_gram85_run64_eq))))))))

def box5674_13_gram85 : Tree 12 := .close 65 0x72a5a295a2b37593729395b253b2b261b23121305320321021b6b1848174b291b43074b8b396b184b062b291b031b430b062b932b291b091b1848174ba93b162b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b0737163b062b932b291b43074b853a7a397b796b396b18481747693b062b932b291b430
private theorem box5674_13_gram85_checked : box5674_13_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram85_run (by decide +kernel)

private def box5674_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram84_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b4304097b18481747163b162409174b8b79676939073))).map Grid.toRows)
private def box5674_13_gram86_run0 : Option (Grid 12) := box5674_13_gram86_run0Rows.map Grid.ofRows
private theorem box5674_13_gram86_run0_eq : (box5674_13_gram84_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b4304097b18481747163b162409174b8b79676939073)) = box5674_13_gram86_run0 := by decide +kernel

private def box5674_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram86_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b4304097b184))).map Grid.toRows)
private def box5674_13_gram86_run8 : Option (Grid 12) := box5674_13_gram86_run8Rows.map Grid.ofRows
private theorem box5674_13_gram86_run8_eq : (box5674_13_gram86_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b062b291b031b4304097b184)) = box5674_13_gram86_run8 := by decide +kernel

private def box5674_13_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram86_run8.bind (run row5674Orientation.signs 4 0x321021b6b1848174))).map Grid.toRows)
private def box5674_13_gram86_run16 : Option (Grid 12) := box5674_13_gram86_run16Rows.map Grid.ofRows
private theorem box5674_13_gram86_run16_eq : (box5674_13_gram86_run8.bind (run row5674Orientation.signs 4 0x321021b6b1848174)) = box5674_13_gram86_run16 := by decide +kernel

private theorem box5674_13_gram86_run : box5674_13_gram84_right.bind (run row5674Orientation.signs 20 0x321021b6b1848174b43074b8b062b291b031b4304097b18481747163b162409174b8b79676939073) = box5674_13_gram86_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x321021b6b1848174b43074b8b062b291b031b4304097b18481747163b162409174b8b79676939073 box5674_13_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b1848174b43074b8b062b291b031b4304097b184 box5674_13_gram86_run8_eq (box5674_13_gram86_run16_eq))

def box5674_13_gram86 : Tree 12 := .close 20 0x321021b6b1848174b43074b8b062b291b031b4304097b18481747163b162409174b8b79676939073
private theorem box5674_13_gram86_checked : box5674_13_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram86_run (by decide +kernel)

def box5674_13_gram84 : Tree 12 := .split 43 0x74b8b184b062b291b430b396b1848174b062b932b291321074b8b1848174b4302130321074b8b396b062b932b43021303210b396b293b073b062b93221303210b796b93221303210b293716340912130329676939063 7 9 (-84331571393968) box5674_13_gram85 box5674_13_gram86
private theorem box5674_13_gram84_checked : box5674_13_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram84_run box5674_13_gram84_left_eq box5674_13_gram84_right_eq box5674_13_gram85_checked box5674_13_gram86_checked

def box5674_13_gram82 : Tree 12 := .split 1 0x4391 3 9 (-149621422520732) box5674_13_gram83 box5674_13_gram84
private theorem box5674_13_gram82_checked : box5674_13_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram82_run box5674_13_gram82_left_eq box5674_13_gram82_right_eq box5674_13_gram83_checked box5674_13_gram84_checked

def box5674_13_gram78 : Tree 12 := .split 2 0x76939073 1 9 (47645956276586) box5674_13_gram79 box5674_13_gram82
theorem box5674_13_gram78_checked : box5674_13_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram78_run box5674_13_gram78_left_eq box5674_13_gram78_right_eq box5674_13_gram79_checked box5674_13_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
