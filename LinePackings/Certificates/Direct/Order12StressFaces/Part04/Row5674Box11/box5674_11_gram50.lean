module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram2_right.bind (run row5674Orientation.signs 8 0xb2939362b9329132321021303210b2932130321021303210603293212130321021303296))).map Grid.toRows)
private def box5674_11_gram50_run0 : Option (Grid 12) := box5674_11_gram50_run0Rows.map Grid.ofRows
private theorem box5674_11_gram50_run0_eq : (box5674_11_gram2_right.bind (run row5674Orientation.signs 8 0xb2939362b9329132321021303210b2932130321021303210603293212130321021303296)) = box5674_11_gram50_run0 := by decide +kernel

private def box5674_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram50_run0.bind (run row5674Orientation.signs 8 0xb2939362b9329132321021303210b29321303210))).map Grid.toRows)
private def box5674_11_gram50_run8 : Option (Grid 12) := box5674_11_gram50_run8Rows.map Grid.ofRows
private theorem box5674_11_gram50_run8_eq : (box5674_11_gram50_run0.bind (run row5674Orientation.signs 8 0xb2939362b9329132321021303210b29321303210)) = box5674_11_gram50_run8 := by decide +kernel

private def box5674_11_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram50_run8.bind (run row5674Orientation.signs 2 0xb2939362))).map Grid.toRows)
private def box5674_11_gram50_run16 : Option (Grid 12) := box5674_11_gram50_run16Rows.map Grid.ofRows
private theorem box5674_11_gram50_run16_eq : (box5674_11_gram50_run8.bind (run row5674Orientation.signs 2 0xb2939362)) = box5674_11_gram50_run16 := by decide +kernel

private theorem box5674_11_gram50_run : box5674_11_gram2_right.bind (run row5674Orientation.signs 18 0xb2939362b9329132321021303210b2932130321021303210603293212130321021303296) = box5674_11_gram50_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb2939362b9329132321021303210b2932130321021303210603293212130321021303296 box5674_11_gram50_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb2939362b9329132321021303210b29321303210 box5674_11_gram50_run8_eq (box5674_11_gram50_run16_eq))

private def box5674_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram50_run16 0 0 7 9 (-162539828117555) false).map Grid.toRows)
private def box5674_11_gram50_left : Option (Grid 12) := box5674_11_gram50_leftRows.map Grid.ofRows
private theorem box5674_11_gram50_left_eq : splitChild? row5674Orientation.signs box5674_11_gram50_run16 0 0 7 9 (-162539828117555) false = box5674_11_gram50_left := by decide +kernel

private def box5674_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram50_run16 0 0 7 9 (-162539828117555) true).map Grid.toRows)
private def box5674_11_gram50_right : Option (Grid 12) := box5674_11_gram50_rightRows.map Grid.ofRows
private theorem box5674_11_gram50_right_eq : splitChild? row5674Orientation.signs box5674_11_gram50_run16 0 0 7 9 (-162539828117555) true = box5674_11_gram50_right := by decide +kernel

private def box5674_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram50_left.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874749898748263749898a7b497a3978397))).map Grid.toRows)
private def box5674_11_gram51_run0 : Option (Grid 12) := box5674_11_gram51_run0Rows.map Grid.ofRows
private theorem box5674_11_gram51_run0_eq : (box5674_11_gram50_left.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874749898748263749898a7b497a3978397)) = box5674_11_gram51_run0 := by decide +kernel

private def box5674_11_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run0.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874))).map Grid.toRows)
private def box5674_11_gram51_run8 : Option (Grid 12) := box5674_11_gram51_run8Rows.map Grid.ofRows
private theorem box5674_11_gram51_run8_eq : (box5674_11_gram51_run0.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874)) = box5674_11_gram51_run8 := by decide +kernel

private def box5674_11_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run8.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498))).map Grid.toRows)
private def box5674_11_gram51_run16 : Option (Grid 12) := box5674_11_gram51_run16Rows.map Grid.ofRows
private theorem box5674_11_gram51_run16_eq : (box5674_11_gram51_run8.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498)) = box5674_11_gram51_run16 := by decide +kernel

private def box5674_11_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run16.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6))).map Grid.toRows)
private def box5674_11_gram51_run24 : Option (Grid 12) := box5674_11_gram51_run24Rows.map Grid.ofRows
private theorem box5674_11_gram51_run24_eq : (box5674_11_gram51_run16.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6)) = box5674_11_gram51_run24 := by decide +kernel

private def box5674_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run24.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192))).map Grid.toRows)
private def box5674_11_gram51_run32 : Option (Grid 12) := box5674_11_gram51_run32Rows.map Grid.ofRows
private theorem box5674_11_gram51_run32_eq : (box5674_11_gram51_run24.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192)) = box5674_11_gram51_run32 := by decide +kernel

private def box5674_11_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run32.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932))).map Grid.toRows)
private def box5674_11_gram51_run40 : Option (Grid 12) := box5674_11_gram51_run40Rows.map Grid.ofRows
private theorem box5674_11_gram51_run40_eq : (box5674_11_gram51_run32.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932)) = box5674_11_gram51_run40 := by decide +kernel

private def box5674_11_gram51_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run40.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498))).map Grid.toRows)
private def box5674_11_gram51_run48 : Option (Grid 12) := box5674_11_gram51_run48Rows.map Grid.ofRows
private theorem box5674_11_gram51_run48_eq : (box5674_11_gram51_run40.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498)) = box5674_11_gram51_run48 := by decide +kernel

private def box5674_11_gram51_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run48.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b184))).map Grid.toRows)
private def box5674_11_gram51_run56 : Option (Grid 12) := box5674_11_gram51_run56Rows.map Grid.ofRows
private theorem box5674_11_gram51_run56_eq : (box5674_11_gram51_run48.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b184)) = box5674_11_gram51_run56 := by decide +kernel

private def box5674_11_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run56.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162))).map Grid.toRows)
private def box5674_11_gram51_run64 : Option (Grid 12) := box5674_11_gram51_run64Rows.map Grid.ofRows
private theorem box5674_11_gram51_run64_eq : (box5674_11_gram51_run56.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162)) = box5674_11_gram51_run64 := by decide +kernel

private def box5674_11_gram51_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run64.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031))).map Grid.toRows)
private def box5674_11_gram51_run72 : Option (Grid 12) := box5674_11_gram51_run72Rows.map Grid.ofRows
private theorem box5674_11_gram51_run72_eq : (box5674_11_gram51_run64.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031)) = box5674_11_gram51_run72 := by decide +kernel

private def box5674_11_gram51_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram51_run72.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6))).map Grid.toRows)
private def box5674_11_gram51_run80 : Option (Grid 12) := box5674_11_gram51_run80Rows.map Grid.ofRows
private theorem box5674_11_gram51_run80_eq : (box5674_11_gram51_run72.bind (run row5674Orientation.signs 8 0x97a3a3b2ba52b261b2302130321021b6)) = box5674_11_gram51_run80 := by decide +kernel

private theorem box5674_11_gram51_run : box5674_11_gram50_left.bind (run row5674Orientation.signs 88 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874749898748263749898a7b497a3978397) = box5674_11_gram51_run80 :=
  run_from_eq row5674Orientation.signs 8 80 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874749898748263749898a7b497a3978397 box5674_11_gram51_run0_eq (run_from_eq row5674Orientation.signs 8 72 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874 box5674_11_gram51_run8_eq (run_from_eq row5674Orientation.signs 8 64 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498 box5674_11_gram51_run16_eq (run_from_eq row5674Orientation.signs 8 56 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6 box5674_11_gram51_run24_eq (run_from_eq row5674Orientation.signs 8 48 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192 box5674_11_gram51_run32_eq (run_from_eq row5674Orientation.signs 8 40 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932 box5674_11_gram51_run40_eq (run_from_eq row5674Orientation.signs 8 32 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498 box5674_11_gram51_run48_eq (run_from_eq row5674Orientation.signs 8 24 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b184 box5674_11_gram51_run56_eq (run_from_eq row5674Orientation.signs 8 16 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162 box5674_11_gram51_run64_eq (run_from_eq row5674Orientation.signs 8 8 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031 box5674_11_gram51_run72_eq (box5674_11_gram51_run80_eq))))))))))

def box5674_11_gram51 : Tree 12 := .close 88 0x97a3a3b2ba52b261b2302130321021b6a295b184a2b3ba938192b162b062b031b23095b8b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b031b2307498b49721b6b18498748192b162b062b932b291b0317498b49721b6b18498748192b162b062b932b2917498b497b18498748192b162b93274989874749898748263749898a7b497a3978397
private theorem box5674_11_gram51_checked : box5674_11_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram51_run (by decide +kernel)

private theorem box5674_11_gram52_run : box5674_11_gram50_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram50_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram50_right

private def box5674_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram50_right 0 0 1 9 (70696465386395) false).map Grid.toRows)
private def box5674_11_gram52_left : Option (Grid 12) := box5674_11_gram52_leftRows.map Grid.ofRows
private theorem box5674_11_gram52_left_eq : splitChild? row5674Orientation.signs box5674_11_gram50_right 0 0 1 9 (70696465386395) false = box5674_11_gram52_left := by decide +kernel

private def box5674_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram50_right 0 0 1 9 (70696465386395) true).map Grid.toRows)
private def box5674_11_gram52_right : Option (Grid 12) := box5674_11_gram52_rightRows.map Grid.ofRows
private theorem box5674_11_gram52_right_eq : splitChild? row5674Orientation.signs box5674_11_gram50_right 0 0 1 9 (70696465386395) true = box5674_11_gram52_right := by decide +kernel

private def box5674_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram52_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b293a39795b6b396b9329321))).map Grid.toRows)
private def box5674_11_gram53_run0 : Option (Grid 12) := box5674_11_gram53_run0Rows.map Grid.ofRows
private theorem box5674_11_gram53_run0_eq : (box5674_11_gram52_left.bind (run row5674Orientation.signs 8 0xa295a2b3ba93b293a39795b6b396b9329321)) = box5674_11_gram53_run0 := by decide +kernel

private def box5674_11_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram53_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_11_gram53_run8 : Option (Grid 12) := box5674_11_gram53_run8Rows.map Grid.ofRows
private theorem box5674_11_gram53_run8_eq : (box5674_11_gram53_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_11_gram53_run8 := by decide +kernel

private theorem box5674_11_gram53_run : box5674_11_gram52_left.bind (run row5674Orientation.signs 9 0xa295a2b3ba93b293a39795b6b396b9329321) = box5674_11_gram53_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa295a2b3ba93b293a39795b6b396b9329321 box5674_11_gram53_run0_eq (box5674_11_gram53_run8_eq)

private def box5674_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram53_run8 0 0 7 9 (-139699185165479) false).map Grid.toRows)
private def box5674_11_gram53_left : Option (Grid 12) := box5674_11_gram53_leftRows.map Grid.ofRows
private theorem box5674_11_gram53_left_eq : splitChild? row5674Orientation.signs box5674_11_gram53_run8 0 0 7 9 (-139699185165479) false = box5674_11_gram53_left := by decide +kernel

private def box5674_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram53_run8 0 0 7 9 (-139699185165479) true).map Grid.toRows)
private def box5674_11_gram53_right : Option (Grid 12) := box5674_11_gram53_rightRows.map Grid.ofRows
private theorem box5674_11_gram53_right_eq : splitChild? row5674Orientation.signs box5674_11_gram53_run8 0 0 7 9 (-139699185165479) true = box5674_11_gram53_right := by decide +kernel

private def box5674_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram53_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_11_gram54_run0 : Option (Grid 12) := box5674_11_gram54_run0Rows.map Grid.ofRows
private theorem box5674_11_gram54_run0_eq : (box5674_11_gram53_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_11_gram54_run0 := by decide +kernel

private theorem box5674_11_gram54_run : box5674_11_gram53_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_11_gram54_run0 :=
  box5674_11_gram54_run0_eq

def box5674_11_gram54 : Tree 12 := .close 2 0xba32a397
private theorem box5674_11_gram54_checked : box5674_11_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram54_run (by decide +kernel)

private def box5674_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram53_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397))).map Grid.toRows)
private def box5674_11_gram55_run0 : Option (Grid 12) := box5674_11_gram55_run0Rows.map Grid.ofRows
private theorem box5674_11_gram55_run0_eq : (box5674_11_gram53_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397)) = box5674_11_gram55_run0 := by decide +kernel

private theorem box5674_11_gram55_run : box5674_11_gram53_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397) = box5674_11_gram55_run0 :=
  box5674_11_gram55_run0_eq

def box5674_11_gram55 : Tree 12 := .close 6 0x92a5a2b3b2a3b3a2ba32a397
private theorem box5674_11_gram55_checked : box5674_11_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram55_run (by decide +kernel)

def box5674_11_gram53 : Tree 12 := .split 9 0xa295a2b3ba93b293a39795b6b396b9329321 7 9 (-139699185165479) box5674_11_gram54 box5674_11_gram55
private theorem box5674_11_gram53_checked : box5674_11_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram53_run box5674_11_gram53_left_eq box5674_11_gram53_right_eq box5674_11_gram54_checked box5674_11_gram55_checked

private theorem box5674_11_gram56_run : box5674_11_gram52_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram52_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram52_right

private def box5674_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram52_right 0 0 3 9 (-97287158589098) false).map Grid.toRows)
private def box5674_11_gram56_left : Option (Grid 12) := box5674_11_gram56_leftRows.map Grid.ofRows
private theorem box5674_11_gram56_left_eq : splitChild? row5674Orientation.signs box5674_11_gram52_right 0 0 3 9 (-97287158589098) false = box5674_11_gram56_left := by decide +kernel

private def box5674_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram52_right 0 0 3 9 (-97287158589098) true).map Grid.toRows)
private def box5674_11_gram56_right : Option (Grid 12) := box5674_11_gram56_rightRows.map Grid.ofRows
private theorem box5674_11_gram56_right_eq : splitChild? row5674Orientation.signs box5674_11_gram52_right 0 0 3 9 (-97287158589098) true = box5674_11_gram56_right := by decide +kernel

private def box5674_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram56_left.bind (run row5674Orientation.signs 7 0xa295a2b3ba93a39795b6b396b293))).map Grid.toRows)
private def box5674_11_gram57_run0 : Option (Grid 12) := box5674_11_gram57_run0Rows.map Grid.ofRows
private theorem box5674_11_gram57_run0_eq : (box5674_11_gram56_left.bind (run row5674Orientation.signs 7 0xa295a2b3ba93a39795b6b396b293)) = box5674_11_gram57_run0 := by decide +kernel

private theorem box5674_11_gram57_run : box5674_11_gram56_left.bind (run row5674Orientation.signs 7 0xa295a2b3ba93a39795b6b396b293) = box5674_11_gram57_run0 :=
  box5674_11_gram57_run0_eq

private def box5674_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram57_run0 0 0 7 9 (-139699185165479) false).map Grid.toRows)
private def box5674_11_gram57_left : Option (Grid 12) := box5674_11_gram57_leftRows.map Grid.ofRows
private theorem box5674_11_gram57_left_eq : splitChild? row5674Orientation.signs box5674_11_gram57_run0 0 0 7 9 (-139699185165479) false = box5674_11_gram57_left := by decide +kernel

private def box5674_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram57_run0 0 0 7 9 (-139699185165479) true).map Grid.toRows)
private def box5674_11_gram57_right : Option (Grid 12) := box5674_11_gram57_rightRows.map Grid.ofRows
private theorem box5674_11_gram57_right_eq : splitChild? row5674Orientation.signs box5674_11_gram57_run0 0 0 7 9 (-139699185165479) true = box5674_11_gram57_right := by decide +kernel

private def box5674_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram57_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_11_gram58_run0 : Option (Grid 12) := box5674_11_gram58_run0Rows.map Grid.ofRows
private theorem box5674_11_gram58_run0_eq : (box5674_11_gram57_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_11_gram58_run0 := by decide +kernel

private theorem box5674_11_gram58_run : box5674_11_gram57_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_11_gram58_run0 :=
  box5674_11_gram58_run0_eq

def box5674_11_gram58 : Tree 12 := .close 2 0xba32a397
private theorem box5674_11_gram58_checked : box5674_11_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram58_run (by decide +kernel)

private def box5674_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram57_right.bind (run row5674Orientation.signs 8 0xba32b2a5a29595b3a2b3b2a3ba93b3a253a9a397))).map Grid.toRows)
private def box5674_11_gram59_run0 : Option (Grid 12) := box5674_11_gram59_run0Rows.map Grid.ofRows
private theorem box5674_11_gram59_run0_eq : (box5674_11_gram57_right.bind (run row5674Orientation.signs 8 0xba32b2a5a29595b3a2b3b2a3ba93b3a253a9a397)) = box5674_11_gram59_run0 := by decide +kernel

private def box5674_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram59_run0.bind (run row5674Orientation.signs 2 0xba32b2a5))).map Grid.toRows)
private def box5674_11_gram59_run8 : Option (Grid 12) := box5674_11_gram59_run8Rows.map Grid.ofRows
private theorem box5674_11_gram59_run8_eq : (box5674_11_gram59_run0.bind (run row5674Orientation.signs 2 0xba32b2a5)) = box5674_11_gram59_run8 := by decide +kernel

private theorem box5674_11_gram59_run : box5674_11_gram57_right.bind (run row5674Orientation.signs 10 0xba32b2a5a29595b3a2b3b2a3ba93b3a253a9a397) = box5674_11_gram59_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xba32b2a5a29595b3a2b3b2a3ba93b3a253a9a397 box5674_11_gram59_run0_eq (box5674_11_gram59_run8_eq)

def box5674_11_gram59 : Tree 12 := .close 10 0xba32b2a5a29595b3a2b3b2a3ba93b3a253a9a397
private theorem box5674_11_gram59_checked : box5674_11_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram59_run (by decide +kernel)

def box5674_11_gram57 : Tree 12 := .split 7 0xa295a2b3ba93a39795b6b396b293 7 9 (-139699185165479) box5674_11_gram58 box5674_11_gram59
private theorem box5674_11_gram57_checked : box5674_11_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram57_run box5674_11_gram57_left_eq box5674_11_gram57_right_eq box5674_11_gram58_checked box5674_11_gram59_checked

private def box5674_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram56_right.bind (run row5674Orientation.signs 8 0xba32a397b2963296a29595b3ba939263b932))).map Grid.toRows)
private def box5674_11_gram60_run0 : Option (Grid 12) := box5674_11_gram60_run0Rows.map Grid.ofRows
private theorem box5674_11_gram60_run0_eq : (box5674_11_gram56_right.bind (run row5674Orientation.signs 8 0xba32a397b2963296a29595b3ba939263b932)) = box5674_11_gram60_run0 := by decide +kernel

private def box5674_11_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram60_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_11_gram60_run8 : Option (Grid 12) := box5674_11_gram60_run8Rows.map Grid.ofRows
private theorem box5674_11_gram60_run8_eq : (box5674_11_gram60_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_11_gram60_run8 := by decide +kernel

private theorem box5674_11_gram60_run : box5674_11_gram56_right.bind (run row5674Orientation.signs 9 0xba32a397b2963296a29595b3ba939263b932) = box5674_11_gram60_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba32a397b2963296a29595b3ba939263b932 box5674_11_gram60_run0_eq (box5674_11_gram60_run8_eq)

def box5674_11_gram60 : Tree 12 := .close 9 0xba32a397b2963296a29595b3ba939263b932
private theorem box5674_11_gram60_checked : box5674_11_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram60_run (by decide +kernel)

def box5674_11_gram56 : Tree 12 := .split 0 0x0 3 9 (-97287158589098) box5674_11_gram57 box5674_11_gram60
private theorem box5674_11_gram56_checked : box5674_11_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram56_run box5674_11_gram56_left_eq box5674_11_gram56_right_eq box5674_11_gram57_checked box5674_11_gram60_checked

def box5674_11_gram52 : Tree 12 := .split 0 0x0 1 9 (70696465386395) box5674_11_gram53 box5674_11_gram56
private theorem box5674_11_gram52_checked : box5674_11_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram52_run box5674_11_gram52_left_eq box5674_11_gram52_right_eq box5674_11_gram53_checked box5674_11_gram56_checked

def box5674_11_gram50 : Tree 12 := .split 18 0xb2939362b9329132321021303210b2932130321021303210603293212130321021303296 7 9 (-162539828117555) box5674_11_gram51 box5674_11_gram52
theorem box5674_11_gram50_checked : box5674_11_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram50_run box5674_11_gram50_left_eq box5674_11_gram50_right_eq box5674_11_gram51_checked box5674_11_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
