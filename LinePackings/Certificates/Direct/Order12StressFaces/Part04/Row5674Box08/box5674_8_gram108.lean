module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram74_right.bind (run row5674Orientation.signs 8 0x90767693937676939063a397937676939073))).map Grid.toRows)
private def box5674_8_gram108_run0 : Option (Grid 12) := box5674_8_gram108_run0Rows.map Grid.ofRows
private theorem box5674_8_gram108_run0_eq : (box5674_8_gram74_right.bind (run row5674Orientation.signs 8 0x90767693937676939063a397937676939073)) = box5674_8_gram108_run0 := by decide +kernel

private def box5674_8_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram108_run0.bind (run row5674Orientation.signs 1 0x9076))).map Grid.toRows)
private def box5674_8_gram108_run8 : Option (Grid 12) := box5674_8_gram108_run8Rows.map Grid.ofRows
private theorem box5674_8_gram108_run8_eq : (box5674_8_gram108_run0.bind (run row5674Orientation.signs 1 0x9076)) = box5674_8_gram108_run8 := by decide +kernel

private theorem box5674_8_gram108_run : box5674_8_gram74_right.bind (run row5674Orientation.signs 9 0x90767693937676939063a397937676939073) = box5674_8_gram108_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x90767693937676939063a397937676939073 box5674_8_gram108_run0_eq (box5674_8_gram108_run8_eq)

private def box5674_8_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram108_run8 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5674_8_gram108_left : Option (Grid 12) := box5674_8_gram108_leftRows.map Grid.ofRows
private theorem box5674_8_gram108_left_eq : splitChild? row5674Orientation.signs box5674_8_gram108_run8 0 0 1 9 (64666156701617) false = box5674_8_gram108_left := by decide +kernel

private def box5674_8_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram108_run8 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5674_8_gram108_right : Option (Grid 12) := box5674_8_gram108_rightRows.map Grid.ofRows
private theorem box5674_8_gram108_right_eq : splitChild? row5674Orientation.signs box5674_8_gram108_run8 0 0 1 9 (64666156701617) true = box5674_8_gram108_right := by decide +kernel

private def box5674_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram108_left.bind (run row5674Orientation.signs 3 0xa091a1737192))).map Grid.toRows)
private def box5674_8_gram109_run0 : Option (Grid 12) := box5674_8_gram109_run0Rows.map Grid.ofRows
private theorem box5674_8_gram109_run0_eq : (box5674_8_gram108_left.bind (run row5674Orientation.signs 3 0xa091a1737192)) = box5674_8_gram109_run0 := by decide +kernel

private theorem box5674_8_gram109_run : box5674_8_gram108_left.bind (run row5674Orientation.signs 3 0xa091a1737192) = box5674_8_gram109_run0 :=
  box5674_8_gram109_run0_eq

private def box5674_8_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram109_run0 0 0 3 9 (-160168878804980) false).map Grid.toRows)
private def box5674_8_gram109_left : Option (Grid 12) := box5674_8_gram109_leftRows.map Grid.ofRows
private theorem box5674_8_gram109_left_eq : splitChild? row5674Orientation.signs box5674_8_gram109_run0 0 0 3 9 (-160168878804980) false = box5674_8_gram109_left := by decide +kernel

private def box5674_8_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram109_run0 0 0 3 9 (-160168878804980) true).map Grid.toRows)
private def box5674_8_gram109_right : Option (Grid 12) := box5674_8_gram109_rightRows.map Grid.ofRows
private theorem box5674_8_gram109_right_eq : splitChild? row5674Orientation.signs box5674_8_gram109_run0 0 0 3 9 (-160168878804980) true = box5674_8_gram109_right := by decide +kernel

private def box5674_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram109_left.bind (run row5674Orientation.signs 8 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a09760977096937690767693609390739763))).map Grid.toRows)
private def box5674_8_gram110_run0 : Option (Grid 12) := box5674_8_gram110_run0Rows.map Grid.ofRows
private theorem box5674_8_gram110_run0_eq : (box5674_8_gram109_left.bind (run row5674Orientation.signs 8 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a09760977096937690767693609390739763)) = box5674_8_gram110_run0 := by decide +kernel

private def box5674_8_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram110_run0.bind (run row5674Orientation.signs 8 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a097))).map Grid.toRows)
private def box5674_8_gram110_run8 : Option (Grid 12) := box5674_8_gram110_run8Rows.map Grid.ofRows
private theorem box5674_8_gram110_run8_eq : (box5674_8_gram110_run0.bind (run row5674Orientation.signs 8 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a097)) = box5674_8_gram110_run8 := by decide +kernel

private def box5674_8_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram110_run8.bind (run row5674Orientation.signs 8 0x9752926195a0759072902190913061309176))).map Grid.toRows)
private def box5674_8_gram110_run16 : Option (Grid 12) := box5674_8_gram110_run16Rows.map Grid.ofRows
private theorem box5674_8_gram110_run16_eq : (box5674_8_gram110_run8.bind (run row5674Orientation.signs 8 0x9752926195a0759072902190913061309176)) = box5674_8_gram110_run16 := by decide +kernel

private def box5674_8_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram110_run16.bind (run row5674Orientation.signs 1 0x9752))).map Grid.toRows)
private def box5674_8_gram110_run24 : Option (Grid 12) := box5674_8_gram110_run24Rows.map Grid.ofRows
private theorem box5674_8_gram110_run24_eq : (box5674_8_gram110_run16.bind (run row5674Orientation.signs 1 0x9752)) = box5674_8_gram110_run24 := by decide +kernel

private theorem box5674_8_gram110_run : box5674_8_gram109_left.bind (run row5674Orientation.signs 25 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a09760977096937690767693609390739763) = box5674_8_gram110_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a09760977096937690767693609390739763 box5674_8_gram110_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a097 box5674_8_gram110_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x9752926195a0759072902190913061309176 box5674_8_gram110_run16_eq (box5674_8_gram110_run24_eq)))

def box5674_8_gram110 : Tree 12 := .close 25 0x9752926195a07590729021909130613091769076976350a295a07690a2907190a09760977096937690767693609390739763
private theorem box5674_8_gram110_checked : box5674_8_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram109_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram110_run (by decide +kernel)

private def box5674_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram109_right.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b79691769076b9327691219071967693b2939063))).map Grid.toRows)
private def box5674_8_gram111_run0 : Option (Grid 12) := box5674_8_gram111_run0Rows.map Grid.ofRows
private theorem box5674_8_gram111_run0_eq : (box5674_8_gram109_right.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b79691769076b9327691219071967693b2939063)) = box5674_8_gram111_run0 := by decide +kernel

private def box5674_8_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram111_run0.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b7969176))).map Grid.toRows)
private def box5674_8_gram111_run8 : Option (Grid 12) := box5674_8_gram111_run8Rows.map Grid.ofRows
private theorem box5674_8_gram111_run8_eq : (box5674_8_gram111_run0.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b7969176)) = box5674_8_gram111_run8 := by decide +kernel

private def box5674_8_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram111_run8.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076))).map Grid.toRows)
private def box5674_8_gram111_run16 : Option (Grid 12) := box5674_8_gram111_run16Rows.map Grid.ofRows
private theorem box5674_8_gram111_run16_eq : (box5674_8_gram111_run8.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076)) = box5674_8_gram111_run16 := by decide +kernel

private def box5674_8_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram111_run16.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b932))).map Grid.toRows)
private def box5674_8_gram111_run24 : Option (Grid 12) := box5674_8_gram111_run24Rows.map Grid.ofRows
private theorem box5674_8_gram111_run24_eq : (box5674_8_gram111_run16.bind (run row5674Orientation.signs 8 0xb073b062b9323210b796b396b276b932)) = box5674_8_gram111_run24 := by decide +kernel

private theorem box5674_8_gram111_run : box5674_8_gram109_right.bind (run row5674Orientation.signs 32 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b79691769076b9327691219071967693b2939063) = box5674_8_gram111_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b79691769076b9327691219071967693b2939063 box5674_8_gram111_run0_eq (run_from_eq row5674Orientation.signs 8 16 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b7969176 box5674_8_gram111_run8_eq (run_from_eq row5674Orientation.signs 8 8 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076 box5674_8_gram111_run16_eq (box5674_8_gram111_run24_eq)))

private def box5674_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram111_run24 0 0 7 9 (-45607399955715) false).map Grid.toRows)
private def box5674_8_gram111_left : Option (Grid 12) := box5674_8_gram111_leftRows.map Grid.ofRows
private theorem box5674_8_gram111_left_eq : splitChild? row5674Orientation.signs box5674_8_gram111_run24 0 0 7 9 (-45607399955715) false = box5674_8_gram111_left := by decide +kernel

private def box5674_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram111_run24 0 0 7 9 (-45607399955715) true).map Grid.toRows)
private def box5674_8_gram111_right : Option (Grid 12) := box5674_8_gram111_rightRows.map Grid.ofRows
private theorem box5674_8_gram111_right_eq : splitChild? row5674Orientation.signs box5674_8_gram111_run24 0 0 7 9 (-45607399955715) true = box5674_8_gram111_right := by decide +kernel

private def box5674_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram111_left.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b27691769076b932326161976097b7967196b276))).map Grid.toRows)
private def box5674_8_gram112_run0 : Option (Grid 12) := box5674_8_gram112_run0Rows.map Grid.ofRows
private theorem box5674_8_gram112_run0_eq : (box5674_8_gram111_left.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b27691769076b932326161976097b7967196b276)) = box5674_8_gram112_run0 := by decide +kernel

private def box5674_8_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run0.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b2769176))).map Grid.toRows)
private def box5674_8_gram112_run8 : Option (Grid 12) := box5674_8_gram112_run8Rows.map Grid.ofRows
private theorem box5674_8_gram112_run8_eq : (box5674_8_gram112_run0.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b2769176)) = box5674_8_gram112_run8 := by decide +kernel

private def box5674_8_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run8.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b932))).map Grid.toRows)
private def box5674_8_gram112_run16 : Option (Grid 12) := box5674_8_gram112_run16Rows.map Grid.ofRows
private theorem box5674_8_gram112_run16_eq : (box5674_8_gram112_run8.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b932)) = box5674_8_gram112_run16 := by decide +kernel

private def box5674_8_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run16.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b43032106197))).map Grid.toRows)
private def box5674_8_gram112_run24 : Option (Grid 12) := box5674_8_gram112_run24Rows.map Grid.ofRows
private theorem box5674_8_gram112_run24_eq : (box5674_8_gram112_run16.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b43032106197)) = box5674_8_gram112_run24 := by decide +kernel

private def box5674_8_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run24.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062))).map Grid.toRows)
private def box5674_8_gram112_run32 : Option (Grid 12) := box5674_8_gram112_run32Rows.map Grid.ofRows
private theorem box5674_8_gram112_run32_eq : (box5674_8_gram112_run24.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062)) = box5674_8_gram112_run32 := by decide +kernel

private def box5674_8_gram112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run32.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932))).map Grid.toRows)
private def box5674_8_gram112_run40 : Option (Grid 12) := box5674_8_gram112_run40Rows.map Grid.ofRows
private theorem box5674_8_gram112_run40_eq : (box5674_8_gram112_run32.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932)) = box5674_8_gram112_run40 := by decide +kernel

private def box5674_8_gram112_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run40.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b430))).map Grid.toRows)
private def box5674_8_gram112_run48 : Option (Grid 12) := box5674_8_gram112_run48Rows.map Grid.ofRows
private theorem box5674_8_gram112_run48_eq : (box5674_8_gram112_run40.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b430)) = box5674_8_gram112_run48 := by decide +kernel

private def box5674_8_gram112_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run48.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796))).map Grid.toRows)
private def box5674_8_gram112_run56 : Option (Grid 12) := box5674_8_gram112_run56Rows.map Grid.ofRows
private theorem box5674_8_gram112_run56_eq : (box5674_8_gram112_run48.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796)) = box5674_8_gram112_run56 := by decide +kernel

private def box5674_8_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run56.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097))).map Grid.toRows)
private def box5674_8_gram112_run64 : Option (Grid 12) := box5674_8_gram112_run64Rows.map Grid.ofRows
private theorem box5674_8_gram112_run64_eq : (box5674_8_gram112_run56.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097)) = box5674_8_gram112_run64 := by decide +kernel

private def box5674_8_gram112_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run64.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b8))).map Grid.toRows)
private def box5674_8_gram112_run72 : Option (Grid 12) := box5674_8_gram112_run72Rows.map Grid.ofRows
private theorem box5674_8_gram112_run72_eq : (box5674_8_gram112_run64.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b430431074b8)) = box5674_8_gram112_run72 := by decide +kernel

private def box5674_8_gram112_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram112_run72.bind (run row5674Orientation.signs 1 0x2163))).map Grid.toRows)
private def box5674_8_gram112_run80 : Option (Grid 12) := box5674_8_gram112_run80Rows.map Grid.ofRows
private theorem box5674_8_gram112_run80_eq : (box5674_8_gram112_run72.bind (run row5674Orientation.signs 1 0x2163)) = box5674_8_gram112_run80 := by decide +kernel

private theorem box5674_8_gram112_run : box5674_8_gram111_left.bind (run row5674Orientation.signs 81 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b27691769076b932326161976097b7967196b276) = box5674_8_gram112_run80 :=
  run_from_eq row5674Orientation.signs 8 73 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b27691769076b932326161976097b7967196b276 box5674_8_gram112_run0_eq (run_from_eq row5674Orientation.signs 8 65 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b2769176 box5674_8_gram112_run8_eq (run_from_eq row5674Orientation.signs 8 57 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b932 box5674_8_gram112_run16_eq (run_from_eq row5674Orientation.signs 8 49 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b43032106197 box5674_8_gram112_run24_eq (run_from_eq row5674Orientation.signs 8 41 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062 box5674_8_gram112_run32_eq (run_from_eq row5674Orientation.signs 8 33 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932 box5674_8_gram112_run40_eq (run_from_eq row5674Orientation.signs 8 25 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b430 box5674_8_gram112_run48_eq (run_from_eq row5674Orientation.signs 8 17 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796 box5674_8_gram112_run56_eq (run_from_eq row5674Orientation.signs 8 9 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097 box5674_8_gram112_run64_eq (run_from_eq row5674Orientation.signs 8 1 0x2163321021b6b1848174b291b430431074b8 box5674_8_gram112_run72_eq (box5674_8_gram112_run80_eq))))))))))

def box5674_8_gram112 : Tree 12 := .close 81 0x2163321021b6b1848174b291b430431074b84097b1848174b062b091b43074b84097b276b1848174b091b43074b84097b796b1848174b073b162b062b9324031b43074b84097b796b396b276b073b062b932b43074b8b796b396b2769076b073b062b9324391326174314031b430321061976097b796b396b2769176b073b062b9324391326172902190b7967196b27691769076b932326161976097b7967196b276
private theorem box5674_8_gram112_checked : box5674_8_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram111_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram112_run (by decide +kernel)

private def box5674_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram111_right.bind (run row5674Orientation.signs 8 0x9741743174b8b796719691767691b430))).map Grid.toRows)
private def box5674_8_gram113_run0 : Option (Grid 12) := box5674_8_gram113_run0Rows.map Grid.ofRows
private theorem box5674_8_gram113_run0_eq : (box5674_8_gram111_right.bind (run row5674Orientation.signs 8 0x9741743174b8b796719691767691b430)) = box5674_8_gram113_run0 := by decide +kernel

private theorem box5674_8_gram113_run : box5674_8_gram111_right.bind (run row5674Orientation.signs 8 0x9741743174b8b796719691767691b430) = box5674_8_gram113_run0 :=
  box5674_8_gram113_run0_eq

def box5674_8_gram113 : Tree 12 := .close 8 0x9741743174b8b796719691767691b430
private theorem box5674_8_gram113_checked : box5674_8_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram111_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram113_run (by decide +kernel)

def box5674_8_gram111 : Tree 12 := .split 32 0xb073b062b9323210b796b396b276b93232614031729021903210b796b2769076b93243917290219032106097b79691769076b9327691219071967693b2939063 7 9 (-45607399955715) box5674_8_gram112 box5674_8_gram113
private theorem box5674_8_gram111_checked : box5674_8_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram109_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram111_run box5674_8_gram111_left_eq box5674_8_gram111_right_eq box5674_8_gram112_checked box5674_8_gram113_checked

def box5674_8_gram109 : Tree 12 := .split 3 0xa091a1737192 3 9 (-160168878804980) box5674_8_gram110 box5674_8_gram111
private theorem box5674_8_gram109_checked : box5674_8_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram108_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram109_run box5674_8_gram109_left_eq box5674_8_gram109_right_eq box5674_8_gram110_checked box5674_8_gram111_checked

private def box5674_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram108_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_8_gram114_run0 : Option (Grid 12) := box5674_8_gram114_run0Rows.map Grid.ofRows
private theorem box5674_8_gram114_run0_eq : (box5674_8_gram108_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_8_gram114_run0 := by decide +kernel

private theorem box5674_8_gram114_run : box5674_8_gram108_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_8_gram114_run0 :=
  box5674_8_gram114_run0_eq

private def box5674_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram114_run0 0 0 3 9 (-157819030913416) false).map Grid.toRows)
private def box5674_8_gram114_left : Option (Grid 12) := box5674_8_gram114_leftRows.map Grid.ofRows
private theorem box5674_8_gram114_left_eq : splitChild? row5674Orientation.signs box5674_8_gram114_run0 0 0 3 9 (-157819030913416) false = box5674_8_gram114_left := by decide +kernel

private def box5674_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram114_run0 0 0 3 9 (-157819030913416) true).map Grid.toRows)
private def box5674_8_gram114_right : Option (Grid 12) := box5674_8_gram114_rightRows.map Grid.ofRows
private theorem box5674_8_gram114_right_eq : splitChild? row5674Orientation.signs box5674_8_gram114_run0 0 0 3 9 (-157819030913416) true = box5674_8_gram114_right := by decide +kernel

private def box5674_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram114_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram115_run0 : Option (Grid 12) := box5674_8_gram115_run0Rows.map Grid.ofRows
private theorem box5674_8_gram115_run0_eq : (box5674_8_gram114_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram115_run0 := by decide +kernel

private theorem box5674_8_gram115_run : box5674_8_gram114_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram115_run0 :=
  box5674_8_gram115_run0_eq

def box5674_8_gram115 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram115_checked : box5674_8_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram115_run (by decide +kernel)

private def box5674_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram114_right.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062b93240917290b7967693b2939063b932))).map Grid.toRows)
private def box5674_8_gram116_run0 : Option (Grid 12) := box5674_8_gram116_run0Rows.map Grid.ofRows
private theorem box5674_8_gram116_run0_eq : (box5674_8_gram114_right.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062b93240917290b7967693b2939063b932)) = box5674_8_gram116_run0 := by decide +kernel

private def box5674_8_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram116_run0.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062))).map Grid.toRows)
private def box5674_8_gram116_run8 : Option (Grid 12) := box5674_8_gram116_run8Rows.map Grid.ofRows
private theorem box5674_8_gram116_run8_eq : (box5674_8_gram116_run0.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062)) = box5674_8_gram116_run8 := by decide +kernel

private def box5674_8_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram116_run8.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932))).map Grid.toRows)
private def box5674_8_gram116_run16 : Option (Grid 12) := box5674_8_gram116_run16Rows.map Grid.ofRows
private theorem box5674_8_gram116_run16_eq : (box5674_8_gram116_run8.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932)) = box5674_8_gram116_run16 := by decide +kernel

private def box5674_8_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram116_run16.bind (run row5674Orientation.signs 2 0x90747093))).map Grid.toRows)
private def box5674_8_gram116_run24 : Option (Grid 12) := box5674_8_gram116_run24Rows.map Grid.ofRows
private theorem box5674_8_gram116_run24_eq : (box5674_8_gram116_run16.bind (run row5674Orientation.signs 2 0x90747093)) = box5674_8_gram116_run24 := by decide +kernel

private theorem box5674_8_gram116_run : box5674_8_gram114_right.bind (run row5674Orientation.signs 26 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062b93240917290b7967693b2939063b932) = box5674_8_gram116_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062b93240917290b7967693b2939063b932 box5674_8_gram116_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062 box5674_8_gram116_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x9074709340919041749074b84097b7969074b932 box5674_8_gram116_run16_eq (box5674_8_gram116_run24_eq)))

def box5674_8_gram116 : Tree 12 := .close 26 0x9074709340919041749074b84097b7969074b93274b8b2767490b430b796b396b073b062b93240917290b7967693b2939063b932
private theorem box5674_8_gram116_checked : box5674_8_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram116_run (by decide +kernel)

def box5674_8_gram114 : Tree 12 := .split 1 0x4391 3 9 (-157819030913416) box5674_8_gram115 box5674_8_gram116
private theorem box5674_8_gram114_checked : box5674_8_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram108_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram114_run box5674_8_gram114_left_eq box5674_8_gram114_right_eq box5674_8_gram115_checked box5674_8_gram116_checked

def box5674_8_gram108 : Tree 12 := .split 9 0x90767693937676939063a397937676939073 1 9 (64666156701617) box5674_8_gram109 box5674_8_gram114
theorem box5674_8_gram108_checked : box5674_8_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram74_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram108_run box5674_8_gram108_left_eq box5674_8_gram108_right_eq box5674_8_gram109_checked box5674_8_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
