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
private def box5674_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram3_left.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b498749881949874749898747498987474989874749898a7a897))).map Grid.toRows)
private def box5674_13_gram4_run0 : Option (Grid 12) := box5674_13_gram4_run0Rows.map Grid.ofRows
private theorem box5674_13_gram4_run0_eq : (box5674_13_gram3_left.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b498749881949874749898747498987474989874749898a7a897)) = box5674_13_gram4_run0 := by decide +kernel

private def box5674_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_run0.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b4987498819498747498))).map Grid.toRows)
private def box5674_13_gram4_run8 : Option (Grid 12) := box5674_13_gram4_run8Rows.map Grid.ofRows
private theorem box5674_13_gram4_run8_eq : (box5674_13_gram4_run0.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b4987498819498747498)) = box5674_13_gram4_run8 := by decide +kernel

private def box5674_13_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_run8.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984))).map Grid.toRows)
private def box5674_13_gram4_run16 : Option (Grid 12) := box5674_13_gram4_run16Rows.map Grid.ofRows
private theorem box5674_13_gram4_run16_eq : (box5674_13_gram4_run8.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984)) = box5674_13_gram4_run16 := by decide +kernel

private def box5674_13_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_run16.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984))).map Grid.toRows)
private def box5674_13_gram4_run24 : Option (Grid 12) := box5674_13_gram4_run24Rows.map Grid.ofRows
private theorem box5674_13_gram4_run24_eq : (box5674_13_gram4_run16.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984)) = box5674_13_gram4_run24 := by decide +kernel

private def box5674_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_run24.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b184))).map Grid.toRows)
private def box5674_13_gram4_run32 : Option (Grid 12) := box5674_13_gram4_run32Rows.map Grid.ofRows
private theorem box5674_13_gram4_run32_eq : (box5674_13_gram4_run24.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b184)) = box5674_13_gram4_run32 := by decide +kernel

private def box5674_13_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_run32.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b184))).map Grid.toRows)
private def box5674_13_gram4_run40 : Option (Grid 12) := box5674_13_gram4_run40Rows.map Grid.ofRows
private theorem box5674_13_gram4_run40_eq : (box5674_13_gram4_run32.bind (run row5674Orientation.signs 8 0xb4987498b1849874b162b932b291b4987498b984b184)) = box5674_13_gram4_run40 := by decide +kernel

private def box5674_13_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_run40.bind (run row5674Orientation.signs 3 0xb4987498b184))).map Grid.toRows)
private def box5674_13_gram4_run48 : Option (Grid 12) := box5674_13_gram4_run48Rows.map Grid.ofRows
private theorem box5674_13_gram4_run48_eq : (box5674_13_gram4_run40.bind (run row5674Orientation.signs 3 0xb4987498b184)) = box5674_13_gram4_run48 := by decide +kernel

private theorem box5674_13_gram4_run : box5674_13_gram3_left.bind (run row5674Orientation.signs 51 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b498749881949874749898747498987474989874749898a7a897) = box5674_13_gram4_run48 :=
  run_from_eq row5674Orientation.signs 8 43 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b498749881949874749898747498987474989874749898a7a897 box5674_13_gram4_run0_eq (run_from_eq row5674Orientation.signs 8 35 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b4987498819498747498 box5674_13_gram4_run8_eq (run_from_eq row5674Orientation.signs 8 27 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984 box5674_13_gram4_run16_eq (run_from_eq row5674Orientation.signs 8 19 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984 box5674_13_gram4_run24_eq (run_from_eq row5674Orientation.signs 8 11 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b184 box5674_13_gram4_run32_eq (run_from_eq row5674Orientation.signs 8 3 0xb4987498b1849874b162b932b291b4987498b984b184 box5674_13_gram4_run40_eq (box5674_13_gram4_run48_eq))))))

private def box5674_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram4_run48 0 0 1 9 (68294863281353) false).map Grid.toRows)
private def box5674_13_gram4_left : Option (Grid 12) := box5674_13_gram4_leftRows.map Grid.ofRows
private theorem box5674_13_gram4_left_eq : splitChild? row5674Orientation.signs box5674_13_gram4_run48 0 0 1 9 (68294863281353) false = box5674_13_gram4_left := by decide +kernel

private def box5674_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram4_run48 0 0 1 9 (68294863281353) true).map Grid.toRows)
private def box5674_13_gram4_right : Option (Grid 12) := box5674_13_gram4_rightRows.map Grid.ofRows
private theorem box5674_13_gram4_right_eq : splitChild? row5674Orientation.signs box5674_13_gram4_run48 0 0 1 9 (68294863281353) true = box5674_13_gram4_right := by decide +kernel

private def box5674_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_left.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b4987498b1849874b1624391b291b961b921))).map Grid.toRows)
private def box5674_13_gram5_run0 : Option (Grid 12) := box5674_13_gram5_run0Rows.map Grid.ofRows
private theorem box5674_13_gram5_run0_eq : (box5674_13_gram4_left.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b4987498b1849874b1624391b291b961b921)) = box5674_13_gram5_run0 := by decide +kernel

private def box5674_13_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run0.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b498))).map Grid.toRows)
private def box5674_13_gram5_run8 : Option (Grid 12) := box5674_13_gram5_run8Rows.map Grid.ofRows
private theorem box5674_13_gram5_run8_eq : (box5674_13_gram5_run0.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b498)) = box5674_13_gram5_run8 := by decide +kernel

private def box5674_13_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run8.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498))).map Grid.toRows)
private def box5674_13_gram5_run16 : Option (Grid 12) := box5674_13_gram5_run16Rows.map Grid.ofRows
private theorem box5674_13_gram5_run16_eq : (box5674_13_gram5_run8.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498)) = box5674_13_gram5_run16 := by decide +kernel

private def box5674_13_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run16.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074))).map Grid.toRows)
private def box5674_13_gram5_run24 : Option (Grid 12) := box5674_13_gram5_run24Rows.map Grid.ofRows
private theorem box5674_13_gram5_run24_eq : (box5674_13_gram5_run16.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074)) = box5674_13_gram5_run24 := by decide +kernel

private def box5674_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run24.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031))).map Grid.toRows)
private def box5674_13_gram5_run32 : Option (Grid 12) := box5674_13_gram5_run32Rows.map Grid.ofRows
private theorem box5674_13_gram5_run32_eq : (box5674_13_gram5_run24.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031)) = box5674_13_gram5_run32 := by decide +kernel

private def box5674_13_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run32.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498))).map Grid.toRows)
private def box5674_13_gram5_run40 : Option (Grid 12) := box5674_13_gram5_run40Rows.map Grid.ofRows
private theorem box5674_13_gram5_run40_eq : (box5674_13_gram5_run32.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498)) = box5674_13_gram5_run40 := by decide +kernel

private def box5674_13_gram5_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run40.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961))).map Grid.toRows)
private def box5674_13_gram5_run48 : Option (Grid 12) := box5674_13_gram5_run48Rows.map Grid.ofRows
private theorem box5674_13_gram5_run48_eq : (box5674_13_gram5_run40.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961)) = box5674_13_gram5_run48 := by decide +kernel

private def box5674_13_gram5_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram5_run48.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210))).map Grid.toRows)
private def box5674_13_gram5_run56 : Option (Grid 12) := box5674_13_gram5_run56Rows.map Grid.ofRows
private theorem box5674_13_gram5_run56_eq : (box5674_13_gram5_run48.bind (run row5674Orientation.signs 8 0x312021b6b184b4813261b13021303210)) = box5674_13_gram5_run56 := by decide +kernel

private theorem box5674_13_gram5_run : box5674_13_gram4_left.bind (run row5674Orientation.signs 64 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b4987498b1849874b1624391b291b961b921) = box5674_13_gram5_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b4987498b1849874b1624391b291b961b921 box5674_13_gram5_run0_eq (run_from_eq row5674Orientation.signs 8 48 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b498 box5674_13_gram5_run8_eq (run_from_eq row5674Orientation.signs 8 40 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498 box5674_13_gram5_run16_eq (run_from_eq row5674Orientation.signs 8 32 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074 box5674_13_gram5_run24_eq (run_from_eq row5674Orientation.signs 8 24 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031 box5674_13_gram5_run32_eq (run_from_eq row5674Orientation.signs 8 16 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498 box5674_13_gram5_run40_eq (run_from_eq row5674Orientation.signs 8 8 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961 box5674_13_gram5_run48_eq (box5674_13_gram5_run56_eq)))))))

def box5674_13_gram5 : Tree 12 := .close 64 0x312021b6b184b4813261b13021303210b49821b6b3968194b1849874b062b961b2613261b031b921b13021303210b498749821b6b396b1849874b062b261b031b921b4987498b396b18498749374b074b162b062b291b961b921b798b4987498b1849874b162b291b9614031b921b4987498b1849874b1624391b291b961b921
private theorem box5674_13_gram5_checked : box5674_13_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram5_run (by decide +kernel)

private def box5674_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram4_right.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031b798b49871937143b9324391b2919321))).map Grid.toRows)
private def box5674_13_gram6_run0 : Option (Grid 12) := box5674_13_gram6_run0Rows.map Grid.ofRows
private theorem box5674_13_gram6_run0_eq : (box5674_13_gram4_right.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031b798b49871937143b9324391b2919321)) = box5674_13_gram6_run0 := by decide +kernel

private def box5674_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram6_run0.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031))).map Grid.toRows)
private def box5674_13_gram6_run8 : Option (Grid 12) := box5674_13_gram6_run8Rows.map Grid.ofRows
private theorem box5674_13_gram6_run8_eq : (box5674_13_gram6_run0.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031)) = box5674_13_gram6_run8 := by decide +kernel

private def box5674_13_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram6_run8.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430))).map Grid.toRows)
private def box5674_13_gram6_run16 : Option (Grid 12) := box5674_13_gram6_run16Rows.map Grid.ofRows
private theorem box5674_13_gram6_run16_eq : (box5674_13_gram6_run8.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430)) = box5674_13_gram6_run16 := by decide +kernel

private def box5674_13_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram6_run16.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184))).map Grid.toRows)
private def box5674_13_gram6_run24 : Option (Grid 12) := box5674_13_gram6_run24Rows.map Grid.ofRows
private theorem box5674_13_gram6_run24_eq : (box5674_13_gram6_run16.bind (run row5674Orientation.signs 8 0x312021b6b18461323261b4302130321021b6b396b184)) = box5674_13_gram6_run24 := by decide +kernel

private def box5674_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram6_run24.bind (run row5674Orientation.signs 3 0x312021b6b184))).map Grid.toRows)
private def box5674_13_gram6_run32 : Option (Grid 12) := box5674_13_gram6_run32Rows.map Grid.ofRows
private theorem box5674_13_gram6_run32_eq : (box5674_13_gram6_run24.bind (run row5674Orientation.signs 3 0x312021b6b184)) = box5674_13_gram6_run32 := by decide +kernel

private theorem box5674_13_gram6_run : box5674_13_gram4_right.bind (run row5674Orientation.signs 35 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031b798b49871937143b9324391b2919321) = box5674_13_gram6_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031b798b49871937143b9324391b2919321 box5674_13_gram6_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031 box5674_13_gram6_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430 box5674_13_gram6_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x312021b6b18461323261b4302130321021b6b396b184 box5674_13_gram6_run24_eq (box5674_13_gram6_run32_eq))))

def box5674_13_gram6 : Tree 12 := .close 35 0x312021b6b18461323261b4302130321021b6b396b184b062b291b921b430b184b062b291b430b031b071b184b074b162b062b2914031b798b49871937143b9324391b2919321
private theorem box5674_13_gram6_checked : box5674_13_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram6_run (by decide +kernel)

def box5674_13_gram4 : Tree 12 := .split 51 0xb4987498b1849874b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b162b932b291b4987498b984b18498749374b932b291b4987498b984b18498749374b498749881949874749898747498987474989874749898a7a897 1 9 (68294863281353) box5674_13_gram5 box5674_13_gram6
theorem box5674_13_gram4_checked : box5674_13_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram4_run box5674_13_gram4_left_eq box5674_13_gram4_right_eq box5674_13_gram5_checked box5674_13_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
