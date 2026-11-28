module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram54_right.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_14_gram68_run0 : Option (Grid 12) := box5674_14_gram68_run0Rows.map Grid.ofRows
private theorem box5674_14_gram68_run0_eq : (box5674_14_gram54_right.bind (run row5674Orientation.signs 1 0x9073)) = box5674_14_gram68_run0 := by decide +kernel

private theorem box5674_14_gram68_run : box5674_14_gram54_right.bind (run row5674Orientation.signs 1 0x9073) = box5674_14_gram68_run0 :=
  box5674_14_gram68_run0_eq

private def box5674_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram68_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram68_left : Option (Grid 12) := box5674_14_gram68_leftRows.map Grid.ofRows
private theorem box5674_14_gram68_left_eq : splitChild? row5674Orientation.signs box5674_14_gram68_run0 0 0 3 9 (-149939572190111) false = box5674_14_gram68_left := by decide +kernel

private def box5674_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram68_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram68_right : Option (Grid 12) := box5674_14_gram68_rightRows.map Grid.ofRows
private theorem box5674_14_gram68_right_eq : splitChild? row5674Orientation.signs box5674_14_gram68_run0 0 0 3 9 (-149939572190111) true = box5674_14_gram68_right := by decide +kernel

private def box5674_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram68_left.bind (run row5674Orientation.signs 8 0xb073b263b3968396b062b932b263b796b396b93298703210b39632618041403121907693b293907390638043b9324391))).map Grid.toRows)
private def box5674_14_gram69_run0 : Option (Grid 12) := box5674_14_gram69_run0Rows.map Grid.ofRows
private theorem box5674_14_gram69_run0_eq : (box5674_14_gram68_left.bind (run row5674Orientation.signs 8 0xb073b263b3968396b062b932b263b796b396b93298703210b39632618041403121907693b293907390638043b9324391)) = box5674_14_gram69_run0 := by decide +kernel

private def box5674_14_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram69_run0.bind (run row5674Orientation.signs 8 0xb073b263b3968396b062b932b263b796b396b93298703210b396326180414031))).map Grid.toRows)
private def box5674_14_gram69_run8 : Option (Grid 12) := box5674_14_gram69_run8Rows.map Grid.ofRows
private theorem box5674_14_gram69_run8_eq : (box5674_14_gram69_run0.bind (run row5674Orientation.signs 8 0xb073b263b3968396b062b932b263b796b396b93298703210b396326180414031)) = box5674_14_gram69_run8 := by decide +kernel

private def box5674_14_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram69_run8.bind (run row5674Orientation.signs 8 0xb073b263b3968396b062b932b263b796))).map Grid.toRows)
private def box5674_14_gram69_run16 : Option (Grid 12) := box5674_14_gram69_run16Rows.map Grid.ofRows
private theorem box5674_14_gram69_run16_eq : (box5674_14_gram69_run8.bind (run row5674Orientation.signs 8 0xb073b263b3968396b062b932b263b796)) = box5674_14_gram69_run16 := by decide +kernel

private theorem box5674_14_gram69_run : box5674_14_gram68_left.bind (run row5674Orientation.signs 24 0xb073b263b3968396b062b932b263b796b396b93298703210b39632618041403121907693b293907390638043b9324391) = box5674_14_gram69_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0xb073b263b3968396b062b932b263b796b396b93298703210b39632618041403121907693b293907390638043b9324391 box5674_14_gram69_run0_eq (run_from_eq row5674Orientation.signs 8 8 0xb073b263b3968396b062b932b263b796b396b93298703210b396326180414031 box5674_14_gram69_run8_eq (box5674_14_gram69_run16_eq))

private def box5674_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram69_run16 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5674_14_gram69_left : Option (Grid 12) := box5674_14_gram69_leftRows.map Grid.ofRows
private theorem box5674_14_gram69_left_eq : splitChild? row5674Orientation.signs box5674_14_gram69_run16 0 0 1 9 (45051599095779) false = box5674_14_gram69_left := by decide +kernel

private def box5674_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram69_run16 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5674_14_gram69_right : Option (Grid 12) := box5674_14_gram69_rightRows.map Grid.ofRows
private theorem box5674_14_gram69_right_eq : splitChild? row5674Orientation.signs box5674_14_gram69_run16 0 0 1 9 (45051599095779) true = box5674_14_gram69_right := by decide +kernel

private def box5674_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram69_left.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b430321071968194b263b06243914091926132612190))).map Grid.toRows)
private def box5674_14_gram70_run0 : Option (Grid 12) := box5674_14_gram70_run0Rows.map Grid.ofRows
private theorem box5674_14_gram70_run0_eq : (box5674_14_gram69_left.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b430321071968194b263b06243914091926132612190)) = box5674_14_gram70_run0 := by decide +kernel

private def box5674_14_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run0.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b43032107196))).map Grid.toRows)
private def box5674_14_gram70_run8 : Option (Grid 12) := box5674_14_gram70_run8Rows.map Grid.ofRows
private theorem box5674_14_gram70_run8_eq : (box5674_14_gram70_run0.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b43032107196)) = box5674_14_gram70_run8 := by decide +kernel

private def box5674_14_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run8.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184))).map Grid.toRows)
private def box5674_14_gram70_run16 : Option (Grid 12) := box5674_14_gram70_run16Rows.map Grid.ofRows
private theorem box5674_14_gram70_run16_eq : (box5674_14_gram70_run8.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184)) = box5674_14_gram70_run16 := by decide +kernel

private def box5674_14_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run16.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932))).map Grid.toRows)
private def box5674_14_gram70_run24 : Option (Grid 12) := box5674_14_gram70_run24Rows.map Grid.ofRows
private theorem box5674_14_gram70_run24_eq : (box5674_14_gram70_run16.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932)) = box5674_14_gram70_run24 := by decide +kernel

private def box5674_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run24.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8))).map Grid.toRows)
private def box5674_14_gram70_run32 : Option (Grid 12) := box5674_14_gram70_run32Rows.map Grid.ofRows
private theorem box5674_14_gram70_run32_eq : (box5674_14_gram70_run24.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8)) = box5674_14_gram70_run32 := by decide +kernel

private def box5674_14_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run32.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b184))).map Grid.toRows)
private def box5674_14_gram70_run40 : Option (Grid 12) := box5674_14_gram70_run40Rows.map Grid.ofRows
private theorem box5674_14_gram70_run40_eq : (box5674_14_gram70_run32.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b184)) = box5674_14_gram70_run40 := by decide +kernel

private def box5674_14_gram70_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run40.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261))).map Grid.toRows)
private def box5674_14_gram70_run48 : Option (Grid 12) := box5674_14_gram70_run48Rows.map Grid.ofRows
private theorem box5674_14_gram70_run48_eq : (box5674_14_gram70_run40.bind (run row5674Orientation.signs 8 0x71b8b79681b481747143b162b932613292b1b961b2613261)) = box5674_14_gram70_run48 := by decide +kernel

private def box5674_14_gram70_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram70_run48.bind (run row5674Orientation.signs 4 0x71b8b79681b48174))).map Grid.toRows)
private def box5674_14_gram70_run56 : Option (Grid 12) := box5674_14_gram70_run56Rows.map Grid.ofRows
private theorem box5674_14_gram70_run56_eq : (box5674_14_gram70_run48.bind (run row5674Orientation.signs 4 0x71b8b79681b48174)) = box5674_14_gram70_run56 := by decide +kernel

private theorem box5674_14_gram70_run : box5674_14_gram69_left.bind (run row5674Orientation.signs 60 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b430321071968194b263b06243914091926132612190) = box5674_14_gram70_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b430321071968194b263b06243914091926132612190 box5674_14_gram70_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b43032107196 box5674_14_gram70_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184 box5674_14_gram70_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932 box5674_14_gram70_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8 box5674_14_gram70_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b184 box5674_14_gram70_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x71b8b79681b481747143b162b932613292b1b961b2613261 box5674_14_gram70_run48_eq (box5674_14_gram70_run56_eq)))))))

def box5674_14_gram70 : Tree 12 := .close 60 0x71b8b79681b481747143b162b932613292b1b961b2613261b430b130321074b821b6b796b396b1848174b062b291b031b9212190b43074b8b796b396b1848174b073b162b062b932b2919261b430321074b8b796b396b184b062b932326140312190b430321071968194b263b06243914091926132612190
private theorem box5674_14_gram70_checked : box5674_14_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram69_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram70_run (by decide +kernel)

private def box5674_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram69_right.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796b18471938143b062439140919031b430))).map Grid.toRows)
private def box5674_14_gram71_run0 : Option (Grid 12) := box5674_14_gram71_run0Rows.map Grid.ofRows
private theorem box5674_14_gram71_run0_eq : (box5674_14_gram69_right.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796b18471938143b062439140919031b430)) = box5674_14_gram71_run0 := by decide +kernel

private def box5674_14_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram71_run0.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796))).map Grid.toRows)
private def box5674_14_gram71_run8 : Option (Grid 12) := box5674_14_gram71_run8Rows.map Grid.ofRows
private theorem box5674_14_gram71_run8_eq : (box5674_14_gram71_run0.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796)) = box5674_14_gram71_run8 := by decide +kernel

private def box5674_14_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram71_run8.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184))).map Grid.toRows)
private def box5674_14_gram71_run16 : Option (Grid 12) := box5674_14_gram71_run16Rows.map Grid.ofRows
private theorem box5674_14_gram71_run16_eq : (box5674_14_gram71_run8.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184)) = box5674_14_gram71_run16 := by decide +kernel

private def box5674_14_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram71_run16.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162))).map Grid.toRows)
private def box5674_14_gram71_run24 : Option (Grid 12) := box5674_14_gram71_run24Rows.map Grid.ofRows
private theorem box5674_14_gram71_run24_eq : (box5674_14_gram71_run16.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162)) = box5674_14_gram71_run24 := by decide +kernel

private def box5674_14_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram71_run24.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031))).map Grid.toRows)
private def box5674_14_gram71_run32 : Option (Grid 12) := box5674_14_gram71_run32Rows.map Grid.ofRows
private theorem box5674_14_gram71_run32_eq : (box5674_14_gram71_run24.bind (run row5674Orientation.signs 8 0xb310b396b1848174b062b961b261b231b031)) = box5674_14_gram71_run32 := by decide +kernel

private def box5674_14_gram71_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram71_run32.bind (run row5674Orientation.signs 1 0xb310))).map Grid.toRows)
private def box5674_14_gram71_run40 : Option (Grid 12) := box5674_14_gram71_run40Rows.map Grid.ofRows
private theorem box5674_14_gram71_run40_eq : (box5674_14_gram71_run32.bind (run row5674Orientation.signs 1 0xb310)) = box5674_14_gram71_run40 := by decide +kernel

private theorem box5674_14_gram71_run : box5674_14_gram69_right.bind (run row5674Orientation.signs 41 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796b18471938143b062439140919031b430) = box5674_14_gram71_run40 :=
  run_from_eq row5674Orientation.signs 8 33 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796b18471938143b062439140919031b430 box5674_14_gram71_run0_eq (run_from_eq row5674Orientation.signs 8 25 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796 box5674_14_gram71_run8_eq (run_from_eq row5674Orientation.signs 8 17 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184 box5674_14_gram71_run16_eq (run_from_eq row5674Orientation.signs 8 9 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162 box5674_14_gram71_run24_eq (run_from_eq row5674Orientation.signs 8 1 0xb310b396b1848174b062b961b261b231b031 box5674_14_gram71_run32_eq (box5674_14_gram71_run40_eq)))))

def box5674_14_gram71 : Tree 12 := .close 41 0xb310b396b1848174b062b961b261b231b031b921b43074b8b796b396b1848174b162b062b932b291b430321074b8b796b184b073b062b932b2912190b4306097b796b18471938143b062439140919031b430
private theorem box5674_14_gram71_checked : box5674_14_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram71_run (by decide +kernel)

def box5674_14_gram69 : Tree 12 := .split 24 0xb073b263b3968396b062b932b263b796b396b93298703210b39632618041403121907693b293907390638043b9324391 1 9 (45051599095779) box5674_14_gram70 box5674_14_gram71
private theorem box5674_14_gram69_checked : box5674_14_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram69_run box5674_14_gram69_left_eq box5674_14_gram69_right_eq box5674_14_gram70_checked box5674_14_gram71_checked

private def box5674_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram68_right.bind (run row5674Orientation.signs 8 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a173716398702130a39732967693b29380939063))).map Grid.toRows)
private def box5674_14_gram72_run0 : Option (Grid 12) := box5674_14_gram72_run0Rows.map Grid.ofRows
private theorem box5674_14_gram72_run0_eq : (box5674_14_gram68_right.bind (run row5674Orientation.signs 8 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a173716398702130a39732967693b29380939063)) = box5674_14_gram72_run0 := by decide +kernel

private def box5674_14_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram72_run0.bind (run row5674Orientation.signs 8 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a1737163))).map Grid.toRows)
private def box5674_14_gram72_run8 : Option (Grid 12) := box5674_14_gram72_run8Rows.map Grid.ofRows
private theorem box5674_14_gram72_run8_eq : (box5674_14_gram72_run0.bind (run row5674Orientation.signs 8 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a1737163)) = box5674_14_gram72_run8 := by decide +kernel

private def box5674_14_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram72_run8.bind (run row5674Orientation.signs 8 0xa295b1625062603295b03210b0625062b932603221303210b293b0732130))).map Grid.toRows)
private def box5674_14_gram72_run16 : Option (Grid 12) := box5674_14_gram72_run16Rows.map Grid.ofRows
private theorem box5674_14_gram72_run16_eq : (box5674_14_gram72_run8.bind (run row5674Orientation.signs 8 0xa295b1625062603295b03210b0625062b932603221303210b293b0732130)) = box5674_14_gram72_run16 := by decide +kernel

private def box5674_14_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram72_run16.bind (run row5674Orientation.signs 7 0xa295b1625062603295b03210b062))).map Grid.toRows)
private def box5674_14_gram72_run24 : Option (Grid 12) := box5674_14_gram72_run24Rows.map Grid.ofRows
private theorem box5674_14_gram72_run24_eq : (box5674_14_gram72_run16.bind (run row5674Orientation.signs 7 0xa295b1625062603295b03210b062)) = box5674_14_gram72_run24 := by decide +kernel

private theorem box5674_14_gram72_run : box5674_14_gram68_right.bind (run row5674Orientation.signs 31 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a173716398702130a39732967693b29380939063) = box5674_14_gram72_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a173716398702130a39732967693b29380939063 box5674_14_gram72_run0_eq (run_from_eq row5674Orientation.signs 8 15 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a1737163 box5674_14_gram72_run8_eq (run_from_eq row5674Orientation.signs 8 7 0xa295b1625062603295b03210b0625062b932603221303210b293b0732130 box5674_14_gram72_run16_eq (box5674_14_gram72_run24_eq)))

private def box5674_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram72_run24 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5674_14_gram72_left : Option (Grid 12) := box5674_14_gram72_leftRows.map Grid.ofRows
private theorem box5674_14_gram72_left_eq : splitChild? row5674Orientation.signs box5674_14_gram72_run24 0 0 1 9 (45051599095779) false = box5674_14_gram72_left := by decide +kernel

private def box5674_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram72_run24 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5674_14_gram72_right : Option (Grid 12) := box5674_14_gram72_rightRows.map Grid.ofRows
private theorem box5674_14_gram72_right_eq : splitChild? row5674Orientation.signs box5674_14_gram72_run24 0 0 1 9 (45051599095779) true = box5674_14_gram72_right := by decide +kernel

private def box5674_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram72_left.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b29395a2b9324391a2914091926190312190))).map Grid.toRows)
private def box5674_14_gram73_run0 : Option (Grid 12) := box5674_14_gram73_run0Rows.map Grid.ofRows
private theorem box5674_14_gram73_run0_eq : (box5674_14_gram72_left.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b29395a2b9324391a2914091926190312190)) = box5674_14_gram73_run0 := by decide +kernel

private def box5674_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run0.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b293))).map Grid.toRows)
private def box5674_14_gram73_run8 : Option (Grid 12) := box5674_14_gram73_run8Rows.map Grid.ofRows
private theorem box5674_14_gram73_run8_eq : (box5674_14_gram73_run0.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b293)) = box5674_14_gram73_run8 := by decide +kernel

private def box5674_14_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run8.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a29192614031))).map Grid.toRows)
private def box5674_14_gram73_run16 : Option (Grid 12) := box5674_14_gram73_run16Rows.map Grid.ofRows
private theorem box5674_14_gram73_run16_eq : (box5674_14_gram73_run8.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a29192614031)) = box5674_14_gram73_run16 := by decide +kernel

private def box5674_14_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run16.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5))).map Grid.toRows)
private def box5674_14_gram73_run24 : Option (Grid 12) := box5674_14_gram73_run24Rows.map Grid.ofRows
private theorem box5674_14_gram73_run24_eq : (box5674_14_gram73_run16.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5)) = box5674_14_gram73_run24 := by decide +kernel

private def box5674_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run24.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190))).map Grid.toRows)
private def box5674_14_gram73_run32 : Option (Grid 12) := box5674_14_gram73_run32Rows.map Grid.ofRows
private theorem box5674_14_gram73_run32_eq : (box5674_14_gram73_run24.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190)) = box5674_14_gram73_run32 := by decide +kernel

private def box5674_14_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run32.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b062))).map Grid.toRows)
private def box5674_14_gram73_run40 : Option (Grid 12) := box5674_14_gram73_run40Rows.map Grid.ofRows
private theorem box5674_14_gram73_run40_eq : (box5674_14_gram73_run32.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b062)) = box5674_14_gram73_run40 := by decide +kernel

private def box5674_14_gram73_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run40.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184))).map Grid.toRows)
private def box5674_14_gram73_run48 : Option (Grid 12) := box5674_14_gram73_run48Rows.map Grid.ofRows
private theorem box5674_14_gram73_run48_eq : (box5674_14_gram73_run40.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184)) = box5674_14_gram73_run48 := by decide +kernel

private def box5674_14_gram73_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run48.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91))).map Grid.toRows)
private def box5674_14_gram73_run56 : Option (Grid 12) := box5674_14_gram73_run56Rows.map Grid.ofRows
private theorem box5674_14_gram73_run56_eq : (box5674_14_gram73_run48.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91)) = box5674_14_gram73_run56 := by decide +kernel

private def box5674_14_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram73_run56.bind (run row5674Orientation.signs 6 0x3210329792b621b672a5a295))).map Grid.toRows)
private def box5674_14_gram73_run64 : Option (Grid 12) := box5674_14_gram73_run64Rows.map Grid.ofRows
private theorem box5674_14_gram73_run64_eq : (box5674_14_gram73_run56.bind (run row5674Orientation.signs 6 0x3210329792b621b672a5a295)) = box5674_14_gram73_run64 := by decide +kernel

private theorem box5674_14_gram73_run : box5674_14_gram72_left.bind (run row5674Orientation.signs 70 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b29395a2b9324391a2914091926190312190) = box5674_14_gram73_run64 :=
  run_from_eq row5674Orientation.signs 8 62 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b29395a2b9324391a2914091926190312190 box5674_14_gram73_run0_eq (run_from_eq row5674Orientation.signs 8 54 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b293 box5674_14_gram73_run8_eq (run_from_eq row5674Orientation.signs 8 46 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a29192614031 box5674_14_gram73_run16_eq (run_from_eq row5674Orientation.signs 8 38 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5 box5674_14_gram73_run24_eq (run_from_eq row5674Orientation.signs 8 30 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190 box5674_14_gram73_run32_eq (run_from_eq row5674Orientation.signs 8 22 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b062 box5674_14_gram73_run40_eq (run_from_eq row5674Orientation.signs 8 14 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184 box5674_14_gram73_run48_eq (run_from_eq row5674Orientation.signs 8 6 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91 box5674_14_gram73_run56_eq (box5674_14_gram73_run64_eq))))))))

def box5674_14_gram73 : Tree 12 := .close 70 0x3210329792b621b672a5a295b184817495b3759353b295b1a2b1ba91b291b961b921b430532074b853a7b184817451b37293a173b0437192b162b06250626032b291b0919261403175902190b43053204310321074b8b396329672a5a295b18495a2b062b932a2919261403175902190b430b3963296a2958194b29395a2b9324391a2914091926190312190
private theorem box5674_14_gram73_checked : box5674_14_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram73_run (by decide +kernel)

private def box5674_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram72_right.bind (run row5674Orientation.signs 3 0xb43043914091))).map Grid.toRows)
private def box5674_14_gram74_run0 : Option (Grid 12) := box5674_14_gram74_run0Rows.map Grid.ofRows
private theorem box5674_14_gram74_run0_eq : (box5674_14_gram72_right.bind (run row5674Orientation.signs 3 0xb43043914091)) = box5674_14_gram74_run0 := by decide +kernel

private theorem box5674_14_gram74_run : box5674_14_gram72_right.bind (run row5674Orientation.signs 3 0xb43043914091) = box5674_14_gram74_run0 :=
  box5674_14_gram74_run0_eq

private def box5674_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram74_run0 0 0 7 9 (-85200568347397) false).map Grid.toRows)
private def box5674_14_gram74_left : Option (Grid 12) := box5674_14_gram74_leftRows.map Grid.ofRows
private theorem box5674_14_gram74_left_eq : splitChild? row5674Orientation.signs box5674_14_gram74_run0 0 0 7 9 (-85200568347397) false = box5674_14_gram74_left := by decide +kernel

private def box5674_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram74_run0 0 0 7 9 (-85200568347397) true).map Grid.toRows)
private def box5674_14_gram74_right : Option (Grid 12) := box5674_14_gram74_rightRows.map Grid.ofRows
private theorem box5674_14_gram74_right_eq : splitChild? row5674Orientation.signs box5674_14_gram74_run0 0 0 7 9 (-85200568347397) true = box5674_14_gram74_right := by decide +kernel

private def box5674_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram74_left.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b184b4308174b073716374b8b7967693))).map Grid.toRows)
private def box5674_14_gram75_run0 : Option (Grid 12) := box5674_14_gram75_run0Rows.map Grid.ofRows
private theorem box5674_14_gram75_run0_eq : (box5674_14_gram74_left.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b184b4308174b073716374b8b7967693)) = box5674_14_gram75_run0 := by decide +kernel

private def box5674_14_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run0.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396))).map Grid.toRows)
private def box5674_14_gram75_run8 : Option (Grid 12) := box5674_14_gram75_run8Rows.map Grid.ofRows
private theorem box5674_14_gram75_run8_eq : (box5674_14_gram75_run0.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396)) = box5674_14_gram75_run8 := by decide +kernel

private def box5674_14_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run8.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396))).map Grid.toRows)
private def box5674_14_gram75_run16 : Option (Grid 12) := box5674_14_gram75_run16Rows.map Grid.ofRows
private theorem box5674_14_gram75_run16_eq : (box5674_14_gram75_run8.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396)) = box5674_14_gram75_run16 := by decide +kernel

private def box5674_14_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run16.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396))).map Grid.toRows)
private def box5674_14_gram75_run24 : Option (Grid 12) := box5674_14_gram75_run24Rows.map Grid.ofRows
private theorem box5674_14_gram75_run24_eq : (box5674_14_gram75_run16.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396)) = box5674_14_gram75_run24 := by decide +kernel

private def box5674_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run24.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8))).map Grid.toRows)
private def box5674_14_gram75_run32 : Option (Grid 12) := box5674_14_gram75_run32Rows.map Grid.ofRows
private theorem box5674_14_gram75_run32_eq : (box5674_14_gram75_run24.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8)) = box5674_14_gram75_run32 := by decide +kernel

private def box5674_14_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run32.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430))).map Grid.toRows)
private def box5674_14_gram75_run40 : Option (Grid 12) := box5674_14_gram75_run40Rows.map Grid.ofRows
private theorem box5674_14_gram75_run40_eq : (box5674_14_gram75_run32.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430)) = box5674_14_gram75_run40 := by decide +kernel

private def box5674_14_gram75_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run40.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062))).map Grid.toRows)
private def box5674_14_gram75_run48 : Option (Grid 12) := box5674_14_gram75_run48Rows.map Grid.ofRows
private theorem box5674_14_gram75_run48_eq : (box5674_14_gram75_run40.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062)) = box5674_14_gram75_run48 := by decide +kernel

private def box5674_14_gram75_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run48.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291))).map Grid.toRows)
private def box5674_14_gram75_run56 : Option (Grid 12) := box5674_14_gram75_run56Rows.map Grid.ofRows
private theorem box5674_14_gram75_run56_eq : (box5674_14_gram75_run48.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291)) = box5674_14_gram75_run56 := by decide +kernel

private def box5674_14_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run56.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430))).map Grid.toRows)
private def box5674_14_gram75_run64 : Option (Grid 12) := box5674_14_gram75_run64Rows.map Grid.ofRows
private theorem box5674_14_gram75_run64_eq : (box5674_14_gram75_run56.bind (run row5674Orientation.signs 8 0x21b6b396b1848174b062b932b291b961b031b430)) = box5674_14_gram75_run64 := by decide +kernel

private def box5674_14_gram75_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_run64.bind (run row5674Orientation.signs 2 0x21b6b396))).map Grid.toRows)
private def box5674_14_gram75_run72 : Option (Grid 12) := box5674_14_gram75_run72Rows.map Grid.ofRows
private theorem box5674_14_gram75_run72_eq : (box5674_14_gram75_run64.bind (run row5674Orientation.signs 2 0x21b6b396)) = box5674_14_gram75_run72 := by decide +kernel

private theorem box5674_14_gram75_run : box5674_14_gram74_left.bind (run row5674Orientation.signs 74 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b184b4308174b073716374b8b7967693) = box5674_14_gram75_run72 :=
  run_from_eq row5674Orientation.signs 8 66 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b184b4308174b073716374b8b7967693 box5674_14_gram75_run0_eq (run_from_eq row5674Orientation.signs 8 58 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396 box5674_14_gram75_run8_eq (run_from_eq row5674Orientation.signs 8 50 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396 box5674_14_gram75_run16_eq (run_from_eq row5674Orientation.signs 8 42 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396 box5674_14_gram75_run24_eq (run_from_eq row5674Orientation.signs 8 34 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8 box5674_14_gram75_run32_eq (run_from_eq row5674Orientation.signs 8 26 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430 box5674_14_gram75_run40_eq (run_from_eq row5674Orientation.signs 8 18 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062 box5674_14_gram75_run48_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291 box5674_14_gram75_run56_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b396b1848174b062b932b291b961b031b430 box5674_14_gram75_run64_eq (box5674_14_gram75_run72_eq)))))))))

private def box5674_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram75_run72 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5674_14_gram75_left : Option (Grid 12) := box5674_14_gram75_leftRows.map Grid.ofRows
private theorem box5674_14_gram75_left_eq : splitChild? row5674Orientation.signs box5674_14_gram75_run72 0 0 3 9 (-140041263931378) false = box5674_14_gram75_left := by decide +kernel

private def box5674_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram75_run72 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5674_14_gram75_right : Option (Grid 12) := box5674_14_gram75_rightRows.map Grid.ofRows
private theorem box5674_14_gram75_right_eq : splitChild? row5674Orientation.signs box5674_14_gram75_run72 0 0 3 9 (-140041263931378) true = box5674_14_gram75_right := by decide +kernel

private def box5674_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_left.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210))).map Grid.toRows)
private def box5674_14_gram76_run0 : Option (Grid 12) := box5674_14_gram76_run0Rows.map Grid.ofRows
private theorem box5674_14_gram76_run0_eq : (box5674_14_gram75_left.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210)) = box5674_14_gram76_run0 := by decide +kernel

private theorem box5674_14_gram76_run : box5674_14_gram75_left.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210) = box5674_14_gram76_run0 :=
  box5674_14_gram76_run0_eq

def box5674_14_gram76 : Tree 12 := .close 5 0x62b1b261b13021303210
private theorem box5674_14_gram76_checked : box5674_14_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram76_run (by decide +kernel)

private def box5674_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram75_right.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210))).map Grid.toRows)
private def box5674_14_gram77_run0 : Option (Grid 12) := box5674_14_gram77_run0Rows.map Grid.ofRows
private theorem box5674_14_gram77_run0_eq : (box5674_14_gram75_right.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210)) = box5674_14_gram77_run0 := by decide +kernel

private theorem box5674_14_gram77_run : box5674_14_gram75_right.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210) = box5674_14_gram77_run0 :=
  box5674_14_gram77_run0_eq

def box5674_14_gram77 : Tree 12 := .close 5 0x62b1b261b13021303210
private theorem box5674_14_gram77_checked : box5674_14_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram77_run (by decide +kernel)

def box5674_14_gram75 : Tree 12 := .split 74 0x21b6b396b1848174b062b932b291b961b031b430b13074b8b396b1848174b062b932b291b031b43074b8b396b1848174b162b062b932b291b031b43074b8b396b184b430b091b1848174b162b932b291b43074b8b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b1848174b062b932b291b43074b8b396b184b4308174b073716374b8b7967693 3 9 (-140041263931378) box5674_14_gram76 box5674_14_gram77
private theorem box5674_14_gram75_checked : box5674_14_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram75_run box5674_14_gram75_left_eq box5674_14_gram75_right_eq box5674_14_gram76_checked box5674_14_gram77_checked

private def box5674_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram74_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097b1848174409174b8b796719676939073))).map Grid.toRows)
private def box5674_14_gram78_run0 : Option (Grid 12) := box5674_14_gram78_run0Rows.map Grid.ofRows
private theorem box5674_14_gram78_run0_eq : (box5674_14_gram74_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097b1848174409174b8b796719676939073)) = box5674_14_gram78_run0 := by decide +kernel

private def box5674_14_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram78_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097))).map Grid.toRows)
private def box5674_14_gram78_run8 : Option (Grid 12) := box5674_14_gram78_run8Rows.map Grid.ofRows
private theorem box5674_14_gram78_run8_eq : (box5674_14_gram78_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097)) = box5674_14_gram78_run8 := by decide +kernel

private def box5674_14_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram78_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b1848174b031))).map Grid.toRows)
private def box5674_14_gram78_run16 : Option (Grid 12) := box5674_14_gram78_run16Rows.map Grid.ofRows
private theorem box5674_14_gram78_run16_eq : (box5674_14_gram78_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b1848174b031)) = box5674_14_gram78_run16 := by decide +kernel

private def box5674_14_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram78_run16.bind (run row5674Orientation.signs 1 0x62b1))).map Grid.toRows)
private def box5674_14_gram78_run24 : Option (Grid 12) := box5674_14_gram78_run24Rows.map Grid.ofRows
private theorem box5674_14_gram78_run24_eq : (box5674_14_gram78_run16.bind (run row5674Orientation.signs 1 0x62b1)) = box5674_14_gram78_run24 := by decide +kernel

private theorem box5674_14_gram78_run : box5674_14_gram74_right.bind (run row5674Orientation.signs 25 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097b1848174409174b8b796719676939073) = box5674_14_gram78_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097b1848174409174b8b796719676939073 box5674_14_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097 box5674_14_gram78_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x62b1b261b1302130321021b6b1848174b031 box5674_14_gram78_run16_eq (box5674_14_gram78_run24_eq)))

def box5674_14_gram78 : Tree 12 := .close 25 0x62b1b261b1302130321021b6b1848174b031b43074b8b184b062b291b031b4304097b1848174409174b8b796719676939073
private theorem box5674_14_gram78_checked : box5674_14_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram78_run (by decide +kernel)

def box5674_14_gram74 : Tree 12 := .split 3 0xb43043914091 7 9 (-85200568347397) box5674_14_gram75 box5674_14_gram78
private theorem box5674_14_gram74_checked : box5674_14_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram74_run box5674_14_gram74_left_eq box5674_14_gram74_right_eq box5674_14_gram75_checked box5674_14_gram78_checked

def box5674_14_gram72 : Tree 12 := .split 31 0xa295b1625062603295b03210b0625062b932603221303210b293b07321303210b796b396b93221303210a173716398702130a39732967693b29380939063 1 9 (45051599095779) box5674_14_gram73 box5674_14_gram74
private theorem box5674_14_gram72_checked : box5674_14_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram72_run box5674_14_gram72_left_eq box5674_14_gram72_right_eq box5674_14_gram73_checked box5674_14_gram74_checked

def box5674_14_gram68 : Tree 12 := .split 1 0x9073 3 9 (-149939572190111) box5674_14_gram69 box5674_14_gram72
theorem box5674_14_gram68_checked : box5674_14_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram68_run box5674_14_gram68_left_eq box5674_14_gram68_right_eq box5674_14_gram69_checked box5674_14_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
