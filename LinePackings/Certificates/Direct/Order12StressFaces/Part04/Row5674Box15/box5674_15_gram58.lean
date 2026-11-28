module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

/-! # Gram checks for row 5674 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram44_right.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_15_gram58_run0 : Option (Grid 12) := box5674_15_gram58_run0Rows.map Grid.ofRows
private theorem box5674_15_gram58_run0_eq : (box5674_15_gram44_right.bind (run row5674Orientation.signs 1 0x9073)) = box5674_15_gram58_run0 := by decide +kernel

private theorem box5674_15_gram58_run : box5674_15_gram44_right.bind (run row5674Orientation.signs 1 0x9073) = box5674_15_gram58_run0 :=
  box5674_15_gram58_run0_eq

private def box5674_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram58_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5674_15_gram58_left : Option (Grid 12) := box5674_15_gram58_leftRows.map Grid.ofRows
private theorem box5674_15_gram58_left_eq : splitChild? row5674Orientation.signs box5674_15_gram58_run0 0 0 3 9 (-150257105227325) false = box5674_15_gram58_left := by decide +kernel

private def box5674_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram58_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5674_15_gram58_right : Option (Grid 12) := box5674_15_gram58_rightRows.map Grid.ofRows
private theorem box5674_15_gram58_right_eq : splitChild? row5674Orientation.signs box5674_15_gram58_run0 0 0 3 9 (-150257105227325) true = box5674_15_gram58_right := by decide +kernel

private def box5674_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram58_left.bind (run row5674Orientation.signs 8 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b932326140312190a3977693b2939073906380434391))).map Grid.toRows)
private def box5674_15_gram59_run0 : Option (Grid 12) := box5674_15_gram59_run0Rows.map Grid.ofRows
private theorem box5674_15_gram59_run0_eq : (box5674_15_gram58_left.bind (run row5674Orientation.signs 8 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b932326140312190a3977693b2939073906380434391)) = box5674_15_gram59_run0 := by decide +kernel

private def box5674_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram59_run0.bind (run row5674Orientation.signs 8 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b93232614031))).map Grid.toRows)
private def box5674_15_gram59_run8 : Option (Grid 12) := box5674_15_gram59_run8Rows.map Grid.ofRows
private theorem box5674_15_gram59_run8_eq : (box5674_15_gram59_run0.bind (run row5674Orientation.signs 8 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b93232614031)) = box5674_15_gram59_run8 := by decide +kernel

private def box5674_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram59_run8.bind (run row5674Orientation.signs 8 0xb073b263b062b796b3968396b263b932b396b263b932b396))).map Grid.toRows)
private def box5674_15_gram59_run16 : Option (Grid 12) := box5674_15_gram59_run16Rows.map Grid.ofRows
private theorem box5674_15_gram59_run16_eq : (box5674_15_gram59_run8.bind (run row5674Orientation.signs 8 0xb073b263b062b796b3968396b263b932b396b263b932b396)) = box5674_15_gram59_run16 := by decide +kernel

private def box5674_15_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram59_run16.bind (run row5674Orientation.signs 4 0xb073b263b062b796))).map Grid.toRows)
private def box5674_15_gram59_run24 : Option (Grid 12) := box5674_15_gram59_run24Rows.map Grid.ofRows
private theorem box5674_15_gram59_run24_eq : (box5674_15_gram59_run16.bind (run row5674Orientation.signs 4 0xb073b263b062b796)) = box5674_15_gram59_run24 := by decide +kernel

private theorem box5674_15_gram59_run : box5674_15_gram58_left.bind (run row5674Orientation.signs 28 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b932326140312190a3977693b2939073906380434391) = box5674_15_gram59_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b932326140312190a3977693b2939073906380434391 box5674_15_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 12 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b93232614031 box5674_15_gram59_run8_eq (run_from_eq row5674Orientation.signs 8 4 0xb073b263b062b796b3968396b263b932b396b263b932b396 box5674_15_gram59_run16_eq (box5674_15_gram59_run24_eq)))

private def box5674_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram59_run24 0 0 1 9 (45618224386647) false).map Grid.toRows)
private def box5674_15_gram59_left : Option (Grid 12) := box5674_15_gram59_leftRows.map Grid.ofRows
private theorem box5674_15_gram59_left_eq : splitChild? row5674Orientation.signs box5674_15_gram59_run24 0 0 1 9 (45618224386647) false = box5674_15_gram59_left := by decide +kernel

private def box5674_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram59_run24 0 0 1 9 (45618224386647) true).map Grid.toRows)
private def box5674_15_gram59_right : Option (Grid 12) := box5674_15_gram59_rightRows.map Grid.ofRows
private theorem box5674_15_gram59_right_eq : splitChild? row5674Orientation.signs box5674_15_gram59_run24 0 0 1 9 (45618224386647) true = box5674_15_gram59_right := by decide +kernel

private def box5674_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram59_left.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b43032107196819480434391409192612190))).map Grid.toRows)
private def box5674_15_gram60_run0 : Option (Grid 12) := box5674_15_gram60_run0Rows.map Grid.ofRows
private theorem box5674_15_gram60_run0_eq : (box5674_15_gram59_left.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b43032107196819480434391409192612190)) = box5674_15_gram60_run0 := by decide +kernel

private def box5674_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run0.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b430))).map Grid.toRows)
private def box5674_15_gram60_run8 : Option (Grid 12) := box5674_15_gram60_run8Rows.map Grid.ofRows
private theorem box5674_15_gram60_run8_eq : (box5674_15_gram60_run0.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b430)) = box5674_15_gram60_run8 := by decide +kernel

private def box5674_15_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run8.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194))).map Grid.toRows)
private def box5674_15_gram60_run16 : Option (Grid 12) := box5674_15_gram60_run16Rows.map Grid.ofRows
private theorem box5674_15_gram60_run16_eq : (box5674_15_gram60_run8.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194)) = box5674_15_gram60_run16 := by decide +kernel

private def box5674_15_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run16.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162))).map Grid.toRows)
private def box5674_15_gram60_run24 : Option (Grid 12) := box5674_15_gram60_run24Rows.map Grid.ofRows
private theorem box5674_15_gram60_run24_eq : (box5674_15_gram60_run16.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162)) = box5674_15_gram60_run24 := by decide +kernel

private def box5674_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run24.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b091))).map Grid.toRows)
private def box5674_15_gram60_run32 : Option (Grid 12) := box5674_15_gram60_run32Rows.map Grid.ofRows
private theorem box5674_15_gram60_run32_eq : (box5674_15_gram60_run24.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b091)) = box5674_15_gram60_run32 := by decide +kernel

private def box5674_15_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run32.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b430))).map Grid.toRows)
private def box5674_15_gram60_run40 : Option (Grid 12) := box5674_15_gram60_run40Rows.map Grid.ofRows
private theorem box5674_15_gram60_run40_eq : (box5674_15_gram60_run32.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b430)) = box5674_15_gram60_run40 := by decide +kernel

private def box5674_15_gram60_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run40.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b184))).map Grid.toRows)
private def box5674_15_gram60_run48 : Option (Grid 12) := box5674_15_gram60_run48Rows.map Grid.ofRows
private theorem box5674_15_gram60_run48_eq : (box5674_15_gram60_run40.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b184)) = box5674_15_gram60_run48 := by decide +kernel

private def box5674_15_gram60_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run48.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b921))).map Grid.toRows)
private def box5674_15_gram60_run56 : Option (Grid 12) := box5674_15_gram60_run56Rows.map Grid.ofRows
private theorem box5674_15_gram60_run56_eq : (box5674_15_gram60_run48.bind (run row5674Orientation.signs 8 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b921)) = box5674_15_gram60_run56 := by decide +kernel

private def box5674_15_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram60_run56.bind (run row5674Orientation.signs 7 0x72a5a295759395b253b2b932a2b1))).map Grid.toRows)
private def box5674_15_gram60_run64 : Option (Grid 12) := box5674_15_gram60_run64Rows.map Grid.ofRows
private theorem box5674_15_gram60_run64_eq : (box5674_15_gram60_run56.bind (run row5674Orientation.signs 7 0x72a5a295759395b253b2b932a2b1)) = box5674_15_gram60_run64 := by decide +kernel

private theorem box5674_15_gram60_run : box5674_15_gram59_left.bind (run row5674Orientation.signs 71 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b43032107196819480434391409192612190) = box5674_15_gram60_run64 :=
  run_from_eq row5674Orientation.signs 8 63 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b43032107196819480434391409192612190 box5674_15_gram60_run0_eq (run_from_eq row5674Orientation.signs 8 55 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b430 box5674_15_gram60_run8_eq (run_from_eq row5674Orientation.signs 8 47 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194 box5674_15_gram60_run16_eq (run_from_eq row5674Orientation.signs 8 39 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162 box5674_15_gram60_run24_eq (run_from_eq row5674Orientation.signs 8 31 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b091 box5674_15_gram60_run32_eq (run_from_eq row5674Orientation.signs 8 23 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b430 box5674_15_gram60_run40_eq (run_from_eq row5674Orientation.signs 8 15 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b184 box5674_15_gram60_run48_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b921 box5674_15_gram60_run56_eq (box5674_15_gram60_run64_eq))))))))

def box5674_15_gram60 : Tree 12 := .close 71 0x72a5a295759395b253b2b932a2b192b1ba91a291b961b26132617231b92153b0b13021305320321021b6b396b1848174b062b2913261b031b9212190b43074b8b1848174b043b162b062b291b0919261b43074b8b796b396b184b073b162b062b932b291b4303210b796b3968194b184a173b062b932403121909870b43032107196819480434391409192612190
private theorem box5674_15_gram60_checked : box5674_15_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram60_run (by decide +kernel)

private def box5674_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram59_right.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184719361938143b062439140919031b430))).map Grid.toRows)
private def box5674_15_gram61_run0 : Option (Grid 12) := box5674_15_gram61_run0Rows.map Grid.ofRows
private theorem box5674_15_gram61_run0_eq : (box5674_15_gram59_right.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184719361938143b062439140919031b430)) = box5674_15_gram61_run0 := by decide +kernel

private def box5674_15_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram61_run0.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184))).map Grid.toRows)
private def box5674_15_gram61_run8 : Option (Grid 12) := box5674_15_gram61_run8Rows.map Grid.ofRows
private theorem box5674_15_gram61_run8_eq : (box5674_15_gram61_run0.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184)) = box5674_15_gram61_run8 := by decide +kernel

private def box5674_15_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram61_run8.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b43074b8b796b396b184b062))).map Grid.toRows)
private def box5674_15_gram61_run16 : Option (Grid 12) := box5674_15_gram61_run16Rows.map Grid.ofRows
private theorem box5674_15_gram61_run16_eq : (box5674_15_gram61_run8.bind (run row5674Orientation.signs 8 0x2163321021b6b1848174b291b43074b8b796b396b184b062)) = box5674_15_gram61_run16 := by decide +kernel

private def box5674_15_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram61_run16.bind (run row5674Orientation.signs 4 0x2163321021b6b184))).map Grid.toRows)
private def box5674_15_gram61_run24 : Option (Grid 12) := box5674_15_gram61_run24Rows.map Grid.ofRows
private theorem box5674_15_gram61_run24_eq : (box5674_15_gram61_run16.bind (run row5674Orientation.signs 4 0x2163321021b6b184)) = box5674_15_gram61_run24 := by decide +kernel

private theorem box5674_15_gram61_run : box5674_15_gram59_right.bind (run row5674Orientation.signs 28 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184719361938143b062439140919031b430) = box5674_15_gram61_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184719361938143b062439140919031b430 box5674_15_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184 box5674_15_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x2163321021b6b1848174b291b43074b8b796b396b184b062 box5674_15_gram61_run16_eq (box5674_15_gram61_run24_eq)))

def box5674_15_gram61 : Tree 12 := .close 28 0x2163321021b6b1848174b291b43074b8b796b396b184b062b932b291326140312190b4306097b184719361938143b062439140919031b430
private theorem box5674_15_gram61_checked : box5674_15_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram61_run (by decide +kernel)

def box5674_15_gram59 : Tree 12 := .split 28 0xb073b263b062b796b3968396b263b932b396b263b932b396b263b93298703210b396b932326140312190a3977693b2939073906380434391 1 9 (45618224386647) box5674_15_gram60 box5674_15_gram61
private theorem box5674_15_gram59_checked : box5674_15_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram59_run box5674_15_gram59_left_eq box5674_15_gram59_right_eq box5674_15_gram60_checked box5674_15_gram61_checked

private def box5674_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram58_right.bind (run row5674Orientation.signs 8 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130321098702130539632967693b2939063))).map Grid.toRows)
private def box5674_15_gram62_run0 : Option (Grid 12) := box5674_15_gram62_run0Rows.map Grid.ofRows
private theorem box5674_15_gram62_run0_eq : (box5674_15_gram58_right.bind (run row5674Orientation.signs 8 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130321098702130539632967693b2939063)) = box5674_15_gram62_run0 := by decide +kernel

private def box5674_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram62_run0.bind (run row5674Orientation.signs 8 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130))).map Grid.toRows)
private def box5674_15_gram62_run8 : Option (Grid 12) := box5674_15_gram62_run8Rows.map Grid.ofRows
private theorem box5674_15_gram62_run8_eq : (box5674_15_gram62_run0.bind (run row5674Orientation.signs 8 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130)) = box5674_15_gram62_run8 := by decide +kernel

private def box5674_15_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram62_run8.bind (run row5674Orientation.signs 6 0xb162b0625062b932b396b293))).map Grid.toRows)
private def box5674_15_gram62_run16 : Option (Grid 12) := box5674_15_gram62_run16Rows.map Grid.ofRows
private theorem box5674_15_gram62_run16_eq : (box5674_15_gram62_run8.bind (run row5674Orientation.signs 6 0xb162b0625062b932b396b293)) = box5674_15_gram62_run16 := by decide +kernel

private theorem box5674_15_gram62_run : box5674_15_gram58_right.bind (run row5674Orientation.signs 22 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130321098702130539632967693b2939063) = box5674_15_gram62_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130321098702130539632967693b2939063 box5674_15_gram62_run0_eq (run_from_eq row5674Orientation.signs 8 6 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130 box5674_15_gram62_run8_eq (box5674_15_gram62_run16_eq))

private def box5674_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram62_run16 0 0 1 9 (45618224386647) false).map Grid.toRows)
private def box5674_15_gram62_left : Option (Grid 12) := box5674_15_gram62_leftRows.map Grid.ofRows
private theorem box5674_15_gram62_left_eq : splitChild? row5674Orientation.signs box5674_15_gram62_run16 0 0 1 9 (45618224386647) false = box5674_15_gram62_left := by decide +kernel

private def box5674_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram62_run16 0 0 1 9 (45618224386647) true).map Grid.toRows)
private def box5674_15_gram62_right : Option (Grid 12) := box5674_15_gram62_rightRows.map Grid.ofRows
private theorem box5674_15_gram62_right_eq : splitChild? row5674Orientation.signs box5674_15_gram62_run16 0 0 1 9 (45618224386647) true = box5674_15_gram62_right := by decide +kernel

private def box5674_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram62_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031b4302130329671968194439140919261))).map Grid.toRows)
private def box5674_15_gram63_run0 : Option (Grid 12) := box5674_15_gram63_run0Rows.map Grid.ofRows
private theorem box5674_15_gram63_run0_eq : (box5674_15_gram62_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031b4302130329671968194439140919261)) = box5674_15_gram63_run0 := by decide +kernel

private def box5674_15_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031))).map Grid.toRows)
private def box5674_15_gram63_run8 : Option (Grid 12) := box5674_15_gram63_run8Rows.map Grid.ofRows
private theorem box5674_15_gram63_run8_eq : (box5674_15_gram63_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031)) = box5674_15_gram63_run8 := by decide +kernel

private def box5674_15_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b091))).map Grid.toRows)
private def box5674_15_gram63_run16 : Option (Grid 12) := box5674_15_gram63_run16Rows.map Grid.ofRows
private theorem box5674_15_gram63_run16_eq : (box5674_15_gram63_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b091)) = box5674_15_gram63_run16 := by decide +kernel

private def box5674_15_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8))).map Grid.toRows)
private def box5674_15_gram63_run24 : Option (Grid 12) := box5674_15_gram63_run24Rows.map Grid.ofRows
private theorem box5674_15_gram63_run24_eq : (box5674_15_gram63_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8)) = box5674_15_gram63_run24 := by decide +kernel

private def box5674_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062))).map Grid.toRows)
private def box5674_15_gram63_run32 : Option (Grid 12) := box5674_15_gram63_run32Rows.map Grid.ofRows
private theorem box5674_15_gram63_run32_eq : (box5674_15_gram63_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062)) = box5674_15_gram63_run32 := by decide +kernel

private def box5674_15_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b430))).map Grid.toRows)
private def box5674_15_gram63_run40 : Option (Grid 12) := box5674_15_gram63_run40Rows.map Grid.ofRows
private theorem box5674_15_gram63_run40_eq : (box5674_15_gram63_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b430)) = box5674_15_gram63_run40 := by decide +kernel

private def box5674_15_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b43021303210))).map Grid.toRows)
private def box5674_15_gram63_run48 : Option (Grid 12) := box5674_15_gram63_run48Rows.map Grid.ofRows
private theorem box5674_15_gram63_run48_eq : (box5674_15_gram63_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b1848174b062b961b261b231b921b43021303210)) = box5674_15_gram63_run48 := by decide +kernel

private def box5674_15_gram63_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram63_run48.bind (run row5674Orientation.signs 5 0x30b1b031b396b1848174))).map Grid.toRows)
private def box5674_15_gram63_run56 : Option (Grid 12) := box5674_15_gram63_run56Rows.map Grid.ofRows
private theorem box5674_15_gram63_run56_eq : (box5674_15_gram63_run48.bind (run row5674Orientation.signs 5 0x30b1b031b396b1848174)) = box5674_15_gram63_run56 := by decide +kernel

private theorem box5674_15_gram63_run : box5674_15_gram62_left.bind (run row5674Orientation.signs 61 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031b4302130329671968194439140919261) = box5674_15_gram63_run56 :=
  run_from_eq row5674Orientation.signs 8 53 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031b4302130329671968194439140919261 box5674_15_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 45 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031 box5674_15_gram63_run8_eq (run_from_eq row5674Orientation.signs 8 37 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b091 box5674_15_gram63_run16_eq (run_from_eq row5674Orientation.signs 8 29 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8 box5674_15_gram63_run24_eq (run_from_eq row5674Orientation.signs 8 21 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062 box5674_15_gram63_run32_eq (run_from_eq row5674Orientation.signs 8 13 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b430 box5674_15_gram63_run40_eq (run_from_eq row5674Orientation.signs 8 5 0x30b1b031b396b1848174b062b961b261b231b921b43021303210 box5674_15_gram63_run48_eq (box5674_15_gram63_run56_eq)))))))

def box5674_15_gram63 : Tree 12 := .close 61 0x30b1b031b396b1848174b062b961b261b231b921b4302130321074b8b1848174b162b062b291b031b4302130321074b8b3963296b1848174b062b932b2919261b031b4302130321074b8b3963296b1848174b162b062b932b0919261b4302130321074b8b184b2934031b4302130329671968194439140919261
private theorem box5674_15_gram63_checked : box5674_15_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram63_run (by decide +kernel)

private def box5674_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram62_right.bind (run row5674Orientation.signs 3 0xb43043914091))).map Grid.toRows)
private def box5674_15_gram64_run0 : Option (Grid 12) := box5674_15_gram64_run0Rows.map Grid.ofRows
private theorem box5674_15_gram64_run0_eq : (box5674_15_gram62_right.bind (run row5674Orientation.signs 3 0xb43043914091)) = box5674_15_gram64_run0 := by decide +kernel

private theorem box5674_15_gram64_run : box5674_15_gram62_right.bind (run row5674Orientation.signs 3 0xb43043914091) = box5674_15_gram64_run0 :=
  box5674_15_gram64_run0_eq

private def box5674_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram64_run0 0 0 7 9 (-86070898733552) false).map Grid.toRows)
private def box5674_15_gram64_left : Option (Grid 12) := box5674_15_gram64_leftRows.map Grid.ofRows
private theorem box5674_15_gram64_left_eq : splitChild? row5674Orientation.signs box5674_15_gram64_run0 0 0 7 9 (-86070898733552) false = box5674_15_gram64_left := by decide +kernel

private def box5674_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram64_run0 0 0 7 9 (-86070898733552) true).map Grid.toRows)
private def box5674_15_gram64_right : Option (Grid 12) := box5674_15_gram64_rightRows.map Grid.ofRows
private theorem box5674_15_gram64_right_eq : splitChild? row5674Orientation.signs box5674_15_gram64_run0 0 0 7 9 (-86070898733552) true = box5674_15_gram64_right := by decide +kernel

private theorem box5674_15_gram65_run : box5674_15_gram64_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram64_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram64_left

private def box5674_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram64_left 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5674_15_gram65_left : Option (Grid 12) := box5674_15_gram65_leftRows.map Grid.ofRows
private theorem box5674_15_gram65_left_eq : splitChild? row5674Orientation.signs box5674_15_gram64_left 0 0 3 9 (-140350146490306) false = box5674_15_gram65_left := by decide +kernel

private def box5674_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram64_left 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5674_15_gram65_right : Option (Grid 12) := box5674_15_gram65_rightRows.map Grid.ofRows
private theorem box5674_15_gram65_right_eq : splitChild? row5674Orientation.signs box5674_15_gram64_left 0 0 3 9 (-140350146490306) true = box5674_15_gram65_right := by decide +kernel

private def box5674_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram65_left.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397b796b3967693b2936093907390634391))).map Grid.toRows)
private def box5674_15_gram66_run0 : Option (Grid 12) := box5674_15_gram66_run0Rows.map Grid.ofRows
private theorem box5674_15_gram66_run0_eq : (box5674_15_gram65_left.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397b796b3967693b2936093907390634391)) = box5674_15_gram66_run0 := by decide +kernel

private def box5674_15_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run0.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397))).map Grid.toRows)
private def box5674_15_gram66_run8 : Option (Grid 12) := box5674_15_gram66_run8Rows.map Grid.ofRows
private theorem box5674_15_gram66_run8_eq : (box5674_15_gram66_run0.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397)) = box5674_15_gram66_run8 := by decide +kernel

private def box5674_15_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run8.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932))).map Grid.toRows)
private def box5674_15_gram66_run16 : Option (Grid 12) := box5674_15_gram66_run16Rows.map Grid.ofRows
private theorem box5674_15_gram66_run16_eq : (box5674_15_gram66_run8.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932)) = box5674_15_gram66_run16 := by decide +kernel

private def box5674_15_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run16.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3))).map Grid.toRows)
private def box5674_15_gram66_run24 : Option (Grid 12) := box5674_15_gram66_run24Rows.map Grid.ofRows
private theorem box5674_15_gram66_run24_eq : (box5674_15_gram66_run16.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3)) = box5674_15_gram66_run24 := by decide +kernel

private def box5674_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run24.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590))).map Grid.toRows)
private def box5674_15_gram66_run32 : Option (Grid 12) := box5674_15_gram66_run32Rows.map Grid.ofRows
private theorem box5674_15_gram66_run32_eq : (box5674_15_gram66_run24.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590)) = box5674_15_gram66_run32 := by decide +kernel

private def box5674_15_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run32.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a0213053203210))).map Grid.toRows)
private def box5674_15_gram66_run40 : Option (Grid 12) := box5674_15_gram66_run40Rows.map Grid.ofRows
private theorem box5674_15_gram66_run40_eq : (box5674_15_gram66_run32.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a0213053203210)) = box5674_15_gram66_run40 := by decide +kernel

private def box5674_15_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run40.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1))).map Grid.toRows)
private def box5674_15_gram66_run48 : Option (Grid 12) := box5674_15_gram66_run48Rows.map Grid.ofRows
private theorem box5674_15_gram66_run48_eq : (box5674_15_gram66_run40.bind (run row5674Orientation.signs 8 0x907595a375a3759353b250b250a2b06295b1a2b1)) = box5674_15_gram66_run48 := by decide +kernel

private def box5674_15_gram66_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram66_run48.bind (run row5674Orientation.signs 2 0x907595a3))).map Grid.toRows)
private def box5674_15_gram66_run56 : Option (Grid 12) := box5674_15_gram66_run56Rows.map Grid.ofRows
private theorem box5674_15_gram66_run56_eq : (box5674_15_gram66_run48.bind (run row5674Orientation.signs 2 0x907595a3)) = box5674_15_gram66_run56 := by decide +kernel

private theorem box5674_15_gram66_run : box5674_15_gram65_left.bind (run row5674Orientation.signs 58 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397b796b3967693b2936093907390634391) = box5674_15_gram66_run56 :=
  run_from_eq row5674Orientation.signs 8 50 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397b796b3967693b2936093907390634391 box5674_15_gram66_run0_eq (run_from_eq row5674Orientation.signs 8 42 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397 box5674_15_gram66_run8_eq (run_from_eq row5674Orientation.signs 8 34 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932 box5674_15_gram66_run16_eq (run_from_eq row5674Orientation.signs 8 26 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3 box5674_15_gram66_run24_eq (run_from_eq row5674Orientation.signs 8 18 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590 box5674_15_gram66_run32_eq (run_from_eq row5674Orientation.signs 8 10 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a0213053203210 box5674_15_gram66_run40_eq (run_from_eq row5674Orientation.signs 8 2 0x907595a375a3759353b250b250a2b06295b1a2b1 box5674_15_gram66_run48_eq (box5674_15_gram66_run56_eq)))))))

def box5674_15_gram66 : Tree 12 := .close 58 0x907595a375a3759353b250b250a2b06295b1a2b1ba91b261b031b92151a021305320321053a721b6a295b1848174b291a2617590b43051a974b8b396b184817440b3b9a3a173b0737163a063b162b0625062b932409195b02190b43074b865a7a697a397b796b3967693b2936093907390634391
private theorem box5674_15_gram66_checked : box5674_15_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram66_run (by decide +kernel)

private def box5674_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram65_right.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397b796b39632967693b29372939063b932))).map Grid.toRows)
private def box5674_15_gram67_run0 : Option (Grid 12) := box5674_15_gram67_run0Rows.map Grid.ofRows
private theorem box5674_15_gram67_run0_eq : (box5674_15_gram65_right.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397b796b39632967693b29372939063b932)) = box5674_15_gram67_run0 := by decide +kernel

private def box5674_15_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram67_run0.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397))).map Grid.toRows)
private def box5674_15_gram67_run8 : Option (Grid 12) := box5674_15_gram67_run8Rows.map Grid.ofRows
private theorem box5674_15_gram67_run8_eq : (box5674_15_gram67_run0.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397)) = box5674_15_gram67_run8 := by decide +kernel

private def box5674_15_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram67_run8.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162))).map Grid.toRows)
private def box5674_15_gram67_run16 : Option (Grid 12) := box5674_15_gram67_run16Rows.map Grid.ofRows
private theorem box5674_15_gram67_run16_eq : (box5674_15_gram67_run8.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162)) = box5674_15_gram67_run16 := by decide +kernel

private def box5674_15_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram67_run16.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b8))).map Grid.toRows)
private def box5674_15_gram67_run24 : Option (Grid 12) := box5674_15_gram67_run24Rows.map Grid.ofRows
private theorem box5674_15_gram67_run24_eq : (box5674_15_gram67_run16.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b8)) = box5674_15_gram67_run24 := by decide +kernel

private def box5674_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram67_run24.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3))).map Grid.toRows)
private def box5674_15_gram67_run32 : Option (Grid 12) := box5674_15_gram67_run32Rows.map Grid.ofRows
private theorem box5674_15_gram67_run32_eq : (box5674_15_gram67_run24.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3)) = box5674_15_gram67_run32 := by decide +kernel

private def box5674_15_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram67_run32.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297))).map Grid.toRows)
private def box5674_15_gram67_run40 : Option (Grid 12) := box5674_15_gram67_run40Rows.map Grid.ofRows
private theorem box5674_15_gram67_run40_eq : (box5674_15_gram67_run32.bind (run row5674Orientation.signs 8 0x72a57593729353b2b261b231213053203210a297)) = box5674_15_gram67_run40 := by decide +kernel

private def box5674_15_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram67_run40.bind (run row5674Orientation.signs 2 0x72a57593))).map Grid.toRows)
private def box5674_15_gram67_run48 : Option (Grid 12) := box5674_15_gram67_run48Rows.map Grid.ofRows
private theorem box5674_15_gram67_run48_eq : (box5674_15_gram67_run40.bind (run row5674Orientation.signs 2 0x72a57593)) = box5674_15_gram67_run48 := by decide +kernel

private theorem box5674_15_gram67_run : box5674_15_gram65_right.bind (run row5674Orientation.signs 50 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397b796b39632967693b29372939063b932) = box5674_15_gram67_run48 :=
  run_from_eq row5674Orientation.signs 8 42 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397b796b39632967693b29372939063b932 box5674_15_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 34 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397 box5674_15_gram67_run8_eq (run_from_eq row5674Orientation.signs 8 26 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162 box5674_15_gram67_run16_eq (run_from_eq row5674Orientation.signs 8 18 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b8 box5674_15_gram67_run24_eq (run_from_eq row5674Orientation.signs 8 10 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3 box5674_15_gram67_run32_eq (run_from_eq row5674Orientation.signs 8 2 0x72a57593729353b2b261b231213053203210a297 box5674_15_gram67_run40_eq (box5674_15_gram67_run48_eq))))))

def box5674_15_gram67 : Tree 12 := .close 50 0x72a57593729353b2b261b231213053203210a297329792b6b39672a5a295b1848174b9a3a293b9327590b4302130321095ba74b892b6b796b396b9a3ba93b0737163b162b0625062b93260324091b4302130a397b796b39632967693b29372939063b932
private theorem box5674_15_gram67_checked : box5674_15_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram67_run (by decide +kernel)

def box5674_15_gram65 : Tree 12 := .split 0 0x0 3 9 (-140350146490306) box5674_15_gram66 box5674_15_gram67
private theorem box5674_15_gram65_checked : box5674_15_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram65_run box5674_15_gram65_left_eq box5674_15_gram65_right_eq box5674_15_gram66_checked box5674_15_gram67_checked

private def box5674_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram64_right.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073409195b074b8a397b796719676939073))).map Grid.toRows)
private def box5674_15_gram68_run0 : Option (Grid 12) := box5674_15_gram68_run0Rows.map Grid.ofRows
private theorem box5674_15_gram68_run0_eq : (box5674_15_gram64_right.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073409195b074b8a397b796719676939073)) = box5674_15_gram68_run0 := by decide +kernel

private def box5674_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram68_run0.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073))).map Grid.toRows)
private def box5674_15_gram68_run8 : Option (Grid 12) := box5674_15_gram68_run8Rows.map Grid.ofRows
private theorem box5674_15_gram68_run8_eq : (box5674_15_gram68_run0.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073)) = box5674_15_gram68_run8 := by decide +kernel

private def box5674_15_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram68_run8.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291))).map Grid.toRows)
private def box5674_15_gram68_run16 : Option (Grid 12) := box5674_15_gram68_run16Rows.map Grid.ofRows
private theorem box5674_15_gram68_run16_eq : (box5674_15_gram68_run8.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291)) = box5674_15_gram68_run16 := by decide +kernel

private def box5674_15_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram68_run16.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b184))).map Grid.toRows)
private def box5674_15_gram68_run24 : Option (Grid 12) := box5674_15_gram68_run24Rows.map Grid.ofRows
private theorem box5674_15_gram68_run24_eq : (box5674_15_gram68_run16.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b184)) = box5674_15_gram68_run24 := by decide +kernel

private def box5674_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram68_run24.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961))).map Grid.toRows)
private def box5674_15_gram68_run32 : Option (Grid 12) := box5674_15_gram68_run32Rows.map Grid.ofRows
private theorem box5674_15_gram68_run32_eq : (box5674_15_gram68_run24.bind (run row5674Orientation.signs 8 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961)) = box5674_15_gram68_run32 := by decide +kernel

private def box5674_15_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram68_run32.bind (run row5674Orientation.signs 4 0x72a5a29575937293))).map Grid.toRows)
private def box5674_15_gram68_run40 : Option (Grid 12) := box5674_15_gram68_run40Rows.map Grid.ofRows
private theorem box5674_15_gram68_run40_eq : (box5674_15_gram68_run32.bind (run row5674Orientation.signs 4 0x72a5a29575937293)) = box5674_15_gram68_run40 := by decide +kernel

private theorem box5674_15_gram68_run : box5674_15_gram64_right.bind (run row5674Orientation.signs 44 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073409195b074b8a397b796719676939073) = box5674_15_gram68_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073409195b074b8a397b796719676939073 box5674_15_gram68_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073 box5674_15_gram68_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291 box5674_15_gram68_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b184 box5674_15_gram68_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961 box5674_15_gram68_run32_eq (box5674_15_gram68_run40_eq)))))

def box5674_15_gram68 : Tree 12 := .close 44 0x72a5a2957593729395b253b2b932a2b192b1ba91a291b961b261b231b92121305320321021b6b1848174b43074b8b043b162b062b2a1a291b031b430a295b1848174ba93a173b073409195b074b8a397b796719676939073
private theorem box5674_15_gram68_checked : box5674_15_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram68_run (by decide +kernel)

def box5674_15_gram64 : Tree 12 := .split 3 0xb43043914091 7 9 (-86070898733552) box5674_15_gram65 box5674_15_gram68
private theorem box5674_15_gram64_checked : box5674_15_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram64_run box5674_15_gram64_left_eq box5674_15_gram64_right_eq box5674_15_gram65_checked box5674_15_gram68_checked

def box5674_15_gram62 : Tree 12 := .split 22 0xb162b0625062b932b396b293b9326032b07321303210b796b9322130321098702130539632967693b2939063 1 9 (45618224386647) box5674_15_gram63 box5674_15_gram64
private theorem box5674_15_gram62_checked : box5674_15_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram62_run box5674_15_gram62_left_eq box5674_15_gram62_right_eq box5674_15_gram63_checked box5674_15_gram64_checked

def box5674_15_gram58 : Tree 12 := .split 1 0x9073 3 9 (-150257105227325) box5674_15_gram59 box5674_15_gram62
theorem box5674_15_gram58_checked : box5674_15_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram58_run box5674_15_gram58_left_eq box5674_15_gram58_right_eq box5674_15_gram59_checked box5674_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
