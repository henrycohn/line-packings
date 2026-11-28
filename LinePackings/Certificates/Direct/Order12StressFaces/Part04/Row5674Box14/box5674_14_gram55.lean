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
private theorem box5674_14_gram55_run : box5674_14_gram54_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram54_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram54_left

private def box5674_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram54_left 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram55_left : Option (Grid 12) := box5674_14_gram55_leftRows.map Grid.ofRows
private theorem box5674_14_gram55_left_eq : splitChild? row5674Orientation.signs box5674_14_gram54_left 0 0 3 9 (-149939572190111) false = box5674_14_gram55_left := by decide +kernel

private def box5674_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram54_left 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram55_right : Option (Grid 12) := box5674_14_gram55_rightRows.map Grid.ofRows
private theorem box5674_14_gram55_right_eq : splitChild? row5674Orientation.signs box5674_14_gram54_left 0 0 3 9 (-149939572190111) true = box5674_14_gram55_right := by decide +kernel

private def box5674_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram55_left.bind (run row5674Orientation.signs 8 0xb796b396b263b9323210b396a063b9323261403121909870a697a39783967693b2939073906380434391))).map Grid.toRows)
private def box5674_14_gram56_run0 : Option (Grid 12) := box5674_14_gram56_run0Rows.map Grid.ofRows
private theorem box5674_14_gram56_run0_eq : (box5674_14_gram55_left.bind (run row5674Orientation.signs 8 0xb796b396b263b9323210b396a063b9323261403121909870a697a39783967693b2939073906380434391)) = box5674_14_gram56_run0 := by decide +kernel

private def box5674_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram56_run0.bind (run row5674Orientation.signs 8 0xb796b396b263b9323210b396a063b9323261403121909870a697))).map Grid.toRows)
private def box5674_14_gram56_run8 : Option (Grid 12) := box5674_14_gram56_run8Rows.map Grid.ofRows
private theorem box5674_14_gram56_run8_eq : (box5674_14_gram56_run0.bind (run row5674Orientation.signs 8 0xb796b396b263b9323210b396a063b9323261403121909870a697)) = box5674_14_gram56_run8 := by decide +kernel

private def box5674_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram56_run8.bind (run row5674Orientation.signs 5 0xb796b396b263b9323210))).map Grid.toRows)
private def box5674_14_gram56_run16 : Option (Grid 12) := box5674_14_gram56_run16Rows.map Grid.ofRows
private theorem box5674_14_gram56_run16_eq : (box5674_14_gram56_run8.bind (run row5674Orientation.signs 5 0xb796b396b263b9323210)) = box5674_14_gram56_run16 := by decide +kernel

private theorem box5674_14_gram56_run : box5674_14_gram55_left.bind (run row5674Orientation.signs 21 0xb796b396b263b9323210b396a063b9323261403121909870a697a39783967693b2939073906380434391) = box5674_14_gram56_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xb796b396b263b9323210b396a063b9323261403121909870a697a39783967693b2939073906380434391 box5674_14_gram56_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xb796b396b263b9323210b396a063b9323261403121909870a697 box5674_14_gram56_run8_eq (box5674_14_gram56_run16_eq))

private def box5674_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram56_run16 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5674_14_gram56_left : Option (Grid 12) := box5674_14_gram56_leftRows.map Grid.ofRows
private theorem box5674_14_gram56_left_eq : splitChild? row5674Orientation.signs box5674_14_gram56_run16 0 0 1 9 (45051599095779) false = box5674_14_gram56_left := by decide +kernel

private def box5674_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram56_run16 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5674_14_gram56_right : Option (Grid 12) := box5674_14_gram56_rightRows.map Grid.ofRows
private theorem box5674_14_gram56_right_eq : splitChild? row5674Orientation.signs box5674_14_gram56_run16 0 0 1 9 (45051599095779) true = box5674_14_gram56_right := by decide +kernel

private def box5674_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram56_left.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b2638043b062b93243914091926132612190))).map Grid.toRows)
private def box5674_14_gram57_run0 : Option (Grid 12) := box5674_14_gram57_run0Rows.map Grid.ofRows
private theorem box5674_14_gram57_run0_eq : (box5674_14_gram56_left.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b2638043b062b93243914091926132612190)) = box5674_14_gram57_run0 := by decide +kernel

private def box5674_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run0.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b263))).map Grid.toRows)
private def box5674_14_gram57_run8 : Option (Grid 12) := box5674_14_gram57_run8Rows.map Grid.ofRows
private theorem box5674_14_gram57_run8_eq : (box5674_14_gram57_run0.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b263)) = box5674_14_gram57_run8 := by decide +kernel

private def box5674_14_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run8.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b93292613261804140312190))).map Grid.toRows)
private def box5674_14_gram57_run16 : Option (Grid 12) := box5674_14_gram57_run16Rows.map Grid.ofRows
private theorem box5674_14_gram57_run16_eq : (box5674_14_gram57_run8.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b93292613261804140312190)) = box5674_14_gram57_run16 := by decide +kernel

private def box5674_14_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run16.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184))).map Grid.toRows)
private def box5674_14_gram57_run24 : Option (Grid 12) := box5674_14_gram57_run24Rows.map Grid.ofRows
private theorem box5674_14_gram57_run24_eq : (box5674_14_gram57_run16.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184)) = box5674_14_gram57_run24 := by decide +kernel

private def box5674_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run24.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932))).map Grid.toRows)
private def box5674_14_gram57_run32 : Option (Grid 12) := box5674_14_gram57_run32Rows.map Grid.ofRows
private theorem box5674_14_gram57_run32_eq : (box5674_14_gram57_run24.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932)) = box5674_14_gram57_run32 := by decide +kernel

private def box5674_14_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run32.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032))).map Grid.toRows)
private def box5674_14_gram57_run40 : Option (Grid 12) := box5674_14_gram57_run40Rows.map Grid.ofRows
private theorem box5674_14_gram57_run40_eq : (box5674_14_gram57_run32.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032)) = box5674_14_gram57_run40 := by decide +kernel

private def box5674_14_gram57_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run40.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184))).map Grid.toRows)
private def box5674_14_gram57_run48 : Option (Grid 12) := box5674_14_gram57_run48Rows.map Grid.ofRows
private theorem box5674_14_gram57_run48_eq : (box5674_14_gram57_run40.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b031b921b430b184)) = box5674_14_gram57_run48 := by decide +kernel

private def box5674_14_gram57_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram57_run48.bind (run row5674Orientation.signs 3 0x30b1b396b184))).map Grid.toRows)
private def box5674_14_gram57_run56 : Option (Grid 12) := box5674_14_gram57_run56Rows.map Grid.ofRows
private theorem box5674_14_gram57_run56_eq : (box5674_14_gram57_run48.bind (run row5674Orientation.signs 3 0x30b1b396b184)) = box5674_14_gram57_run56 := by decide +kernel

private theorem box5674_14_gram57_run : box5674_14_gram56_left.bind (run row5674Orientation.signs 59 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b2638043b062b93243914091926132612190) = box5674_14_gram57_run56 :=
  run_from_eq row5674Orientation.signs 8 51 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b2638043b062b93243914091926132612190 box5674_14_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 43 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b263 box5674_14_gram57_run8_eq (run_from_eq row5674Orientation.signs 8 35 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b93292613261804140312190 box5674_14_gram57_run16_eq (run_from_eq row5674Orientation.signs 8 27 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184 box5674_14_gram57_run24_eq (run_from_eq row5674Orientation.signs 8 19 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932 box5674_14_gram57_run32_eq (run_from_eq row5674Orientation.signs 8 11 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032 box5674_14_gram57_run40_eq (run_from_eq row5674Orientation.signs 8 3 0x30b1b396b184b162b062b291b961b031b921b430b184 box5674_14_gram57_run48_eq (box5674_14_gram57_run56_eq)))))))

def box5674_14_gram57 : Tree 12 := .close 59 0x30b1b396b184b162b062b291b961b031b921b430b184b031b430b396b184b162b062b9326032b291b4303210b3968194b184b062b932b29121909870b4303210b3968194b184b073b062b932926132618041403121909870b4303210b796b3968194b073b2638043b062b93243914091926132612190
private theorem box5674_14_gram57_checked : box5674_14_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram57_run (by decide +kernel)

private def box5674_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram56_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190a0976093b26381438043439140919031))).map Grid.toRows)
private def box5674_14_gram58_run0 : Option (Grid 12) := box5674_14_gram58_run0Rows.map Grid.ofRows
private theorem box5674_14_gram58_run0_eq : (box5674_14_gram56_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190a0976093b26381438043439140919031)) = box5674_14_gram58_run0 := by decide +kernel

private def box5674_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190))).map Grid.toRows)
private def box5674_14_gram58_run8 : Option (Grid 12) := box5674_14_gram58_run8Rows.map Grid.ofRows
private theorem box5674_14_gram58_run8_eq : (box5674_14_gram58_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190)) = box5674_14_gram58_run8 := by decide +kernel

private def box5674_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6))).map Grid.toRows)
private def box5674_14_gram58_run16 : Option (Grid 12) := box5674_14_gram58_run16Rows.map Grid.ofRows
private theorem box5674_14_gram58_run16_eq : (box5674_14_gram58_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6)) = box5674_14_gram58_run16 := by decide +kernel

private def box5674_14_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b396))).map Grid.toRows)
private def box5674_14_gram58_run24 : Option (Grid 12) := box5674_14_gram58_run24Rows.map Grid.ofRows
private theorem box5674_14_gram58_run24_eq : (box5674_14_gram58_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b396)) = box5674_14_gram58_run24 := by decide +kernel

private def box5674_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291))).map Grid.toRows)
private def box5674_14_gram58_run32 : Option (Grid 12) := box5674_14_gram58_run32Rows.map Grid.ofRows
private theorem box5674_14_gram58_run32_eq : (box5674_14_gram58_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291)) = box5674_14_gram58_run32 := by decide +kernel

private def box5674_14_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062))).map Grid.toRows)
private def box5674_14_gram58_run40 : Option (Grid 12) := box5674_14_gram58_run40Rows.map Grid.ofRows
private theorem box5674_14_gram58_run40_eq : (box5674_14_gram58_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062)) = box5674_14_gram58_run40 := by decide +kernel

private def box5674_14_gram58_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430))).map Grid.toRows)
private def box5674_14_gram58_run48 : Option (Grid 12) := box5674_14_gram58_run48Rows.map Grid.ofRows
private theorem box5674_14_gram58_run48_eq : (box5674_14_gram58_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430)) = box5674_14_gram58_run48 := by decide +kernel

private def box5674_14_gram58_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590))).map Grid.toRows)
private def box5674_14_gram58_run56 : Option (Grid 12) := box5674_14_gram58_run56Rows.map Grid.ofRows
private theorem box5674_14_gram58_run56_eq : (box5674_14_gram58_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590)) = box5674_14_gram58_run56 := by decide +kernel

private def box5674_14_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b261))).map Grid.toRows)
private def box5674_14_gram58_run64 : Option (Grid 12) := box5674_14_gram58_run64Rows.map Grid.ofRows
private theorem box5674_14_gram58_run64_eq : (box5674_14_gram58_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba937593729353b2b932b261)) = box5674_14_gram58_run64 := by decide +kernel

private def box5674_14_gram58_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram58_run64.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_14_gram58_run72 : Option (Grid 12) := box5674_14_gram58_run72Rows.map Grid.ofRows
private theorem box5674_14_gram58_run72_eq : (box5674_14_gram58_run64.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_14_gram58_run72 := by decide +kernel

private theorem box5674_14_gram58_run : box5674_14_gram56_right.bind (run row5674Orientation.signs 73 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190a0976093b26381438043439140919031) = box5674_14_gram58_run72 :=
  run_from_eq row5674Orientation.signs 8 65 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190a0976093b26381438043439140919031 box5674_14_gram58_run0_eq (run_from_eq row5674Orientation.signs 8 57 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190 box5674_14_gram58_run8_eq (run_from_eq row5674Orientation.signs 8 49 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6 box5674_14_gram58_run16_eq (run_from_eq row5674Orientation.signs 8 41 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b396 box5674_14_gram58_run24_eq (run_from_eq row5674Orientation.signs 8 33 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291 box5674_14_gram58_run32_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062 box5674_14_gram58_run40_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430 box5674_14_gram58_run48_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590 box5674_14_gram58_run56_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a2b3ba937593729353b2b932b261 box5674_14_gram58_run64_eq (box5674_14_gram58_run72_eq)))))))))

def box5674_14_gram58 : Tree 12 := .close 73 0x72a5a295a2b3ba937593729353b2b932b2615320321053a721b6b1848143b2917590b430b13083b4b184b06295b0b290b430b043b062b291b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b184b062b932b291b430b3968194b184b062b9329870b4303210b0a6b243b062506242913261804142902190a0976093b26381438043439140919031
private theorem box5674_14_gram58_checked : box5674_14_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram58_run (by decide +kernel)

def box5674_14_gram56 : Tree 12 := .split 21 0xb796b396b263b9323210b396a063b9323261403121909870a697a39783967693b2939073906380434391 1 9 (45051599095779) box5674_14_gram57 box5674_14_gram58
private theorem box5674_14_gram56_checked : box5674_14_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram56_run box5674_14_gram56_left_eq box5674_14_gram56_right_eq box5674_14_gram57_checked box5674_14_gram58_checked

private def box5674_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram55_right.bind (run row5674Orientation.signs 8 0x3210b062b93260329870213053203210b293906350626032213032102130329680939063))).map Grid.toRows)
private def box5674_14_gram59_run0 : Option (Grid 12) := box5674_14_gram59_run0Rows.map Grid.ofRows
private theorem box5674_14_gram59_run0_eq : (box5674_14_gram55_right.bind (run row5674Orientation.signs 8 0x3210b062b93260329870213053203210b293906350626032213032102130329680939063)) = box5674_14_gram59_run0 := by decide +kernel

private def box5674_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram59_run0.bind (run row5674Orientation.signs 8 0x3210b062b93260329870213053203210b2939063))).map Grid.toRows)
private def box5674_14_gram59_run8 : Option (Grid 12) := box5674_14_gram59_run8Rows.map Grid.ofRows
private theorem box5674_14_gram59_run8_eq : (box5674_14_gram59_run0.bind (run row5674Orientation.signs 8 0x3210b062b93260329870213053203210b2939063)) = box5674_14_gram59_run8 := by decide +kernel

private def box5674_14_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram59_run8.bind (run row5674Orientation.signs 2 0x3210b062))).map Grid.toRows)
private def box5674_14_gram59_run16 : Option (Grid 12) := box5674_14_gram59_run16Rows.map Grid.ofRows
private theorem box5674_14_gram59_run16_eq : (box5674_14_gram59_run8.bind (run row5674Orientation.signs 2 0x3210b062)) = box5674_14_gram59_run16 := by decide +kernel

private theorem box5674_14_gram59_run : box5674_14_gram55_right.bind (run row5674Orientation.signs 18 0x3210b062b93260329870213053203210b293906350626032213032102130329680939063) = box5674_14_gram59_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x3210b062b93260329870213053203210b293906350626032213032102130329680939063 box5674_14_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x3210b062b93260329870213053203210b2939063 box5674_14_gram59_run8_eq (box5674_14_gram59_run16_eq))

private def box5674_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram59_run16 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5674_14_gram59_left : Option (Grid 12) := box5674_14_gram59_leftRows.map Grid.ofRows
private theorem box5674_14_gram59_left_eq : splitChild? row5674Orientation.signs box5674_14_gram59_run16 0 0 1 9 (45051599095779) false = box5674_14_gram59_left := by decide +kernel

private def box5674_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram59_run16 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5674_14_gram59_right : Option (Grid 12) := box5674_14_gram59_rightRows.map Grid.ofRows
private theorem box5674_14_gram59_right_eq : splitChild? row5674Orientation.signs box5674_14_gram59_run16 0 0 1 9 (45051599095779) true = box5674_14_gram59_right := by decide +kernel

private def box5674_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram59_left.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b4302130b396329681944391409192619031))).map Grid.toRows)
private def box5674_14_gram60_run0 : Option (Grid 12) := box5674_14_gram60_run0Rows.map Grid.ofRows
private theorem box5674_14_gram60_run0_eq : (box5674_14_gram59_left.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b4302130b396329681944391409192619031)) = box5674_14_gram60_run0 := by decide +kernel

private def box5674_14_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram60_run0.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b430))).map Grid.toRows)
private def box5674_14_gram60_run8 : Option (Grid 12) := box5674_14_gram60_run8Rows.map Grid.ofRows
private theorem box5674_14_gram60_run8_eq : (box5674_14_gram60_run0.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b430)) = box5674_14_gram60_run8 := by decide +kernel

private def box5674_14_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram60_run8.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b43021304310))).map Grid.toRows)
private def box5674_14_gram60_run16 : Option (Grid 12) := box5674_14_gram60_run16Rows.map Grid.ofRows
private theorem box5674_14_gram60_run16_eq : (box5674_14_gram60_run8.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b43021304310)) = box5674_14_gram60_run16 := by decide +kernel

private def box5674_14_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram60_run16.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062))).map Grid.toRows)
private def box5674_14_gram60_run24 : Option (Grid 12) := box5674_14_gram60_run24Rows.map Grid.ofRows
private theorem box5674_14_gram60_run24_eq : (box5674_14_gram60_run16.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062)) = box5674_14_gram60_run24 := by decide +kernel

private def box5674_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram60_run24.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184))).map Grid.toRows)
private def box5674_14_gram60_run32 : Option (Grid 12) := box5674_14_gram60_run32Rows.map Grid.ofRows
private theorem box5674_14_gram60_run32_eq : (box5674_14_gram60_run24.bind (run row5674Orientation.signs 8 0x936292b13291b9612130321021b6b184)) = box5674_14_gram60_run32 := by decide +kernel

private theorem box5674_14_gram60_run : box5674_14_gram59_left.bind (run row5674Orientation.signs 40 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b4302130b396329681944391409192619031) = box5674_14_gram60_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b4302130b396329681944391409192619031 box5674_14_gram60_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b430 box5674_14_gram60_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b43021304310 box5674_14_gram60_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062 box5674_14_gram60_run24_eq (box5674_14_gram60_run32_eq))))

def box5674_14_gram60 : Tree 12 := .close 40 0x936292b13291b9612130321021b6b184b162b291b43032968194b184b043b062b291b091926140319870b4302130431032103296b184b162926180414031b4302130b396329681944391409192619031
private theorem box5674_14_gram60_checked : box5674_14_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram60_run (by decide +kernel)

private def box5674_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram59_right.bind (run row5674Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5674_14_gram61_run0 : Option (Grid 12) := box5674_14_gram61_run0Rows.map Grid.ofRows
private theorem box5674_14_gram61_run0_eq : (box5674_14_gram59_right.bind (run row5674Orientation.signs 3 0x403181944391)) = box5674_14_gram61_run0 := by decide +kernel

private theorem box5674_14_gram61_run : box5674_14_gram59_right.bind (run row5674Orientation.signs 3 0x403181944391) = box5674_14_gram61_run0 :=
  box5674_14_gram61_run0_eq

private def box5674_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram61_run0 0 0 7 9 (-107769450782871) false).map Grid.toRows)
private def box5674_14_gram61_left : Option (Grid 12) := box5674_14_gram61_leftRows.map Grid.ofRows
private theorem box5674_14_gram61_left_eq : splitChild? row5674Orientation.signs box5674_14_gram61_run0 0 0 7 9 (-107769450782871) false = box5674_14_gram61_left := by decide +kernel

private def box5674_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram61_run0 0 0 7 9 (-107769450782871) true).map Grid.toRows)
private def box5674_14_gram61_right : Option (Grid 12) := box5674_14_gram61_rightRows.map Grid.ofRows
private theorem box5674_14_gram61_right_eq : splitChild? row5674Orientation.signs box5674_14_gram61_run0 0 0 7 9 (-107769450782871) true = box5674_14_gram61_right := by decide +kernel

private def box5674_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram61_left.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396a2b3b9a3ba93b396a2958194a3979870))).map Grid.toRows)
private def box5674_14_gram62_run0 : Option (Grid 12) := box5674_14_gram62_run0Rows.map Grid.ofRows
private theorem box5674_14_gram62_run0_eq : (box5674_14_gram61_left.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396a2b3b9a3ba93b396a2958194a3979870)) = box5674_14_gram62_run0 := by decide +kernel

private def box5674_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run0.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396))).map Grid.toRows)
private def box5674_14_gram62_run8 : Option (Grid 12) := box5674_14_gram62_run8Rows.map Grid.ofRows
private theorem box5674_14_gram62_run8_eq : (box5674_14_gram62_run0.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396)) = box5674_14_gram62_run8 := by decide +kernel

private def box5674_14_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run8.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396))).map Grid.toRows)
private def box5674_14_gram62_run16 : Option (Grid 12) := box5674_14_gram62_run16Rows.map Grid.ofRows
private theorem box5674_14_gram62_run16_eq : (box5674_14_gram62_run8.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396)) = box5674_14_gram62_run16 := by decide +kernel

private def box5674_14_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run16.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295))).map Grid.toRows)
private def box5674_14_gram62_run24 : Option (Grid 12) := box5674_14_gram62_run24Rows.map Grid.ofRows
private theorem box5674_14_gram62_run24_eq : (box5674_14_gram62_run16.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295)) = box5674_14_gram62_run24 := by decide +kernel

private def box5674_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run24.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3))).map Grid.toRows)
private def box5674_14_gram62_run32 : Option (Grid 12) := box5674_14_gram62_run32Rows.map Grid.ofRows
private theorem box5674_14_gram62_run32_eq : (box5674_14_gram62_run24.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3)) = box5674_14_gram62_run32 := by decide +kernel

private def box5674_14_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run32.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba93))).map Grid.toRows)
private def box5674_14_gram62_run40 : Option (Grid 12) := box5674_14_gram62_run40Rows.map Grid.ofRows
private theorem box5674_14_gram62_run40_eq : (box5674_14_gram62_run32.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba93)) = box5674_14_gram62_run40 := by decide +kernel

private def box5674_14_gram62_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run40.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062))).map Grid.toRows)
private def box5674_14_gram62_run48 : Option (Grid 12) := box5674_14_gram62_run48Rows.map Grid.ofRows
private theorem box5674_14_gram62_run48_eq : (box5674_14_gram62_run40.bind (run row5674Orientation.signs 8 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062)) = box5674_14_gram62_run48 := by decide +kernel

private def box5674_14_gram62_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_run48.bind (run row5674Orientation.signs 1 0x92b6))).map Grid.toRows)
private def box5674_14_gram62_run56 : Option (Grid 12) := box5674_14_gram62_run56Rows.map Grid.ofRows
private theorem box5674_14_gram62_run56_eq : (box5674_14_gram62_run48.bind (run row5674Orientation.signs 1 0x92b6)) = box5674_14_gram62_run56 := by decide +kernel

private theorem box5674_14_gram62_run : box5674_14_gram61_left.bind (run row5674Orientation.signs 57 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396a2b3b9a3ba93b396a2958194a3979870) = box5674_14_gram62_run56 :=
  run_from_eq row5674Orientation.signs 8 49 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396a2b3b9a3ba93b396a2958194a3979870 box5674_14_gram62_run0_eq (run_from_eq row5674Orientation.signs 8 41 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396 box5674_14_gram62_run8_eq (run_from_eq row5674Orientation.signs 8 33 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396 box5674_14_gram62_run16_eq (run_from_eq row5674Orientation.signs 8 25 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295 box5674_14_gram62_run24_eq (run_from_eq row5674Orientation.signs 8 17 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3 box5674_14_gram62_run32_eq (run_from_eq row5674Orientation.signs 8 9 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba93 box5674_14_gram62_run40_eq (run_from_eq row5674Orientation.signs 8 1 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062 box5674_14_gram62_run48_eq (box5674_14_gram62_run56_eq)))))))

private def box5674_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram62_run56 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5674_14_gram62_left : Option (Grid 12) := box5674_14_gram62_leftRows.map Grid.ofRows
private theorem box5674_14_gram62_left_eq : splitChild? row5674Orientation.signs box5674_14_gram62_run56 0 0 3 9 (-140041263931378) false = box5674_14_gram62_left := by decide +kernel

private def box5674_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram62_run56 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5674_14_gram62_right : Option (Grid 12) := box5674_14_gram62_rightRows.map Grid.ofRows
private theorem box5674_14_gram62_right_eq : splitChild? row5674Orientation.signs box5674_14_gram62_run56 0 0 3 9 (-140041263931378) true = box5674_14_gram62_right := by decide +kernel

private def box5674_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_left.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b0625062b9326032439140919031b4302130))).map Grid.toRows)
private def box5674_14_gram63_run0 : Option (Grid 12) := box5674_14_gram63_run0Rows.map Grid.ofRows
private theorem box5674_14_gram63_run0_eq : (box5674_14_gram62_left.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b0625062b9326032439140919031b4302130)) = box5674_14_gram63_run0 := by decide +kernel

private def box5674_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run0.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b062))).map Grid.toRows)
private def box5674_14_gram63_run8 : Option (Grid 12) := box5674_14_gram63_run8Rows.map Grid.ofRows
private theorem box5674_14_gram63_run8_eq : (box5674_14_gram63_run0.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b062)) = box5674_14_gram63_run8 := by decide +kernel

private def box5674_14_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run8.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3))).map Grid.toRows)
private def box5674_14_gram63_run16 : Option (Grid 12) := box5674_14_gram63_run16Rows.map Grid.ofRows
private theorem box5674_14_gram63_run16_eq : (box5674_14_gram63_run8.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3)) = box5674_14_gram63_run16 := by decide +kernel

private def box5674_14_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run16.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697))).map Grid.toRows)
private def box5674_14_gram63_run24 : Option (Grid 12) := box5674_14_gram63_run24Rows.map Grid.ofRows
private theorem box5674_14_gram63_run24_eq : (box5674_14_gram63_run16.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697)) = box5674_14_gram63_run24 := by decide +kernel

private def box5674_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run24.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b932))).map Grid.toRows)
private def box5674_14_gram63_run32 : Option (Grid 12) := box5674_14_gram63_run32Rows.map Grid.ofRows
private theorem box5674_14_gram63_run32_eq : (box5674_14_gram63_run24.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b932)) = box5674_14_gram63_run32 := by decide +kernel

private def box5674_14_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run32.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a293))).map Grid.toRows)
private def box5674_14_gram63_run40 : Option (Grid 12) := box5674_14_gram63_run40Rows.map Grid.ofRows
private theorem box5674_14_gram63_run40_eq : (box5674_14_gram63_run32.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a293)) = box5674_14_gram63_run40 := by decide +kernel

private def box5674_14_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run40.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b3963296))).map Grid.toRows)
private def box5674_14_gram63_run48 : Option (Grid 12) := box5674_14_gram63_run48Rows.map Grid.ofRows
private theorem box5674_14_gram63_run48_eq : (box5674_14_gram63_run40.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b3963296)) = box5674_14_gram63_run48 := by decide +kernel

private def box5674_14_gram63_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run48.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b430))).map Grid.toRows)
private def box5674_14_gram63_run56 : Option (Grid 12) := box5674_14_gram63_run56Rows.map Grid.ofRows
private theorem box5674_14_gram63_run56_eq : (box5674_14_gram63_run48.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b430)) = box5674_14_gram63_run56 := by decide +kernel

private def box5674_14_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run56.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174))).map Grid.toRows)
private def box5674_14_gram63_run64 : Option (Grid 12) := box5674_14_gram63_run64Rows.map Grid.ofRows
private theorem box5674_14_gram63_run64_eq : (box5674_14_gram63_run56.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174)) = box5674_14_gram63_run64 := by decide +kernel

private def box5674_14_gram63_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run64.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210))).map Grid.toRows)
private def box5674_14_gram63_run72 : Option (Grid 12) := box5674_14_gram63_run72Rows.map Grid.ofRows
private theorem box5674_14_gram63_run72_eq : (box5674_14_gram63_run64.bind (run row5674Orientation.signs 8 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210)) = box5674_14_gram63_run72 := by decide +kernel

private def box5674_14_gram63_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram63_run72.bind (run row5674Orientation.signs 6 0xb0a3a063a0b260b2b3a26072))).map Grid.toRows)
private def box5674_14_gram63_run80 : Option (Grid 12) := box5674_14_gram63_run80Rows.map Grid.ofRows
private theorem box5674_14_gram63_run80_eq : (box5674_14_gram63_run72.bind (run row5674Orientation.signs 6 0xb0a3a063a0b260b2b3a26072)) = box5674_14_gram63_run80 := by decide +kernel

private theorem box5674_14_gram63_run : box5674_14_gram62_left.bind (run row5674Orientation.signs 86 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b0625062b9326032439140919031b4302130) = box5674_14_gram63_run80 :=
  run_from_eq row5674Orientation.signs 8 78 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b0625062b9326032439140919031b4302130 box5674_14_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 70 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b062 box5674_14_gram63_run8_eq (run_from_eq row5674Orientation.signs 8 62 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3 box5674_14_gram63_run16_eq (run_from_eq row5674Orientation.signs 8 54 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697 box5674_14_gram63_run24_eq (run_from_eq row5674Orientation.signs 8 46 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b932 box5674_14_gram63_run32_eq (run_from_eq row5674Orientation.signs 8 38 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a293 box5674_14_gram63_run40_eq (run_from_eq row5674Orientation.signs 8 30 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b3963296 box5674_14_gram63_run48_eq (run_from_eq row5674Orientation.signs 8 22 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b430 box5674_14_gram63_run56_eq (run_from_eq row5674Orientation.signs 8 14 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174 box5674_14_gram63_run64_eq (run_from_eq row5674Orientation.signs 8 6 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210 box5674_14_gram63_run72_eq (box5674_14_gram63_run80_eq))))))))))

def box5674_14_gram63 : Tree 12 := .close 86 0xb0a3a063a0b260b2b3a26072b062ba3232b1b261b031b13021303210a297329792b6b39672a5a295b1848174b9a3729395a2b0a2b932b2917590b4302130321074b8a29792b6b796b396329672a5a295b184a2b3b9a3b2a3ba93a29372937163a063b04395a2b0625062b9326032b09140317590b43021303210a697a39792b6b3963296a295b184a2b3b9a3b2a3ba937693a293906395a2b162b0625062b9326032439140919031b4302130
private theorem box5674_14_gram63_checked : box5674_14_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram63_run (by decide +kernel)

private def box5674_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram62_right.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9a39792b6b3963296b9a3b2a3ba93b932))).map Grid.toRows)
private def box5674_14_gram64_run0 : Option (Grid 12) := box5674_14_gram64_run0Rows.map Grid.ofRows
private theorem box5674_14_gram64_run0_eq : (box5674_14_gram62_right.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9a39792b6b3963296b9a3b2a3ba93b932)) = box5674_14_gram64_run0 := by decide +kernel

private def box5674_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram64_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9))).map Grid.toRows)
private def box5674_14_gram64_run8 : Option (Grid 12) := box5674_14_gram64_run8Rows.map Grid.ofRows
private theorem box5674_14_gram64_run8_eq : (box5674_14_gram64_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9)) = box5674_14_gram64_run8 := by decide +kernel

private def box5674_14_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram64_run8.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3))).map Grid.toRows)
private def box5674_14_gram64_run16 : Option (Grid 12) := box5674_14_gram64_run16Rows.map Grid.ofRows
private theorem box5674_14_gram64_run16_eq : (box5674_14_gram64_run8.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3)) = box5674_14_gram64_run16 := by decide +kernel

private def box5674_14_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram64_run16.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b932759053203210))).map Grid.toRows)
private def box5674_14_gram64_run24 : Option (Grid 12) := box5674_14_gram64_run24Rows.map Grid.ofRows
private theorem box5674_14_gram64_run24_eq : (box5674_14_gram64_run16.bind (run row5674Orientation.signs 8 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b932759053203210)) = box5674_14_gram64_run24 := by decide +kernel

private def box5674_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram64_run24.bind (run row5674Orientation.signs 7 0x3120329792a572a5a29595b3a2b3))).map Grid.toRows)
private def box5674_14_gram64_run32 : Option (Grid 12) := box5674_14_gram64_run32Rows.map Grid.ofRows
private theorem box5674_14_gram64_run32_eq : (box5674_14_gram64_run24.bind (run row5674Orientation.signs 7 0x3120329792a572a5a29595b3a2b3)) = box5674_14_gram64_run32 := by decide +kernel

private theorem box5674_14_gram64_run : box5674_14_gram62_right.bind (run row5674Orientation.signs 39 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9a39792b6b3963296b9a3b2a3ba93b932) = box5674_14_gram64_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9a39792b6b3963296b9a3b2a3ba93b932 box5674_14_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9 box5674_14_gram64_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3 box5674_14_gram64_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b932759053203210 box5674_14_gram64_run24_eq (box5674_14_gram64_run32_eq))))

def box5674_14_gram64 : Tree 12 := .close 39 0x3120329792a572a5a29595b3a2b3b2a3a2937293ba32b93275905320321053a992b6b3963296a29595b3b9a3b2a3ba9390635062b93260322130532053a9a39792b6b3963296b9a3b2a3ba93b932
private theorem box5674_14_gram64_checked : box5674_14_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram64_run (by decide +kernel)

def box5674_14_gram62 : Tree 12 := .split 57 0x92b6b396a295a2b3b9a3b2a3ba9395a2b062b9323210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b93221303210b396a295a2b3b9a3b2a3ba9395a2b9322130b396a295a2b3b9a3b2a3ba9395a2b932b396a2b3b9a3ba93b396a2958194a3979870 3 9 (-140041263931378) box5674_14_gram63 box5674_14_gram64
private theorem box5674_14_gram62_checked : box5674_14_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram62_run box5674_14_gram62_left_eq box5674_14_gram62_right_eq box5674_14_gram63_checked box5674_14_gram64_checked

private def box5674_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram61_right.bind (run row5674Orientation.signs 8 0xa29595a2a295a293b073a397b79676939073))).map Grid.toRows)
private def box5674_14_gram65_run0 : Option (Grid 12) := box5674_14_gram65_run0Rows.map Grid.ofRows
private theorem box5674_14_gram65_run0_eq : (box5674_14_gram61_right.bind (run row5674Orientation.signs 8 0xa29595a2a295a293b073a397b79676939073)) = box5674_14_gram65_run0 := by decide +kernel

private def box5674_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram65_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_14_gram65_run8 : Option (Grid 12) := box5674_14_gram65_run8Rows.map Grid.ofRows
private theorem box5674_14_gram65_run8_eq : (box5674_14_gram65_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_14_gram65_run8 := by decide +kernel

private theorem box5674_14_gram65_run : box5674_14_gram61_right.bind (run row5674Orientation.signs 9 0xa29595a2a295a293b073a397b79676939073) = box5674_14_gram65_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa29595a2a295a293b073a397b79676939073 box5674_14_gram65_run0_eq (box5674_14_gram65_run8_eq)

private def box5674_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram65_run8 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5674_14_gram65_left : Option (Grid 12) := box5674_14_gram65_leftRows.map Grid.ofRows
private theorem box5674_14_gram65_left_eq : splitChild? row5674Orientation.signs box5674_14_gram65_run8 0 0 3 9 (-140041263931378) false = box5674_14_gram65_left := by decide +kernel

private def box5674_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram65_run8 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5674_14_gram65_right : Option (Grid 12) := box5674_14_gram65_rightRows.map Grid.ofRows
private theorem box5674_14_gram65_right_eq : splitChild? row5674Orientation.signs box5674_14_gram65_run8 0 0 3 9 (-140041263931378) true = box5674_14_gram65_right := by decide +kernel

private def box5674_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram65_left.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693b293a29390739063b932439140919031))).map Grid.toRows)
private def box5674_14_gram66_run0 : Option (Grid 12) := box5674_14_gram66_run0Rows.map Grid.ofRows
private theorem box5674_14_gram66_run0_eq : (box5674_14_gram65_left.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693b293a29390739063b932439140919031)) = box5674_14_gram66_run0 := by decide +kernel

private def box5674_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run0.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693))).map Grid.toRows)
private def box5674_14_gram66_run8 : Option (Grid 12) := box5674_14_gram66_run8Rows.map Grid.ofRows
private theorem box5674_14_gram66_run8_eq : (box5674_14_gram66_run0.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693)) = box5674_14_gram66_run8 := by decide +kernel

private def box5674_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run8.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162))).map Grid.toRows)
private def box5674_14_gram66_run16 : Option (Grid 12) := box5674_14_gram66_run16Rows.map Grid.ofRows
private theorem box5674_14_gram66_run16_eq : (box5674_14_gram66_run8.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162)) = box5674_14_gram66_run16 := by decide +kernel

private def box5674_14_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run16.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184))).map Grid.toRows)
private def box5674_14_gram66_run24 : Option (Grid 12) := box5674_14_gram66_run24Rows.map Grid.ofRows
private theorem box5674_14_gram66_run24_eq : (box5674_14_gram66_run16.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184)) = box5674_14_gram66_run24 := by decide +kernel

private def box5674_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run24.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b091))).map Grid.toRows)
private def box5674_14_gram66_run32 : Option (Grid 12) := box5674_14_gram66_run32Rows.map Grid.ofRows
private theorem box5674_14_gram66_run32_eq : (box5674_14_gram66_run24.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b091)) = box5674_14_gram66_run32 := by decide +kernel

private def box5674_14_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run32.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b1848174))).map Grid.toRows)
private def box5674_14_gram66_run40 : Option (Grid 12) := box5674_14_gram66_run40Rows.map Grid.ofRows
private theorem box5674_14_gram66_run40_eq : (box5674_14_gram66_run32.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b1848174)) = box5674_14_gram66_run40 := by decide +kernel

private def box5674_14_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run40.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430))).map Grid.toRows)
private def box5674_14_gram66_run48 : Option (Grid 12) := box5674_14_gram66_run48Rows.map Grid.ofRows
private theorem box5674_14_gram66_run48_eq : (box5674_14_gram66_run40.bind (run row5674Orientation.signs 8 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430)) = box5674_14_gram66_run48 := by decide +kernel

private def box5674_14_gram66_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram66_run48.bind (run row5674Orientation.signs 7 0x3120329792b621b672a5a295b184))).map Grid.toRows)
private def box5674_14_gram66_run56 : Option (Grid 12) := box5674_14_gram66_run56Rows.map Grid.ofRows
private theorem box5674_14_gram66_run56_eq : (box5674_14_gram66_run48.bind (run row5674Orientation.signs 7 0x3120329792b621b672a5a295b184)) = box5674_14_gram66_run56 := by decide +kernel

private theorem box5674_14_gram66_run : box5674_14_gram65_left.bind (run row5674Orientation.signs 63 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693b293a29390739063b932439140919031) = box5674_14_gram66_run56 :=
  run_from_eq row5674Orientation.signs 8 55 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693b293a29390739063b932439140919031 box5674_14_gram66_run0_eq (run_from_eq row5674Orientation.signs 8 47 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693 box5674_14_gram66_run8_eq (run_from_eq row5674Orientation.signs 8 39 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162 box5674_14_gram66_run16_eq (run_from_eq row5674Orientation.signs 8 31 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184 box5674_14_gram66_run24_eq (run_from_eq row5674Orientation.signs 8 23 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b091 box5674_14_gram66_run32_eq (run_from_eq row5674Orientation.signs 8 15 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b1848174 box5674_14_gram66_run40_eq (run_from_eq row5674Orientation.signs 8 7 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430 box5674_14_gram66_run48_eq (box5674_14_gram66_run56_eq)))))))

def box5674_14_gram66 : Tree 12 := .close 63 0x3120329792b621b672a5a295b1848174a2b3b932b961b261b2317590b430b1302130321074b8b3963296b18481747293b04395a2b0625062b932b291b0912190b43074b892b6b796b396a295b184b9a3ba93a293b0736073716395a2b162b062b9324091b430a397b796b3967693b293a29390739063b932439140919031
private theorem box5674_14_gram66_checked : box5674_14_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram66_run (by decide +kernel)

private def box5674_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram65_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697a39795b6b39632967693b2939063b932))).map Grid.toRows)
private def box5674_14_gram67_run0 : Option (Grid 12) := box5674_14_gram67_run0Rows.map Grid.ofRows
private theorem box5674_14_gram67_run0_eq : (box5674_14_gram65_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697a39795b6b39632967693b2939063b932)) = box5674_14_gram67_run0 := by decide +kernel

private def box5674_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram67_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697))).map Grid.toRows)
private def box5674_14_gram67_run8 : Option (Grid 12) := box5674_14_gram67_run8Rows.map Grid.ofRows
private theorem box5674_14_gram67_run8_eq : (box5674_14_gram67_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697)) = box5674_14_gram67_run8 := by decide +kernel

private def box5674_14_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram67_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293))).map Grid.toRows)
private def box5674_14_gram67_run16 : Option (Grid 12) := box5674_14_gram67_run16Rows.map Grid.ofRows
private theorem box5674_14_gram67_run16_eq : (box5674_14_gram67_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293)) = box5674_14_gram67_run16 := by decide +kernel

private def box5674_14_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram67_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba))).map Grid.toRows)
private def box5674_14_gram67_run24 : Option (Grid 12) := box5674_14_gram67_run24Rows.map Grid.ofRows
private theorem box5674_14_gram67_run24_eq : (box5674_14_gram67_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba)) = box5674_14_gram67_run24 := by decide +kernel

private def box5674_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram67_run24.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293))).map Grid.toRows)
private def box5674_14_gram67_run32 : Option (Grid 12) := box5674_14_gram67_run32Rows.map Grid.ofRows
private theorem box5674_14_gram67_run32_eq : (box5674_14_gram67_run24.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293)) = box5674_14_gram67_run32 := by decide +kernel

private def box5674_14_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram67_run32.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b396))).map Grid.toRows)
private def box5674_14_gram67_run40 : Option (Grid 12) := box5674_14_gram67_run40Rows.map Grid.ofRows
private theorem box5674_14_gram67_run40_eq : (box5674_14_gram67_run32.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b396)) = box5674_14_gram67_run40 := by decide +kernel

private def box5674_14_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram67_run40.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b932))).map Grid.toRows)
private def box5674_14_gram67_run48 : Option (Grid 12) := box5674_14_gram67_run48Rows.map Grid.ofRows
private theorem box5674_14_gram67_run48_eq : (box5674_14_gram67_run40.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a37293ba32b932)) = box5674_14_gram67_run48 := by decide +kernel

private theorem box5674_14_gram67_run : box5674_14_gram65_right.bind (run row5674Orientation.signs 56 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697a39795b6b39632967693b2939063b932) = box5674_14_gram67_run48 :=
  run_from_eq row5674Orientation.signs 8 48 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697a39795b6b39632967693b2939063b932 box5674_14_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 40 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697 box5674_14_gram67_run8_eq (run_from_eq row5674Orientation.signs 8 32 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293 box5674_14_gram67_run16_eq (run_from_eq row5674Orientation.signs 8 24 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba box5674_14_gram67_run24_eq (run_from_eq row5674Orientation.signs 8 16 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293 box5674_14_gram67_run32_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b396 box5674_14_gram67_run40_eq (box5674_14_gram67_run48_eq))))))

def box5674_14_gram67 : Tree 12 := .close 56 0x72a5a29595b3a2b3b2a37293ba32b9327590321095ba53a7a297329792b6b39672a5a29595b3a2b3b9a3ba93b2937293906350a2b932603275902130321095ba92b6b396a29595b3a2b3b9a3ba93b293a0635062b9326032213053a965a7a697a39795b6b39632967693b2939063b932
private theorem box5674_14_gram67_checked : box5674_14_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram67_run (by decide +kernel)

def box5674_14_gram65 : Tree 12 := .split 9 0xa29595a2a295a293b073a397b79676939073 3 9 (-140041263931378) box5674_14_gram66 box5674_14_gram67
private theorem box5674_14_gram65_checked : box5674_14_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram65_run box5674_14_gram65_left_eq box5674_14_gram65_right_eq box5674_14_gram66_checked box5674_14_gram67_checked

def box5674_14_gram61 : Tree 12 := .split 3 0x403181944391 7 9 (-107769450782871) box5674_14_gram62 box5674_14_gram65
private theorem box5674_14_gram61_checked : box5674_14_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram61_run box5674_14_gram61_left_eq box5674_14_gram61_right_eq box5674_14_gram62_checked box5674_14_gram65_checked

def box5674_14_gram59 : Tree 12 := .split 18 0x3210b062b93260329870213053203210b293906350626032213032102130329680939063 1 9 (45051599095779) box5674_14_gram60 box5674_14_gram61
private theorem box5674_14_gram59_checked : box5674_14_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram59_run box5674_14_gram59_left_eq box5674_14_gram59_right_eq box5674_14_gram60_checked box5674_14_gram61_checked

def box5674_14_gram55 : Tree 12 := .split 0 0x0 3 9 (-149939572190111) box5674_14_gram56 box5674_14_gram59
theorem box5674_14_gram55_checked : box5674_14_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram55_run box5674_14_gram55_left_eq box5674_14_gram55_right_eq box5674_14_gram56_checked box5674_14_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
