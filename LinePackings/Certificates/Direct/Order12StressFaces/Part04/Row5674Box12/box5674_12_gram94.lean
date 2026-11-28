module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram60_right.bind (run row5674Orientation.signs 4 0xa397937676939073))).map Grid.toRows)
private def box5674_12_gram94_run0 : Option (Grid 12) := box5674_12_gram94_run0Rows.map Grid.ofRows
private theorem box5674_12_gram94_run0_eq : (box5674_12_gram60_right.bind (run row5674Orientation.signs 4 0xa397937676939073)) = box5674_12_gram94_run0 := by decide +kernel

private theorem box5674_12_gram94_run : box5674_12_gram60_right.bind (run row5674Orientation.signs 4 0xa397937676939073) = box5674_12_gram94_run0 :=
  box5674_12_gram94_run0_eq

private def box5674_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram94_run0 0 0 1 9 (67567393683294) false).map Grid.toRows)
private def box5674_12_gram94_left : Option (Grid 12) := box5674_12_gram94_leftRows.map Grid.ofRows
private theorem box5674_12_gram94_left_eq : splitChild? row5674Orientation.signs box5674_12_gram94_run0 0 0 1 9 (67567393683294) false = box5674_12_gram94_left := by decide +kernel

private def box5674_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram94_run0 0 0 1 9 (67567393683294) true).map Grid.toRows)
private def box5674_12_gram94_right : Option (Grid 12) := box5674_12_gram94_rightRows.map Grid.ofRows
private theorem box5674_12_gram94_right_eq : splitChild? row5674Orientation.signs box5674_12_gram94_run0 0 0 1 9 (67567393683294) true = box5674_12_gram94_right := by decide +kernel

private def box5674_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram94_left.bind (run row5674Orientation.signs 4 0xa173403171964391))).map Grid.toRows)
private def box5674_12_gram95_run0 : Option (Grid 12) := box5674_12_gram95_run0Rows.map Grid.ofRows
private theorem box5674_12_gram95_run0_eq : (box5674_12_gram94_left.bind (run row5674Orientation.signs 4 0xa173403171964391)) = box5674_12_gram95_run0 := by decide +kernel

private theorem box5674_12_gram95_run : box5674_12_gram94_left.bind (run row5674Orientation.signs 4 0xa173403171964391) = box5674_12_gram95_run0 :=
  box5674_12_gram95_run0_eq

private def box5674_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram95_run0 0 0 3 9 (-162335912748310) false).map Grid.toRows)
private def box5674_12_gram95_left : Option (Grid 12) := box5674_12_gram95_leftRows.map Grid.ofRows
private theorem box5674_12_gram95_left_eq : splitChild? row5674Orientation.signs box5674_12_gram95_run0 0 0 3 9 (-162335912748310) false = box5674_12_gram95_left := by decide +kernel

private def box5674_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram95_run0 0 0 3 9 (-162335912748310) true).map Grid.toRows)
private def box5674_12_gram95_right : Option (Grid 12) := box5674_12_gram95_rightRows.map Grid.ofRows
private theorem box5674_12_gram95_right_eq : splitChild? row5674Orientation.signs box5674_12_gram95_run0 0 0 3 9 (-162335912748310) true = box5674_12_gram95_right := by decide +kernel

private def box5674_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram95_left.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063))).map Grid.toRows)
private def box5674_12_gram96_run0 : Option (Grid 12) := box5674_12_gram96_run0Rows.map Grid.ofRows
private theorem box5674_12_gram96_run0_eq : (box5674_12_gram95_left.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063)) = box5674_12_gram96_run0 := by decide +kernel

private def box5674_12_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram96_run0.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7))).map Grid.toRows)
private def box5674_12_gram96_run8 : Option (Grid 12) := box5674_12_gram96_run8Rows.map Grid.ofRows
private theorem box5674_12_gram96_run8_eq : (box5674_12_gram96_run0.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7)) = box5674_12_gram96_run8 := by decide +kernel

private def box5674_12_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram96_run8.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093))).map Grid.toRows)
private def box5674_12_gram96_run16 : Option (Grid 12) := box5674_12_gram96_run16Rows.map Grid.ofRows
private theorem box5674_12_gram96_run16_eq : (box5674_12_gram96_run8.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093)) = box5674_12_gram96_run16 := by decide +kernel

private def box5674_12_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram96_run16.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a2957093509276919261))).map Grid.toRows)
private def box5674_12_gram96_run24 : Option (Grid 12) := box5674_12_gram96_run24Rows.map Grid.ofRows
private theorem box5674_12_gram96_run24_eq : (box5674_12_gram96_run16.bind (run row5674Orientation.signs 8 0x975295a075a075907290a0975097907672a5a2957093509276919261)) = box5674_12_gram96_run24 := by decide +kernel

private def box5674_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram96_run24.bind (run row5674Orientation.signs 6 0x975295a075a075907290a097))).map Grid.toRows)
private def box5674_12_gram96_run32 : Option (Grid 12) := box5674_12_gram96_run32Rows.map Grid.ofRows
private theorem box5674_12_gram96_run32_eq : (box5674_12_gram96_run24.bind (run row5674Orientation.signs 6 0x975295a075a075907290a097)) = box5674_12_gram96_run32 := by decide +kernel

private theorem box5674_12_gram96_run : box5674_12_gram95_left.bind (run row5674Orientation.signs 38 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063) = box5674_12_gram96_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063 box5674_12_gram96_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7 box5674_12_gram96_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093 box5674_12_gram96_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x975295a075a075907290a0975097907672a5a2957093509276919261 box5674_12_gram96_run24_eq (box5674_12_gram96_run32_eq))))

def box5674_12_gram96 : Tree 12 := .close 38 0x975295a075a075907290a0975097907672a5a295709350927691926195a0913061309310a097609790767093976350627691a09121909130931065a7a6976097907676936093907397639063
private theorem box5674_12_gram96_checked : box5674_12_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram96_run (by decide +kernel)

private def box5674_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram95_right.bind (run row5674Orientation.signs 8 0xb9323210b796729021907693b2939063b932))).map Grid.toRows)
private def box5674_12_gram97_run0 : Option (Grid 12) := box5674_12_gram97_run0Rows.map Grid.ofRows
private theorem box5674_12_gram97_run0_eq : (box5674_12_gram95_right.bind (run row5674Orientation.signs 8 0xb9323210b796729021907693b2939063b932)) = box5674_12_gram97_run0 := by decide +kernel

private def box5674_12_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram97_run0.bind (run row5674Orientation.signs 1 0xb932))).map Grid.toRows)
private def box5674_12_gram97_run8 : Option (Grid 12) := box5674_12_gram97_run8Rows.map Grid.ofRows
private theorem box5674_12_gram97_run8_eq : (box5674_12_gram97_run0.bind (run row5674Orientation.signs 1 0xb932)) = box5674_12_gram97_run8 := by decide +kernel

private theorem box5674_12_gram97_run : box5674_12_gram95_right.bind (run row5674Orientation.signs 9 0xb9323210b796729021907693b2939063b932) = box5674_12_gram97_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb9323210b796729021907693b2939063b932 box5674_12_gram97_run0_eq (box5674_12_gram97_run8_eq)

private def box5674_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram97_run8 0 0 7 9 (-49338460039981) false).map Grid.toRows)
private def box5674_12_gram97_left : Option (Grid 12) := box5674_12_gram97_leftRows.map Grid.ofRows
private theorem box5674_12_gram97_left_eq : splitChild? row5674Orientation.signs box5674_12_gram97_run8 0 0 7 9 (-49338460039981) false = box5674_12_gram97_left := by decide +kernel

private def box5674_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram97_run8 0 0 7 9 (-49338460039981) true).map Grid.toRows)
private def box5674_12_gram97_right : Option (Grid 12) := box5674_12_gram97_rightRows.map Grid.ofRows
private theorem box5674_12_gram97_right_eq : splitChild? row5674Orientation.signs box5674_12_gram97_run8 0 0 7 9 (-49338460039981) true = box5674_12_gram97_right := by decide +kernel

private def box5674_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram97_left.bind (run row5674Orientation.signs 6 0xb396b932b276b073b7967693))).map Grid.toRows)
private def box5674_12_gram98_run0 : Option (Grid 12) := box5674_12_gram98_run0Rows.map Grid.ofRows
private theorem box5674_12_gram98_run0_eq : (box5674_12_gram97_left.bind (run row5674Orientation.signs 6 0xb396b932b276b073b7967693)) = box5674_12_gram98_run0 := by decide +kernel

private theorem box5674_12_gram98_run : box5674_12_gram97_left.bind (run row5674Orientation.signs 6 0xb396b932b276b073b7967693) = box5674_12_gram98_run0 :=
  box5674_12_gram98_run0_eq

private def box5674_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram98_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5674_12_gram98_left : Option (Grid 12) := box5674_12_gram98_leftRows.map Grid.ofRows
private theorem box5674_12_gram98_left_eq : splitChild? row5674Orientation.signs box5674_12_gram98_run0 0 0 1 9 (47077777583876) false = box5674_12_gram98_left := by decide +kernel

private def box5674_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram98_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5674_12_gram98_right : Option (Grid 12) := box5674_12_gram98_rightRows.map Grid.ofRows
private theorem box5674_12_gram98_right_eq : splitChild? row5674Orientation.signs box5674_12_gram98_run0 0 0 1 9 (47077777583876) true = box5674_12_gram98_right := by decide +kernel

private def box5674_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram98_left.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076b062b932769143914091926132612190))).map Grid.toRows)
private def box5674_12_gram99_run0 : Option (Grid 12) := box5674_12_gram99_run0Rows.map Grid.ofRows
private theorem box5674_12_gram99_run0_eq : (box5674_12_gram98_left.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076b062b932769143914091926132612190)) = box5674_12_gram99_run0 := by decide +kernel

private def box5674_12_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram99_run0.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076))).map Grid.toRows)
private def box5674_12_gram99_run8 : Option (Grid 12) := box5674_12_gram99_run8Rows.map Grid.ofRows
private theorem box5674_12_gram99_run8_eq : (box5674_12_gram99_run0.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076)) = box5674_12_gram99_run8 := by decide +kernel

private def box5674_12_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram99_run8.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190))).map Grid.toRows)
private def box5674_12_gram99_run16 : Option (Grid 12) := box5674_12_gram99_run16Rows.map Grid.ofRows
private theorem box5674_12_gram99_run16_eq : (box5674_12_gram99_run8.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190)) = box5674_12_gram99_run16 := by decide +kernel

private def box5674_12_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram99_run16.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073))).map Grid.toRows)
private def box5674_12_gram99_run24 : Option (Grid 12) := box5674_12_gram99_run24Rows.map Grid.ofRows
private theorem box5674_12_gram99_run24_eq : (box5674_12_gram99_run16.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073)) = box5674_12_gram99_run24 := by decide +kernel

private def box5674_12_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram99_run24.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430))).map Grid.toRows)
private def box5674_12_gram99_run32 : Option (Grid 12) := box5674_12_gram99_run32Rows.map Grid.ofRows
private theorem box5674_12_gram99_run32_eq : (box5674_12_gram99_run24.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430)) = box5674_12_gram99_run32 := by decide +kernel

private def box5674_12_gram99_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram99_run32.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396))).map Grid.toRows)
private def box5674_12_gram99_run40 : Option (Grid 12) := box5674_12_gram99_run40Rows.map Grid.ofRows
private theorem box5674_12_gram99_run40_eq : (box5674_12_gram99_run32.bind (run row5674Orientation.signs 8 0xb184b162b291b961b9212190b430b487b796b396)) = box5674_12_gram99_run40 := by decide +kernel

private def box5674_12_gram99_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram99_run40.bind (run row5674Orientation.signs 2 0xb184b162))).map Grid.toRows)
private def box5674_12_gram99_run48 : Option (Grid 12) := box5674_12_gram99_run48Rows.map Grid.ofRows
private theorem box5674_12_gram99_run48_eq : (box5674_12_gram99_run40.bind (run row5674Orientation.signs 2 0xb184b162)) = box5674_12_gram99_run48 := by decide +kernel

private theorem box5674_12_gram99_run : box5674_12_gram98_left.bind (run row5674Orientation.signs 50 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076b062b932769143914091926132612190) = box5674_12_gram99_run48 :=
  run_from_eq row5674Orientation.signs 8 42 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076b062b932769143914091926132612190 box5674_12_gram99_run0_eq (run_from_eq row5674Orientation.signs 8 34 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076 box5674_12_gram99_run8_eq (run_from_eq row5674Orientation.signs 8 26 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190 box5674_12_gram99_run16_eq (run_from_eq row5674Orientation.signs 8 18 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073 box5674_12_gram99_run24_eq (run_from_eq row5674Orientation.signs 8 10 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430 box5674_12_gram99_run32_eq (run_from_eq row5674Orientation.signs 8 2 0xb184b162b291b961b9212190b430b487b796b396 box5674_12_gram99_run40_eq (box5674_12_gram99_run48_eq))))))

def box5674_12_gram99 : Tree 12 := .close 50 0xb184b162b291b961b9212190b430b487b796b396b1848174b073b162b062b9327431b430321074b8b796b3967196b2769076b073b062b932409192613261603140312190b43032106197b796b3967196b2769076b062b932769143914091926132612190
private theorem box5674_12_gram99_checked : box5674_12_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram99_run (by decide +kernel)

private def box5674_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram98_right.bind (run row5674Orientation.signs 4 0xb430b06243914091))).map Grid.toRows)
private def box5674_12_gram100_run0 : Option (Grid 12) := box5674_12_gram100_run0Rows.map Grid.ofRows
private theorem box5674_12_gram100_run0_eq : (box5674_12_gram98_right.bind (run row5674Orientation.signs 4 0xb430b06243914091)) = box5674_12_gram100_run0 := by decide +kernel

private theorem box5674_12_gram100_run : box5674_12_gram98_right.bind (run row5674Orientation.signs 4 0xb430b06243914091) = box5674_12_gram100_run0 :=
  box5674_12_gram100_run0_eq

private def box5674_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram100_run0 0 0 3 9 (-145938007559184) false).map Grid.toRows)
private def box5674_12_gram100_left : Option (Grid 12) := box5674_12_gram100_leftRows.map Grid.ofRows
private theorem box5674_12_gram100_left_eq : splitChild? row5674Orientation.signs box5674_12_gram100_run0 0 0 3 9 (-145938007559184) false = box5674_12_gram100_left := by decide +kernel

private def box5674_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram100_run0 0 0 3 9 (-145938007559184) true).map Grid.toRows)
private def box5674_12_gram100_right : Option (Grid 12) := box5674_12_gram100_rightRows.map Grid.ofRows
private theorem box5674_12_gram100_right_eq : splitChild? row5674Orientation.signs box5674_12_gram100_run0 0 0 3 9 (-145938007559184) true = box5674_12_gram100_right := by decide +kernel

private def box5674_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram100_left.bind (run row5674Orientation.signs 8 0x90747490974074b840974091b43074b8b796b3967693709390739063439140919031))).map Grid.toRows)
private def box5674_12_gram101_run0 : Option (Grid 12) := box5674_12_gram101_run0Rows.map Grid.ofRows
private theorem box5674_12_gram101_run0_eq : (box5674_12_gram100_left.bind (run row5674Orientation.signs 8 0x90747490974074b840974091b43074b8b796b3967693709390739063439140919031)) = box5674_12_gram101_run0 := by decide +kernel

private def box5674_12_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram101_run0.bind (run row5674Orientation.signs 8 0x90747490974074b840974091b43074b8b796))).map Grid.toRows)
private def box5674_12_gram101_run8 : Option (Grid 12) := box5674_12_gram101_run8Rows.map Grid.ofRows
private theorem box5674_12_gram101_run8_eq : (box5674_12_gram101_run0.bind (run row5674Orientation.signs 8 0x90747490974074b840974091b43074b8b796)) = box5674_12_gram101_run8 := by decide +kernel

private def box5674_12_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram101_run8.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_12_gram101_run16 : Option (Grid 12) := box5674_12_gram101_run16Rows.map Grid.ofRows
private theorem box5674_12_gram101_run16_eq : (box5674_12_gram101_run8.bind (run row5674Orientation.signs 1 0x9074)) = box5674_12_gram101_run16 := by decide +kernel

private theorem box5674_12_gram101_run : box5674_12_gram100_left.bind (run row5674Orientation.signs 17 0x90747490974074b840974091b43074b8b796b3967693709390739063439140919031) = box5674_12_gram101_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x90747490974074b840974091b43074b8b796b3967693709390739063439140919031 box5674_12_gram101_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x90747490974074b840974091b43074b8b796 box5674_12_gram101_run8_eq (box5674_12_gram101_run16_eq))

def box5674_12_gram101 : Tree 12 := .close 17 0x90747490974074b840974091b43074b8b796b3967693709390739063439140919031
private theorem box5674_12_gram101_checked : box5674_12_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram101_run (by decide +kernel)

private def box5674_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram100_right.bind (run row5674Orientation.signs 8 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8b796329671967693b29370939063b932))).map Grid.toRows)
private def box5674_12_gram102_run0 : Option (Grid 12) := box5674_12_gram102_run0Rows.map Grid.ofRows
private theorem box5674_12_gram102_run0_eq : (box5674_12_gram100_right.bind (run row5674Orientation.signs 8 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8b796329671967693b29370939063b932)) = box5674_12_gram102_run0 := by decide +kernel

private def box5674_12_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram102_run0.bind (run row5674Orientation.signs 8 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8))).map Grid.toRows)
private def box5674_12_gram102_run8 : Option (Grid 12) := box5674_12_gram102_run8Rows.map Grid.ofRows
private theorem box5674_12_gram102_run8_eq : (box5674_12_gram102_run0.bind (run row5674Orientation.signs 8 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8)) = box5674_12_gram102_run8 := by decide +kernel

private def box5674_12_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram102_run8.bind (run row5674Orientation.signs 8 0x21b6b184817474902190b43043104097b487b796))).map Grid.toRows)
private def box5674_12_gram102_run16 : Option (Grid 12) := box5674_12_gram102_run16Rows.map Grid.ofRows
private theorem box5674_12_gram102_run16_eq : (box5674_12_gram102_run8.bind (run row5674Orientation.signs 8 0x21b6b184817474902190b43043104097b487b796)) = box5674_12_gram102_run16 := by decide +kernel

private def box5674_12_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram102_run16.bind (run row5674Orientation.signs 2 0x21b6b184))).map Grid.toRows)
private def box5674_12_gram102_run24 : Option (Grid 12) := box5674_12_gram102_run24Rows.map Grid.ofRows
private theorem box5674_12_gram102_run24_eq : (box5674_12_gram102_run16.bind (run row5674Orientation.signs 2 0x21b6b184)) = box5674_12_gram102_run24 := by decide +kernel

private theorem box5674_12_gram102_run : box5674_12_gram100_right.bind (run row5674Orientation.signs 26 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8b796329671967693b29370939063b932) = box5674_12_gram102_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8b796329671967693b29370939063b932 box5674_12_gram102_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8 box5674_12_gram102_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b184817474902190b43043104097b487b796 box5674_12_gram102_run16_eq (box5674_12_gram102_run24_eq)))

def box5674_12_gram102 : Tree 12 := .close 26 0x21b6b184817474902190b43043104097b487b796b3969074b073b062b9324091749074b8b796329671967693b29370939063b932
private theorem box5674_12_gram102_checked : box5674_12_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram102_run (by decide +kernel)

def box5674_12_gram100 : Tree 12 := .split 4 0xb430b06243914091 3 9 (-145938007559184) box5674_12_gram101 box5674_12_gram102
private theorem box5674_12_gram100_checked : box5674_12_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram98_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram100_run box5674_12_gram100_left_eq box5674_12_gram100_right_eq box5674_12_gram101_checked box5674_12_gram102_checked

def box5674_12_gram98 : Tree 12 := .split 6 0xb396b932b276b073b7967693 1 9 (47077777583876) box5674_12_gram99 box5674_12_gram100
private theorem box5674_12_gram98_checked : box5674_12_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram98_run box5674_12_gram98_left_eq box5674_12_gram98_right_eq box5674_12_gram99_checked box5674_12_gram100_checked

private def box5674_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram97_right.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190b796b276917690769073716376917290))).map Grid.toRows)
private def box5674_12_gram103_run0 : Option (Grid 12) := box5674_12_gram103_run0Rows.map Grid.ofRows
private theorem box5674_12_gram103_run0_eq : (box5674_12_gram97_right.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190b796b276917690769073716376917290)) = box5674_12_gram103_run0 := by decide +kernel

private def box5674_12_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram103_run0.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190))).map Grid.toRows)
private def box5674_12_gram103_run8 : Option (Grid 12) := box5674_12_gram103_run8Rows.map Grid.ofRows
private theorem box5674_12_gram103_run8_eq : (box5674_12_gram103_run0.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190)) = box5674_12_gram103_run8 := by decide +kernel

private def box5674_12_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram103_run8.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196))).map Grid.toRows)
private def box5674_12_gram103_run16 : Option (Grid 12) := box5674_12_gram103_run16Rows.map Grid.ofRows
private theorem box5674_12_gram103_run16_eq : (box5674_12_gram103_run8.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196)) = box5674_12_gram103_run16 := by decide +kernel

private def box5674_12_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram103_run16.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b932))).map Grid.toRows)
private def box5674_12_gram103_run24 : Option (Grid 12) := box5674_12_gram103_run24Rows.map Grid.ofRows
private theorem box5674_12_gram103_run24_eq : (box5674_12_gram103_run16.bind (run row5674Orientation.signs 8 0x9741749074b8b796719691769076b932)) = box5674_12_gram103_run24 := by decide +kernel

private theorem box5674_12_gram103_run : box5674_12_gram97_right.bind (run row5674Orientation.signs 32 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190b796b276917690769073716376917290) = box5674_12_gram103_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190b796b276917690769073716376917290 box5674_12_gram103_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190 box5674_12_gram103_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196 box5674_12_gram103_run16_eq (box5674_12_gram103_run24_eq)))

def box5674_12_gram103 : Tree 12 := .close 32 0x9741749074b8b796719691769076b93232617031b430321061976097b3967196b276b073b062b9324391409172902190b796b276917690769073716376917290
private theorem box5674_12_gram103_checked : box5674_12_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram103_run (by decide +kernel)

def box5674_12_gram97 : Tree 12 := .split 9 0xb9323210b796729021907693b2939063b932 7 9 (-49338460039981) box5674_12_gram98 box5674_12_gram103
private theorem box5674_12_gram97_checked : box5674_12_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram97_run box5674_12_gram97_left_eq box5674_12_gram97_right_eq box5674_12_gram98_checked box5674_12_gram103_checked

def box5674_12_gram95 : Tree 12 := .split 4 0xa173403171964391 3 9 (-162335912748310) box5674_12_gram96 box5674_12_gram97
private theorem box5674_12_gram95_checked : box5674_12_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram95_run box5674_12_gram95_left_eq box5674_12_gram95_right_eq box5674_12_gram96_checked box5674_12_gram97_checked

private def box5674_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram94_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_12_gram104_run0 : Option (Grid 12) := box5674_12_gram104_run0Rows.map Grid.ofRows
private theorem box5674_12_gram104_run0_eq : (box5674_12_gram94_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_12_gram104_run0 := by decide +kernel

private theorem box5674_12_gram104_run : box5674_12_gram94_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_12_gram104_run0 :=
  box5674_12_gram104_run0_eq

private def box5674_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram104_run0 0 0 3 9 (-158124953284842) false).map Grid.toRows)
private def box5674_12_gram104_left : Option (Grid 12) := box5674_12_gram104_leftRows.map Grid.ofRows
private theorem box5674_12_gram104_left_eq : splitChild? row5674Orientation.signs box5674_12_gram104_run0 0 0 3 9 (-158124953284842) false = box5674_12_gram104_left := by decide +kernel

private def box5674_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram104_run0 0 0 3 9 (-158124953284842) true).map Grid.toRows)
private def box5674_12_gram104_right : Option (Grid 12) := box5674_12_gram104_rightRows.map Grid.ofRows
private theorem box5674_12_gram104_right_eq : splitChild? row5674Orientation.signs box5674_12_gram104_run0 0 0 3 9 (-158124953284842) true = box5674_12_gram104_right := by decide +kernel

private def box5674_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram104_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram105_run0 : Option (Grid 12) := box5674_12_gram105_run0Rows.map Grid.ofRows
private theorem box5674_12_gram105_run0_eq : (box5674_12_gram104_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram105_run0 := by decide +kernel

private theorem box5674_12_gram105_run : box5674_12_gram104_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram105_run0 :=
  box5674_12_gram105_run0_eq

def box5674_12_gram105 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram105_checked : box5674_12_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram104_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram105_run (by decide +kernel)

private def box5674_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram104_right.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b932213032107490213032104091213032967693b29371939063))).map Grid.toRows)
private def box5674_12_gram106_run0 : Option (Grid 12) := box5674_12_gram106_run0Rows.map Grid.ofRows
private theorem box5674_12_gram106_run0_eq : (box5674_12_gram104_right.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b932213032107490213032104091213032967693b29371939063)) = box5674_12_gram106_run0 := by decide +kernel

private def box5674_12_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run0.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b9322130321074902130))).map Grid.toRows)
private def box5674_12_gram106_run8 : Option (Grid 12) := box5674_12_gram106_run8Rows.map Grid.ofRows
private theorem box5674_12_gram106_run8_eq : (box5674_12_gram106_run0.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b9322130321074902130)) = box5674_12_gram106_run8 := by decide +kernel

private def box5674_12_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run8.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b932))).map Grid.toRows)
private def box5674_12_gram106_run16 : Option (Grid 12) := box5674_12_gram106_run16Rows.map Grid.ofRows
private theorem box5674_12_gram106_run16_eq : (box5674_12_gram106_run8.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b932)) = box5674_12_gram106_run16 := by decide +kernel

private def box5674_12_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run16.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162))).map Grid.toRows)
private def box5674_12_gram106_run24 : Option (Grid 12) := box5674_12_gram106_run24Rows.map Grid.ofRows
private theorem box5674_12_gram106_run24_eq : (box5674_12_gram106_run16.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162)) = box5674_12_gram106_run24 := by decide +kernel

private def box5674_12_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run24.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174))).map Grid.toRows)
private def box5674_12_gram106_run32 : Option (Grid 12) := box5674_12_gram106_run32Rows.map Grid.ofRows
private theorem box5674_12_gram106_run32_eq : (box5674_12_gram106_run24.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174)) = box5674_12_gram106_run32 := by decide +kernel

private def box5674_12_gram106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run32.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291))).map Grid.toRows)
private def box5674_12_gram106_run40 : Option (Grid 12) := box5674_12_gram106_run40Rows.map Grid.ofRows
private theorem box5674_12_gram106_run40_eq : (box5674_12_gram106_run32.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291)) = box5674_12_gram106_run40 := by decide +kernel

private def box5674_12_gram106_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run40.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8))).map Grid.toRows)
private def box5674_12_gram106_run48 : Option (Grid 12) := box5674_12_gram106_run48Rows.map Grid.ofRows
private theorem box5674_12_gram106_run48_eq : (box5674_12_gram106_run40.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8)) = box5674_12_gram106_run48 := by decide +kernel

private def box5674_12_gram106_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run48.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396))).map Grid.toRows)
private def box5674_12_gram106_run56 : Option (Grid 12) := box5674_12_gram106_run56Rows.map Grid.ofRows
private theorem box5674_12_gram106_run56_eq : (box5674_12_gram106_run48.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396)) = box5674_12_gram106_run56 := by decide +kernel

private def box5674_12_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run56.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073))).map Grid.toRows)
private def box5674_12_gram106_run64 : Option (Grid 12) := box5674_12_gram106_run64Rows.map Grid.ofRows
private theorem box5674_12_gram106_run64_eq : (box5674_12_gram106_run56.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073)) = box5674_12_gram106_run64 := by decide +kernel

private def box5674_12_gram106_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run64.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932))).map Grid.toRows)
private def box5674_12_gram106_run72 : Option (Grid 12) := box5674_12_gram106_run72Rows.map Grid.ofRows
private theorem box5674_12_gram106_run72_eq : (box5674_12_gram106_run64.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932)) = box5674_12_gram106_run72 := by decide +kernel

private def box5674_12_gram106_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run72.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b430))).map Grid.toRows)
private def box5674_12_gram106_run80 : Option (Grid 12) := box5674_12_gram106_run80Rows.map Grid.ofRows
private theorem box5674_12_gram106_run80_eq : (box5674_12_gram106_run72.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b430)) = box5674_12_gram106_run80 := by decide +kernel

private def box5674_12_gram106_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_run80.bind (run row5674Orientation.signs 2 0x74b8b796))).map Grid.toRows)
private def box5674_12_gram106_run88 : Option (Grid 12) := box5674_12_gram106_run88Rows.map Grid.ofRows
private theorem box5674_12_gram106_run88_eq : (box5674_12_gram106_run80.bind (run row5674Orientation.signs 2 0x74b8b796)) = box5674_12_gram106_run88 := by decide +kernel

private theorem box5674_12_gram106_run : box5674_12_gram104_right.bind (run row5674Orientation.signs 90 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b932213032107490213032104091213032967693b29371939063) = box5674_12_gram106_run88 :=
  run_from_eq row5674Orientation.signs 8 82 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b932213032107490213032104091213032967693b29371939063 box5674_12_gram106_run0_eq (run_from_eq row5674Orientation.signs 8 74 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b9322130321074902130 box5674_12_gram106_run8_eq (run_from_eq row5674Orientation.signs 8 66 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b932 box5674_12_gram106_run16_eq (run_from_eq row5674Orientation.signs 8 58 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162 box5674_12_gram106_run24_eq (run_from_eq row5674Orientation.signs 8 50 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174 box5674_12_gram106_run32_eq (run_from_eq row5674Orientation.signs 8 42 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291 box5674_12_gram106_run40_eq (run_from_eq row5674Orientation.signs 8 34 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8 box5674_12_gram106_run48_eq (run_from_eq row5674Orientation.signs 8 26 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396 box5674_12_gram106_run56_eq (run_from_eq row5674Orientation.signs 8 18 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073 box5674_12_gram106_run64_eq (run_from_eq row5674Orientation.signs 8 10 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932 box5674_12_gram106_run72_eq (run_from_eq row5674Orientation.signs 8 2 0x74b8b796b396b1848174b073b062b932b291b430 box5674_12_gram106_run80_eq (box5674_12_gram106_run88_eq)))))))))))

private def box5674_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram106_run88 0 0 7 9 (-49338460039981) false).map Grid.toRows)
private def box5674_12_gram106_left : Option (Grid 12) := box5674_12_gram106_leftRows.map Grid.ofRows
private theorem box5674_12_gram106_left_eq : splitChild? row5674Orientation.signs box5674_12_gram106_run88 0 0 7 9 (-49338460039981) false = box5674_12_gram106_left := by decide +kernel

private def box5674_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram106_run88 0 0 7 9 (-49338460039981) true).map Grid.toRows)
private def box5674_12_gram106_right : Option (Grid 12) := box5674_12_gram106_rightRows.map Grid.ofRows
private theorem box5674_12_gram106_right_eq : splitChild? row5674Orientation.signs box5674_12_gram106_run88 0 0 7 9 (-49338460039981) true = box5674_12_gram106_right := by decide +kernel

private def box5674_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_left.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184817476939173b073b062b932b291b430))).map Grid.toRows)
private def box5674_12_gram107_run0 : Option (Grid 12) := box5674_12_gram107_run0Rows.map Grid.ofRows
private theorem box5674_12_gram107_run0_eq : (box5674_12_gram106_left.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184817476939173b073b062b932b291b430)) = box5674_12_gram107_run0 := by decide +kernel

private def box5674_12_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram107_run0.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184))).map Grid.toRows)
private def box5674_12_gram107_run8 : Option (Grid 12) := box5674_12_gram107_run8Rows.map Grid.ofRows
private theorem box5674_12_gram107_run8_eq : (box5674_12_gram107_run0.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184)) = box5674_12_gram107_run8 := by decide +kernel

private def box5674_12_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram107_run8.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b291))).map Grid.toRows)
private def box5674_12_gram107_run16 : Option (Grid 12) := box5674_12_gram107_run16Rows.map Grid.ofRows
private theorem box5674_12_gram107_run16_eq : (box5674_12_gram107_run8.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b291)) = box5674_12_gram107_run16 := by decide +kernel

private def box5674_12_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram107_run16.bind (run row5674Orientation.signs 2 0x70947093))).map Grid.toRows)
private def box5674_12_gram107_run24 : Option (Grid 12) := box5674_12_gram107_run24Rows.map Grid.ofRows
private theorem box5674_12_gram107_run24_eq : (box5674_12_gram107_run16.bind (run row5674Orientation.signs 2 0x70947093)) = box5674_12_gram107_run24 := by decide +kernel

private theorem box5674_12_gram107_run : box5674_12_gram106_left.bind (run row5674Orientation.signs 26 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184817476939173b073b062b932b291b430) = box5674_12_gram107_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184817476939173b073b062b932b291b430 box5674_12_gram107_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184 box5674_12_gram107_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x709470934091904174b84097b7969074b932b291 box5674_12_gram107_run16_eq (box5674_12_gram107_run24_eq)))

def box5674_12_gram107 : Tree 12 := .close 26 0x709470934091904174b84097b7969074b932b29140917490b43074b84097b796b396b184817476939173b073b062b932b291b430
private theorem box5674_12_gram107_checked : box5674_12_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram107_run (by decide +kernel)

private def box5674_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram106_right.bind (run row5674Orientation.signs 4 0x9041409790769074))).map Grid.toRows)
private def box5674_12_gram108_run0 : Option (Grid 12) := box5674_12_gram108_run0Rows.map Grid.ofRows
private theorem box5674_12_gram108_run0_eq : (box5674_12_gram106_right.bind (run row5674Orientation.signs 4 0x9041409790769074)) = box5674_12_gram108_run0 := by decide +kernel

private theorem box5674_12_gram108_run : box5674_12_gram106_right.bind (run row5674Orientation.signs 4 0x9041409790769074) = box5674_12_gram108_run0 :=
  box5674_12_gram108_run0_eq

def box5674_12_gram108 : Tree 12 := .close 4 0x9041409790769074
private theorem box5674_12_gram108_checked : box5674_12_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram106_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram108_run (by decide +kernel)

def box5674_12_gram106 : Tree 12 := .split 90 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b062b932b4302130321074b8b073b162b4302130b796b396b293b073b062b9323210b796b293b932213032107490213032104091213032967693b29371939063 7 9 (-49338460039981) box5674_12_gram107 box5674_12_gram108
private theorem box5674_12_gram106_checked : box5674_12_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram104_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram106_run box5674_12_gram106_left_eq box5674_12_gram106_right_eq box5674_12_gram107_checked box5674_12_gram108_checked

def box5674_12_gram104 : Tree 12 := .split 1 0x4391 3 9 (-158124953284842) box5674_12_gram105 box5674_12_gram106
private theorem box5674_12_gram104_checked : box5674_12_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram104_run box5674_12_gram104_left_eq box5674_12_gram104_right_eq box5674_12_gram105_checked box5674_12_gram106_checked

def box5674_12_gram94 : Tree 12 := .split 4 0xa397937676939073 1 9 (67567393683294) box5674_12_gram95 box5674_12_gram104
theorem box5674_12_gram94_checked : box5674_12_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram94_run box5674_12_gram94_left_eq box5674_12_gram94_right_eq box5674_12_gram95_checked box5674_12_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
