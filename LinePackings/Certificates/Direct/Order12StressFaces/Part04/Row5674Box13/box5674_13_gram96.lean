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
private def box5674_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram54_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073))).map Grid.toRows)
private def box5674_13_gram96_run0 : Option (Grid 12) := box5674_13_gram96_run0Rows.map Grid.ofRows
private theorem box5674_13_gram96_run0_eq : (box5674_13_gram54_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073)) = box5674_13_gram96_run0 := by decide +kernel

private theorem box5674_13_gram96_run : box5674_13_gram54_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073) = box5674_13_gram96_run0 :=
  box5674_13_gram96_run0_eq

private def box5674_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram96_run0 0 0 1 9 (68294863281353) false).map Grid.toRows)
private def box5674_13_gram96_left : Option (Grid 12) := box5674_13_gram96_leftRows.map Grid.ofRows
private theorem box5674_13_gram96_left_eq : splitChild? row5674Orientation.signs box5674_13_gram96_run0 0 0 1 9 (68294863281353) false = box5674_13_gram96_left := by decide +kernel

private def box5674_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram96_run0 0 0 1 9 (68294863281353) true).map Grid.toRows)
private def box5674_13_gram96_right : Option (Grid 12) := box5674_13_gram96_rightRows.map Grid.ofRows
private theorem box5674_13_gram96_right_eq : splitChild? row5674Orientation.signs box5674_13_gram96_run0 0 0 1 9 (68294863281353) true = box5674_13_gram96_right := by decide +kernel

private def box5674_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram96_left.bind (run row5674Orientation.signs 4 0xa173403171964391))).map Grid.toRows)
private def box5674_13_gram97_run0 : Option (Grid 12) := box5674_13_gram97_run0Rows.map Grid.ofRows
private theorem box5674_13_gram97_run0_eq : (box5674_13_gram96_left.bind (run row5674Orientation.signs 4 0xa173403171964391)) = box5674_13_gram97_run0 := by decide +kernel

private theorem box5674_13_gram97_run : box5674_13_gram96_left.bind (run row5674Orientation.signs 4 0xa173403171964391) = box5674_13_gram97_run0 :=
  box5674_13_gram97_run0_eq

private def box5674_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram97_run0 0 0 3 9 (-162881097871215) false).map Grid.toRows)
private def box5674_13_gram97_left : Option (Grid 12) := box5674_13_gram97_leftRows.map Grid.ofRows
private theorem box5674_13_gram97_left_eq : splitChild? row5674Orientation.signs box5674_13_gram97_run0 0 0 3 9 (-162881097871215) false = box5674_13_gram97_left := by decide +kernel

private def box5674_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram97_run0 0 0 3 9 (-162881097871215) true).map Grid.toRows)
private def box5674_13_gram97_right : Option (Grid 12) := box5674_13_gram97_rightRows.map Grid.ofRows
private theorem box5674_13_gram97_right_eq : splitChild? row5674Orientation.signs box5674_13_gram97_run0 0 0 3 9 (-162881097871215) true = box5674_13_gram97_right := by decide +kernel

private def box5674_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram97_left.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063))).map Grid.toRows)
private def box5674_13_gram98_run0 : Option (Grid 12) := box5674_13_gram98_run0Rows.map Grid.ofRows
private theorem box5674_13_gram98_run0_eq : (box5674_13_gram97_left.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063)) = box5674_13_gram98_run0 := by decide +kernel

private def box5674_13_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram98_run0.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7))).map Grid.toRows)
private def box5674_13_gram98_run8 : Option (Grid 12) := box5674_13_gram98_run8Rows.map Grid.ofRows
private theorem box5674_13_gram98_run8_eq : (box5674_13_gram98_run0.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7)) = box5674_13_gram98_run8 := by decide +kernel

private def box5674_13_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram98_run8.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a0976097))).map Grid.toRows)
private def box5674_13_gram98_run16 : Option (Grid 12) := box5674_13_gram98_run16Rows.map Grid.ofRows
private theorem box5674_13_gram98_run16_eq : (box5674_13_gram98_run8.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a0976097)) = box5674_13_gram98_run16 := by decide +kernel

private def box5674_13_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram98_run16.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092))).map Grid.toRows)
private def box5674_13_gram98_run24 : Option (Grid 12) := box5674_13_gram98_run24Rows.map Grid.ofRows
private theorem box5674_13_gram98_run24_eq : (box5674_13_gram98_run16.bind (run row5674Orientation.signs 8 0x975295a075a075907290a09750979076769370935092)) = box5674_13_gram98_run24 := by decide +kernel

private def box5674_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram98_run24.bind (run row5674Orientation.signs 3 0x975295a075a0))).map Grid.toRows)
private def box5674_13_gram98_run32 : Option (Grid 12) := box5674_13_gram98_run32Rows.map Grid.ofRows
private theorem box5674_13_gram98_run32_eq : (box5674_13_gram98_run24.bind (run row5674Orientation.signs 3 0x975295a075a0)) = box5674_13_gram98_run32 := by decide +kernel

private theorem box5674_13_gram98_run : box5674_13_gram97_left.bind (run row5674Orientation.signs 35 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063) = box5674_13_gram98_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063 box5674_13_gram98_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7 box5674_13_gram98_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a0976097 box5674_13_gram98_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x975295a075a075907290a09750979076769370935092 box5674_13_gram98_run24_eq (box5674_13_gram98_run32_eq))))

def box5674_13_gram98 : Tree 12 := .close 35 0x975295a075a075907290a09750979076769370935092926195a02190913061309310a097609790767693709397635062a091931065a7a6976097907676936093907397639063
private theorem box5674_13_gram98_checked : box5674_13_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram98_run (by decide +kernel)

private def box5674_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram97_right.bind (run row5674Orientation.signs 8 0x3210b796b9323261729021907693b2939063))).map Grid.toRows)
private def box5674_13_gram99_run0 : Option (Grid 12) := box5674_13_gram99_run0Rows.map Grid.ofRows
private theorem box5674_13_gram99_run0_eq : (box5674_13_gram97_right.bind (run row5674Orientation.signs 8 0x3210b796b9323261729021907693b2939063)) = box5674_13_gram99_run0 := by decide +kernel

private def box5674_13_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram99_run0.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_13_gram99_run8 : Option (Grid 12) := box5674_13_gram99_run8Rows.map Grid.ofRows
private theorem box5674_13_gram99_run8_eq : (box5674_13_gram99_run0.bind (run row5674Orientation.signs 1 0x3210)) = box5674_13_gram99_run8 := by decide +kernel

private theorem box5674_13_gram99_run : box5674_13_gram97_right.bind (run row5674Orientation.signs 9 0x3210b796b9323261729021907693b2939063) = box5674_13_gram99_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x3210b796b9323261729021907693b2939063 box5674_13_gram99_run0_eq (box5674_13_gram99_run8_eq)

private def box5674_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram99_run8 0 0 7 9 (-50342003818984) false).map Grid.toRows)
private def box5674_13_gram99_left : Option (Grid 12) := box5674_13_gram99_leftRows.map Grid.ofRows
private theorem box5674_13_gram99_left_eq : splitChild? row5674Orientation.signs box5674_13_gram99_run8 0 0 7 9 (-50342003818984) false = box5674_13_gram99_left := by decide +kernel

private def box5674_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram99_run8 0 0 7 9 (-50342003818984) true).map Grid.toRows)
private def box5674_13_gram99_right : Option (Grid 12) := box5674_13_gram99_rightRows.map Grid.ofRows
private theorem box5674_13_gram99_right_eq : splitChild? row5674Orientation.signs box5674_13_gram99_run8 0 0 7 9 (-50342003818984) true = box5674_13_gram99_right := by decide +kernel

private def box5674_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram99_left.bind (run row5674Orientation.signs 8 0xb276b073b796b396b932b276b796b9327693))).map Grid.toRows)
private def box5674_13_gram100_run0 : Option (Grid 12) := box5674_13_gram100_run0Rows.map Grid.ofRows
private theorem box5674_13_gram100_run0_eq : (box5674_13_gram99_left.bind (run row5674Orientation.signs 8 0xb276b073b796b396b932b276b796b9327693)) = box5674_13_gram100_run0 := by decide +kernel

private def box5674_13_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram100_run0.bind (run row5674Orientation.signs 1 0xb276))).map Grid.toRows)
private def box5674_13_gram100_run8 : Option (Grid 12) := box5674_13_gram100_run8Rows.map Grid.ofRows
private theorem box5674_13_gram100_run8_eq : (box5674_13_gram100_run0.bind (run row5674Orientation.signs 1 0xb276)) = box5674_13_gram100_run8 := by decide +kernel

private theorem box5674_13_gram100_run : box5674_13_gram99_left.bind (run row5674Orientation.signs 9 0xb276b073b796b396b932b276b796b9327693) = box5674_13_gram100_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb276b073b796b396b932b276b796b9327693 box5674_13_gram100_run0_eq (box5674_13_gram100_run8_eq)

private def box5674_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram100_run8 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5674_13_gram100_left : Option (Grid 12) := box5674_13_gram100_leftRows.map Grid.ofRows
private theorem box5674_13_gram100_left_eq : splitChild? row5674Orientation.signs box5674_13_gram100_run8 0 0 1 9 (47988577691840) false = box5674_13_gram100_left := by decide +kernel

private def box5674_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram100_run8 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5674_13_gram100_right : Option (Grid 12) := box5674_13_gram100_rightRows.map Grid.ofRows
private theorem box5674_13_gram100_right_eq : splitChild? row5674Orientation.signs box5674_13_gram100_run8 0 0 1 9 (47988577691840) true = box5674_13_gram100_right := by decide +kernel

private def box5674_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram100_left.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073b062b932769143914091926132612190))).map Grid.toRows)
private def box5674_13_gram101_run0 : Option (Grid 12) := box5674_13_gram101_run0Rows.map Grid.ofRows
private theorem box5674_13_gram101_run0_eq : (box5674_13_gram100_left.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073b062b932769143914091926132612190)) = box5674_13_gram101_run0 := by decide +kernel

private def box5674_13_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run0.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073))).map Grid.toRows)
private def box5674_13_gram101_run8 : Option (Grid 12) := box5674_13_gram101_run8Rows.map Grid.ofRows
private theorem box5674_13_gram101_run8_eq : (box5674_13_gram101_run0.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073)) = box5674_13_gram101_run8 := by decide +kernel

private def box5674_13_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run8.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b430))).map Grid.toRows)
private def box5674_13_gram101_run16 : Option (Grid 12) := box5674_13_gram101_run16Rows.map Grid.ofRows
private theorem box5674_13_gram101_run16_eq : (box5674_13_gram101_run8.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b430)) = box5674_13_gram101_run16 := by decide +kernel

private def box5674_13_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run16.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b932))).map Grid.toRows)
private def box5674_13_gram101_run24 : Option (Grid 12) := box5674_13_gram101_run24Rows.map Grid.ofRows
private theorem box5674_13_gram101_run24_eq : (box5674_13_gram101_run16.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b932)) = box5674_13_gram101_run24 := by decide +kernel

private def box5674_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run24.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197))).map Grid.toRows)
private def box5674_13_gram101_run32 : Option (Grid 12) := box5674_13_gram101_run32Rows.map Grid.ofRows
private theorem box5674_13_gram101_run32_eq : (box5674_13_gram101_run24.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197)) = box5674_13_gram101_run32 := by decide +kernel

private def box5674_13_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run32.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b9329261))).map Grid.toRows)
private def box5674_13_gram101_run40 : Option (Grid 12) := box5674_13_gram101_run40Rows.map Grid.ofRows
private theorem box5674_13_gram101_run40_eq : (box5674_13_gram101_run32.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b9329261)) = box5674_13_gram101_run40 := by decide +kernel

private def box5674_13_gram101_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run40.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796))).map Grid.toRows)
private def box5674_13_gram101_run48 : Option (Grid 12) := box5674_13_gram101_run48Rows.map Grid.ofRows
private theorem box5674_13_gram101_run48_eq : (box5674_13_gram101_run40.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796)) = box5674_13_gram101_run48 := by decide +kernel

private def box5674_13_gram101_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run48.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162))).map Grid.toRows)
private def box5674_13_gram101_run56 : Option (Grid 12) := box5674_13_gram101_run56Rows.map Grid.ofRows
private theorem box5674_13_gram101_run56_eq : (box5674_13_gram101_run48.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162)) = box5674_13_gram101_run56 := by decide +kernel

private def box5674_13_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run56.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097))).map Grid.toRows)
private def box5674_13_gram101_run64 : Option (Grid 12) := box5674_13_gram101_run64Rows.map Grid.ofRows
private theorem box5674_13_gram101_run64_eq : (box5674_13_gram101_run56.bind (run row5674Orientation.signs 8 0xb184b162b291b9619261b9212190b4304097)) = box5674_13_gram101_run64 := by decide +kernel

private def box5674_13_gram101_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram101_run64.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_13_gram101_run72 : Option (Grid 12) := box5674_13_gram101_run72Rows.map Grid.ofRows
private theorem box5674_13_gram101_run72_eq : (box5674_13_gram101_run64.bind (run row5674Orientation.signs 1 0xb184)) = box5674_13_gram101_run72 := by decide +kernel

private theorem box5674_13_gram101_run : box5674_13_gram100_left.bind (run row5674Orientation.signs 73 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073b062b932769143914091926132612190) = box5674_13_gram101_run72 :=
  run_from_eq row5674Orientation.signs 8 65 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073b062b932769143914091926132612190 box5674_13_gram101_run0_eq (run_from_eq row5674Orientation.signs 8 57 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073 box5674_13_gram101_run8_eq (run_from_eq row5674Orientation.signs 8 49 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b430 box5674_13_gram101_run16_eq (run_from_eq row5674Orientation.signs 8 41 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b932 box5674_13_gram101_run24_eq (run_from_eq row5674Orientation.signs 8 33 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197 box5674_13_gram101_run32_eq (run_from_eq row5674Orientation.signs 8 25 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b9329261 box5674_13_gram101_run40_eq (run_from_eq row5674Orientation.signs 8 17 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796 box5674_13_gram101_run48_eq (run_from_eq row5674Orientation.signs 8 9 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162 box5674_13_gram101_run56_eq (run_from_eq row5674Orientation.signs 8 1 0xb184b162b291b9619261b9212190b4304097 box5674_13_gram101_run64_eq (box5674_13_gram101_run72_eq)))))))))

def box5674_13_gram101 : Tree 12 := .close 73 0xb184b162b291b9619261b9212190b4304097b487b796b396b784b18481749074b162b062b932b2917431b430321074b8b796b3967196b1848174b073b062b93292613261743170312190b430321074b86197b796b3967196b2769076b073b062b9324091926132616031403172902190b43032106197b796b3967196b27690766073b062b932769143914091926132612190
private theorem box5674_13_gram101_checked : box5674_13_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram101_run (by decide +kernel)

private def box5674_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram100_right.bind (run row5674Orientation.signs 4 0xb430b06243914091))).map Grid.toRows)
private def box5674_13_gram102_run0 : Option (Grid 12) := box5674_13_gram102_run0Rows.map Grid.ofRows
private theorem box5674_13_gram102_run0_eq : (box5674_13_gram100_right.bind (run row5674Orientation.signs 4 0xb430b06243914091)) = box5674_13_gram102_run0 := by decide +kernel

private theorem box5674_13_gram102_run : box5674_13_gram100_right.bind (run row5674Orientation.signs 4 0xb430b06243914091) = box5674_13_gram102_run0 :=
  box5674_13_gram102_run0_eq

private def box5674_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram102_run0 0 0 3 9 (-146361499643500) false).map Grid.toRows)
private def box5674_13_gram102_left : Option (Grid 12) := box5674_13_gram102_leftRows.map Grid.ofRows
private theorem box5674_13_gram102_left_eq : splitChild? row5674Orientation.signs box5674_13_gram102_run0 0 0 3 9 (-146361499643500) false = box5674_13_gram102_left := by decide +kernel

private def box5674_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram102_run0 0 0 3 9 (-146361499643500) true).map Grid.toRows)
private def box5674_13_gram102_right : Option (Grid 12) := box5674_13_gram102_rightRows.map Grid.ofRows
private theorem box5674_13_gram102_right_eq : splitChild? row5674Orientation.signs box5674_13_gram102_run0 0 0 3 9 (-146361499643500) true = box5674_13_gram102_right := by decide +kernel

private def box5674_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram102_left.bind (run row5674Orientation.signs 8 0x709474b8b796b932409132612190b43061306097b3967693b293709390739063b932439140919031))).map Grid.toRows)
private def box5674_13_gram103_run0 : Option (Grid 12) := box5674_13_gram103_run0Rows.map Grid.ofRows
private theorem box5674_13_gram103_run0_eq : (box5674_13_gram102_left.bind (run row5674Orientation.signs 8 0x709474b8b796b932409132612190b43061306097b3967693b293709390739063b932439140919031)) = box5674_13_gram103_run0 := by decide +kernel

private def box5674_13_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram103_run0.bind (run row5674Orientation.signs 8 0x709474b8b796b932409132612190b43061306097b3967693))).map Grid.toRows)
private def box5674_13_gram103_run8 : Option (Grid 12) := box5674_13_gram103_run8Rows.map Grid.ofRows
private theorem box5674_13_gram103_run8_eq : (box5674_13_gram103_run0.bind (run row5674Orientation.signs 8 0x709474b8b796b932409132612190b43061306097b3967693)) = box5674_13_gram103_run8 := by decide +kernel

private def box5674_13_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram103_run8.bind (run row5674Orientation.signs 4 0x709474b8b796b932))).map Grid.toRows)
private def box5674_13_gram103_run16 : Option (Grid 12) := box5674_13_gram103_run16Rows.map Grid.ofRows
private theorem box5674_13_gram103_run16_eq : (box5674_13_gram103_run8.bind (run row5674Orientation.signs 4 0x709474b8b796b932)) = box5674_13_gram103_run16 := by decide +kernel

private theorem box5674_13_gram103_run : box5674_13_gram102_left.bind (run row5674Orientation.signs 20 0x709474b8b796b932409132612190b43061306097b3967693b293709390739063b932439140919031) = box5674_13_gram103_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x709474b8b796b932409132612190b43061306097b3967693b293709390739063b932439140919031 box5674_13_gram103_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x709474b8b796b932409132612190b43061306097b3967693 box5674_13_gram103_run8_eq (box5674_13_gram103_run16_eq))

def box5674_13_gram103 : Tree 12 := .close 20 0x709474b8b796b932409132612190b43061306097b3967693b293709390739063b932439140919031
private theorem box5674_13_gram103_checked : box5674_13_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram103_run (by decide +kernel)

private def box5674_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram102_right.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097b796b39632967693b29370939063b932))).map Grid.toRows)
private def box5674_13_gram104_run0 : Option (Grid 12) := box5674_13_gram104_run0Rows.map Grid.ofRows
private theorem box5674_13_gram104_run0_eq : (box5674_13_gram102_right.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097b796b39632967693b29370939063b932)) = box5674_13_gram104_run0 := by decide +kernel

private def box5674_13_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram104_run0.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097))).map Grid.toRows)
private def box5674_13_gram104_run8 : Option (Grid 12) := box5674_13_gram104_run8Rows.map Grid.ofRows
private theorem box5674_13_gram104_run8_eq : (box5674_13_gram104_run0.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097)) = box5674_13_gram104_run8 := by decide +kernel

private def box5674_13_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram104_run8.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b932))).map Grid.toRows)
private def box5674_13_gram104_run16 : Option (Grid 12) := box5674_13_gram104_run16Rows.map Grid.ofRows
private theorem box5674_13_gram104_run16_eq : (box5674_13_gram104_run8.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b932)) = box5674_13_gram104_run16 := by decide +kernel

private def box5674_13_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram104_run16.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b8))).map Grid.toRows)
private def box5674_13_gram104_run24 : Option (Grid 12) := box5674_13_gram104_run24Rows.map Grid.ofRows
private theorem box5674_13_gram104_run24_eq : (box5674_13_gram104_run16.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b8)) = box5674_13_gram104_run24 := by decide +kernel

private def box5674_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram104_run24.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074))).map Grid.toRows)
private def box5674_13_gram104_run32 : Option (Grid 12) := box5674_13_gram104_run32Rows.map Grid.ofRows
private theorem box5674_13_gram104_run32_eq : (box5674_13_gram104_run24.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074)) = box5674_13_gram104_run32 := by decide +kernel

private def box5674_13_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram104_run32.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b43042302130431042103210))).map Grid.toRows)
private def box5674_13_gram104_run40 : Option (Grid 12) := box5674_13_gram104_run40Rows.map Grid.ofRows
private theorem box5674_13_gram104_run40_eq : (box5674_13_gram104_run32.bind (run row5674Orientation.signs 8 0x72b57294b7849274429175907490b43042302130431042103210)) = box5674_13_gram104_run40 := by decide +kernel

private def box5674_13_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram104_run40.bind (run row5674Orientation.signs 5 0x72b57294b78492744291))).map Grid.toRows)
private def box5674_13_gram104_run48 : Option (Grid 12) := box5674_13_gram104_run48Rows.map Grid.ofRows
private theorem box5674_13_gram104_run48_eq : (box5674_13_gram104_run40.bind (run row5674Orientation.signs 5 0x72b57294b78492744291)) = box5674_13_gram104_run48 := by decide +kernel

private theorem box5674_13_gram104_run : box5674_13_gram102_right.bind (run row5674Orientation.signs 53 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097b796b39632967693b29370939063b932) = box5674_13_gram104_run48 :=
  run_from_eq row5674Orientation.signs 8 45 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097b796b39632967693b29370939063b932 box5674_13_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 37 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097 box5674_13_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 29 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b932 box5674_13_gram104_run16_eq (run_from_eq row5674Orientation.signs 8 21 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b8 box5674_13_gram104_run24_eq (run_from_eq row5674Orientation.signs 8 13 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074 box5674_13_gram104_run32_eq (run_from_eq row5674Orientation.signs 8 5 0x72b57294b7849274429175907490b43042302130431042103210 box5674_13_gram104_run40_eq (box5674_13_gram104_run48_eq))))))

def box5674_13_gram104 : Tree 12 := .close 53 0x72b57294b7849274429175907490b4304230213043104210321074b84097b487b39672a5a295b7849074b062b93295b07490b4302130321074b84097b796b396b293b073b0625062b93240917490b430213074b865a7a6976097b796b39632967693b29370939063b932
private theorem box5674_13_gram104_checked : box5674_13_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram104_run (by decide +kernel)

def box5674_13_gram102 : Tree 12 := .split 4 0xb430b06243914091 3 9 (-146361499643500) box5674_13_gram103 box5674_13_gram104
private theorem box5674_13_gram102_checked : box5674_13_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram100_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram102_run box5674_13_gram102_left_eq box5674_13_gram102_right_eq box5674_13_gram103_checked box5674_13_gram104_checked

def box5674_13_gram100 : Tree 12 := .split 9 0xb276b073b796b396b932b276b796b9327693 1 9 (47988577691840) box5674_13_gram101 box5674_13_gram102
private theorem box5674_13_gram100_checked : box5674_13_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram100_run box5674_13_gram100_left_eq box5674_13_gram100_right_eq box5674_13_gram101_checked box5674_13_gram102_checked

private def box5674_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram99_right.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196b2769176907690736073716376917290))).map Grid.toRows)
private def box5674_13_gram105_run0 : Option (Grid 12) := box5674_13_gram105_run0Rows.map Grid.ofRows
private theorem box5674_13_gram105_run0_eq : (box5674_13_gram99_right.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196b2769176907690736073716376917290)) = box5674_13_gram105_run0 := by decide +kernel

private def box5674_13_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram105_run0.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196))).map Grid.toRows)
private def box5674_13_gram105_run8 : Option (Grid 12) := box5674_13_gram105_run8Rows.map Grid.ofRows
private theorem box5674_13_gram105_run8_eq : (box5674_13_gram105_run0.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196)) = box5674_13_gram105_run8 := by decide +kernel

private def box5674_13_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram105_run8.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b93243914091))).map Grid.toRows)
private def box5674_13_gram105_run16 : Option (Grid 12) := box5674_13_gram105_run16Rows.map Grid.ofRows
private theorem box5674_13_gram105_run16_eq : (box5674_13_gram105_run8.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b93243914091)) = box5674_13_gram105_run16 := by decide +kernel

private def box5674_13_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram105_run16.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196))).map Grid.toRows)
private def box5674_13_gram105_run24 : Option (Grid 12) := box5674_13_gram105_run24Rows.map Grid.ofRows
private theorem box5674_13_gram105_run24_eq : (box5674_13_gram105_run16.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196)) = box5674_13_gram105_run24 := by decide +kernel

private def box5674_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram105_run24.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8))).map Grid.toRows)
private def box5674_13_gram105_run32 : Option (Grid 12) := box5674_13_gram105_run32Rows.map Grid.ofRows
private theorem box5674_13_gram105_run32_eq : (box5674_13_gram105_run24.bind (run row5674Orientation.signs 8 0x9074904170314031431074b840977490b43074b8)) = box5674_13_gram105_run32 := by decide +kernel

private def box5674_13_gram105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram105_run32.bind (run row5674Orientation.signs 2 0x90749041))).map Grid.toRows)
private def box5674_13_gram105_run40 : Option (Grid 12) := box5674_13_gram105_run40Rows.map Grid.ofRows
private theorem box5674_13_gram105_run40_eq : (box5674_13_gram105_run32.bind (run row5674Orientation.signs 2 0x90749041)) = box5674_13_gram105_run40 := by decide +kernel

private theorem box5674_13_gram105_run : box5674_13_gram99_right.bind (run row5674Orientation.signs 42 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196b2769176907690736073716376917290) = box5674_13_gram105_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196b2769176907690736073716376917290 box5674_13_gram105_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196 box5674_13_gram105_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b93243914091 box5674_13_gram105_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196 box5674_13_gram105_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x9074904170314031431074b840977490b43074b8 box5674_13_gram105_run32_eq (box5674_13_gram105_run40_eq)))))

def box5674_13_gram105 : Tree 12 := .close 42 0x9074904170314031431074b840977490b43074b8b796b396b062b932b4303210b3967196b27692769176b073b062b9324391409132617031729021906197b79672967196b2769176907690736073716376917290
private theorem box5674_13_gram105_checked : box5674_13_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram105_run (by decide +kernel)

def box5674_13_gram99 : Tree 12 := .split 9 0x3210b796b9323261729021907693b2939063 7 9 (-50342003818984) box5674_13_gram100 box5674_13_gram105
private theorem box5674_13_gram99_checked : box5674_13_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram99_run box5674_13_gram99_left_eq box5674_13_gram99_right_eq box5674_13_gram100_checked box5674_13_gram105_checked

def box5674_13_gram97 : Tree 12 := .split 4 0xa173403171964391 3 9 (-162881097871215) box5674_13_gram98 box5674_13_gram99
private theorem box5674_13_gram97_checked : box5674_13_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram97_run box5674_13_gram97_left_eq box5674_13_gram97_right_eq box5674_13_gram98_checked box5674_13_gram99_checked

private def box5674_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram96_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_13_gram106_run0 : Option (Grid 12) := box5674_13_gram106_run0Rows.map Grid.ofRows
private theorem box5674_13_gram106_run0_eq : (box5674_13_gram96_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_13_gram106_run0 := by decide +kernel

private theorem box5674_13_gram106_run : box5674_13_gram96_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_13_gram106_run0 :=
  box5674_13_gram106_run0_eq

private def box5674_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram106_run0 0 0 3 9 (-158205802443895) false).map Grid.toRows)
private def box5674_13_gram106_left : Option (Grid 12) := box5674_13_gram106_leftRows.map Grid.ofRows
private theorem box5674_13_gram106_left_eq : splitChild? row5674Orientation.signs box5674_13_gram106_run0 0 0 3 9 (-158205802443895) false = box5674_13_gram106_left := by decide +kernel

private def box5674_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram106_run0 0 0 3 9 (-158205802443895) true).map Grid.toRows)
private def box5674_13_gram106_right : Option (Grid 12) := box5674_13_gram106_rightRows.map Grid.ofRows
private theorem box5674_13_gram106_right_eq : splitChild? row5674Orientation.signs box5674_13_gram106_run0 0 0 3 9 (-158205802443895) true = box5674_13_gram106_right := by decide +kernel

private def box5674_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram106_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram107_run0 : Option (Grid 12) := box5674_13_gram107_run0Rows.map Grid.ofRows
private theorem box5674_13_gram107_run0_eq : (box5674_13_gram106_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram107_run0 := by decide +kernel

private theorem box5674_13_gram107_run : box5674_13_gram106_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram107_run0 :=
  box5674_13_gram107_run0_eq

def box5674_13_gram107 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram107_checked : box5674_13_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram107_run (by decide +kernel)

private def box5674_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram106_right.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b9327490213032104091213032967693b29371939063))).map Grid.toRows)
private def box5674_13_gram108_run0 : Option (Grid 12) := box5674_13_gram108_run0Rows.map Grid.ofRows
private theorem box5674_13_gram108_run0_eq : (box5674_13_gram106_right.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b9327490213032104091213032967693b29371939063)) = box5674_13_gram108_run0 := by decide +kernel

private def box5674_13_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run0.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b93274902130))).map Grid.toRows)
private def box5674_13_gram108_run8 : Option (Grid 12) := box5674_13_gram108_run8Rows.map Grid.ofRows
private theorem box5674_13_gram108_run8_eq : (box5674_13_gram108_run0.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b93274902130)) = box5674_13_gram108_run8 := by decide +kernel

private def box5674_13_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run8.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210))).map Grid.toRows)
private def box5674_13_gram108_run16 : Option (Grid 12) := box5674_13_gram108_run16Rows.map Grid.ofRows
private theorem box5674_13_gram108_run16_eq : (box5674_13_gram108_run8.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210)) = box5674_13_gram108_run16 := by decide +kernel

private def box5674_13_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run16.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b43021303210))).map Grid.toRows)
private def box5674_13_gram108_run24 : Option (Grid 12) := box5674_13_gram108_run24Rows.map Grid.ofRows
private theorem box5674_13_gram108_run24_eq : (box5674_13_gram108_run16.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b43021303210)) = box5674_13_gram108_run24 := by decide +kernel

private def box5674_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run24.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184))).map Grid.toRows)
private def box5674_13_gram108_run32 : Option (Grid 12) := box5674_13_gram108_run32Rows.map Grid.ofRows
private theorem box5674_13_gram108_run32_eq : (box5674_13_gram108_run24.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184)) = box5674_13_gram108_run32 := by decide +kernel

private def box5674_13_gram108_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run32.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073))).map Grid.toRows)
private def box5674_13_gram108_run40 : Option (Grid 12) := box5674_13_gram108_run40Rows.map Grid.ofRows
private theorem box5674_13_gram108_run40_eq : (box5674_13_gram108_run32.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073)) = box5674_13_gram108_run40 := by decide +kernel

private def box5674_13_gram108_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run40.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b430))).map Grid.toRows)
private def box5674_13_gram108_run48 : Option (Grid 12) := box5674_13_gram108_run48Rows.map Grid.ofRows
private theorem box5674_13_gram108_run48_eq : (box5674_13_gram108_run40.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b430)) = box5674_13_gram108_run48 := by decide +kernel

private def box5674_13_gram108_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run48.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796))).map Grid.toRows)
private def box5674_13_gram108_run56 : Option (Grid 12) := box5674_13_gram108_run56Rows.map Grid.ofRows
private theorem box5674_13_gram108_run56_eq : (box5674_13_gram108_run48.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796)) = box5674_13_gram108_run56 := by decide +kernel

private def box5674_13_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run56.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174))).map Grid.toRows)
private def box5674_13_gram108_run64 : Option (Grid 12) := box5674_13_gram108_run64Rows.map Grid.ofRows
private theorem box5674_13_gram108_run64_eq : (box5674_13_gram108_run56.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174)) = box5674_13_gram108_run64 := by decide +kernel

private def box5674_13_gram108_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run64.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062))).map Grid.toRows)
private def box5674_13_gram108_run72 : Option (Grid 12) := box5674_13_gram108_run72Rows.map Grid.ofRows
private theorem box5674_13_gram108_run72_eq : (box5674_13_gram108_run64.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062)) = box5674_13_gram108_run72 := by decide +kernel

private def box5674_13_gram108_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run72.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291))).map Grid.toRows)
private def box5674_13_gram108_run80 : Option (Grid 12) := box5674_13_gram108_run80Rows.map Grid.ofRows
private theorem box5674_13_gram108_run80_eq : (box5674_13_gram108_run72.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291)) = box5674_13_gram108_run80 := by decide +kernel

private def box5674_13_gram108_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run80.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8))).map Grid.toRows)
private def box5674_13_gram108_run88 : Option (Grid 12) := box5674_13_gram108_run88Rows.map Grid.ofRows
private theorem box5674_13_gram108_run88_eq : (box5674_13_gram108_run80.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8)) = box5674_13_gram108_run88 := by decide +kernel

private def box5674_13_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_run88.bind (run row5674Orientation.signs 3 0x74b8b796b396))).map Grid.toRows)
private def box5674_13_gram108_run96 : Option (Grid 12) := box5674_13_gram108_run96Rows.map Grid.ofRows
private theorem box5674_13_gram108_run96_eq : (box5674_13_gram108_run88.bind (run row5674Orientation.signs 3 0x74b8b796b396)) = box5674_13_gram108_run96 := by decide +kernel

private theorem box5674_13_gram108_run : box5674_13_gram106_right.bind (run row5674Orientation.signs 99 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b9327490213032104091213032967693b29371939063) = box5674_13_gram108_run96 :=
  run_from_eq row5674Orientation.signs 8 91 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b9327490213032104091213032967693b29371939063 box5674_13_gram108_run0_eq (run_from_eq row5674Orientation.signs 8 83 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b93274902130 box5674_13_gram108_run8_eq (run_from_eq row5674Orientation.signs 8 75 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210 box5674_13_gram108_run16_eq (run_from_eq row5674Orientation.signs 8 67 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b43021303210 box5674_13_gram108_run24_eq (run_from_eq row5674Orientation.signs 8 59 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184 box5674_13_gram108_run32_eq (run_from_eq row5674Orientation.signs 8 51 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073 box5674_13_gram108_run40_eq (run_from_eq row5674Orientation.signs 8 43 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b430 box5674_13_gram108_run48_eq (run_from_eq row5674Orientation.signs 8 35 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796 box5674_13_gram108_run56_eq (run_from_eq row5674Orientation.signs 8 27 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174 box5674_13_gram108_run64_eq (run_from_eq row5674Orientation.signs 8 19 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062 box5674_13_gram108_run72_eq (run_from_eq row5674Orientation.signs 8 11 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291 box5674_13_gram108_run80_eq (run_from_eq row5674Orientation.signs 8 3 0x74b8b796b396b1848174b073b062b932b291b43074b8 box5674_13_gram108_run88_eq (box5674_13_gram108_run96_eq))))))))))))

private def box5674_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram108_run96 0 0 7 9 (-50342003818984) false).map Grid.toRows)
private def box5674_13_gram108_left : Option (Grid 12) := box5674_13_gram108_leftRows.map Grid.ofRows
private theorem box5674_13_gram108_left_eq : splitChild? row5674Orientation.signs box5674_13_gram108_run96 0 0 7 9 (-50342003818984) false = box5674_13_gram108_left := by decide +kernel

private def box5674_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram108_run96 0 0 7 9 (-50342003818984) true).map Grid.toRows)
private def box5674_13_gram108_right : Option (Grid 12) := box5674_13_gram108_rightRows.map Grid.ofRows
private theorem box5674_13_gram108_right_eq : splitChild? row5674Orientation.signs box5674_13_gram108_run96 0 0 7 9 (-50342003818984) true = box5674_13_gram108_right := by decide +kernel

private def box5674_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_left.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184817476939173b073b062b932b291b430))).map Grid.toRows)
private def box5674_13_gram109_run0 : Option (Grid 12) := box5674_13_gram109_run0Rows.map Grid.ofRows
private theorem box5674_13_gram109_run0_eq : (box5674_13_gram108_left.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184817476939173b073b062b932b291b430)) = box5674_13_gram109_run0 := by decide +kernel

private def box5674_13_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram109_run0.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184))).map Grid.toRows)
private def box5674_13_gram109_run8 : Option (Grid 12) := box5674_13_gram109_run8Rows.map Grid.ofRows
private theorem box5674_13_gram109_run8_eq : (box5674_13_gram109_run0.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184)) = box5674_13_gram109_run8 := by decide +kernel

private def box5674_13_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram109_run8.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b932))).map Grid.toRows)
private def box5674_13_gram109_run16 : Option (Grid 12) := box5674_13_gram109_run16Rows.map Grid.ofRows
private theorem box5674_13_gram109_run16_eq : (box5674_13_gram109_run8.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b932)) = box5674_13_gram109_run16 := by decide +kernel

private def box5674_13_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram109_run16.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097))).map Grid.toRows)
private def box5674_13_gram109_run24 : Option (Grid 12) := box5674_13_gram109_run24Rows.map Grid.ofRows
private theorem box5674_13_gram109_run24_eq : (box5674_13_gram109_run16.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097)) = box5674_13_gram109_run24 := by decide +kernel

private def box5674_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram109_run24.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b291))).map Grid.toRows)
private def box5674_13_gram109_run32 : Option (Grid 12) := box5674_13_gram109_run32Rows.map Grid.ofRows
private theorem box5674_13_gram109_run32_eq : (box5674_13_gram109_run24.bind (run row5674Orientation.signs 8 0x4210409721b67094b18481747093b291)) = box5674_13_gram109_run32 := by decide +kernel

private theorem box5674_13_gram109_run : box5674_13_gram108_left.bind (run row5674Orientation.signs 40 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184817476939173b073b062b932b291b430) = box5674_13_gram109_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184817476939173b073b062b932b291b430 box5674_13_gram109_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184 box5674_13_gram109_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b932 box5674_13_gram109_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097 box5674_13_gram109_run24_eq (box5674_13_gram109_run32_eq))))

def box5674_13_gram109 : Tree 12 := .close 40 0x4210409721b67094b18481747093b29142914091904174904290b43074b84097b796b396b18481749074b073b062b9324391b2914091b43074b8b796b396b184817476939173b073b062b932b291b430
private theorem box5674_13_gram109_checked : box5674_13_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram108_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram109_run (by decide +kernel)

private def box5674_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram108_right.bind (run row5674Orientation.signs 5 0x90414097907690747693))).map Grid.toRows)
private def box5674_13_gram110_run0 : Option (Grid 12) := box5674_13_gram110_run0Rows.map Grid.ofRows
private theorem box5674_13_gram110_run0_eq : (box5674_13_gram108_right.bind (run row5674Orientation.signs 5 0x90414097907690747693)) = box5674_13_gram110_run0 := by decide +kernel

private theorem box5674_13_gram110_run : box5674_13_gram108_right.bind (run row5674Orientation.signs 5 0x90414097907690747693) = box5674_13_gram110_run0 :=
  box5674_13_gram110_run0_eq

def box5674_13_gram110 : Tree 12 := .close 5 0x90414097907690747693
private theorem box5674_13_gram110_checked : box5674_13_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram108_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram110_run (by decide +kernel)

def box5674_13_gram108 : Tree 12 := .split 99 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b162b062b932b4302130321074b8b796b396b293b932b43021303210b073b062b796b396b293b9327490213032104091213032967693b29371939063 7 9 (-50342003818984) box5674_13_gram109 box5674_13_gram110
private theorem box5674_13_gram108_checked : box5674_13_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram108_run box5674_13_gram108_left_eq box5674_13_gram108_right_eq box5674_13_gram109_checked box5674_13_gram110_checked

def box5674_13_gram106 : Tree 12 := .split 1 0x4391 3 9 (-158205802443895) box5674_13_gram107 box5674_13_gram108
private theorem box5674_13_gram106_checked : box5674_13_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram106_run box5674_13_gram106_left_eq box5674_13_gram106_right_eq box5674_13_gram107_checked box5674_13_gram108_checked

def box5674_13_gram96 : Tree 12 := .split 6 0x93767693a397937676939073 1 9 (68294863281353) box5674_13_gram97 box5674_13_gram106
theorem box5674_13_gram96_checked : box5674_13_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram96_run box5674_13_gram96_left_eq box5674_13_gram96_right_eq box5674_13_gram97_checked box5674_13_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
