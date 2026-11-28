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
private def box5674_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram66_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073))).map Grid.toRows)
private def box5674_11_gram98_run0 : Option (Grid 12) := box5674_11_gram98_run0Rows.map Grid.ofRows
private theorem box5674_11_gram98_run0_eq : (box5674_11_gram66_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073)) = box5674_11_gram98_run0 := by decide +kernel

private theorem box5674_11_gram98_run : box5674_11_gram66_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073) = box5674_11_gram98_run0 :=
  box5674_11_gram98_run0_eq

private def box5674_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram98_run0 0 0 1 9 (66840863519282) false).map Grid.toRows)
private def box5674_11_gram98_left : Option (Grid 12) := box5674_11_gram98_leftRows.map Grid.ofRows
private theorem box5674_11_gram98_left_eq : splitChild? row5674Orientation.signs box5674_11_gram98_run0 0 0 1 9 (66840863519282) false = box5674_11_gram98_left := by decide +kernel

private def box5674_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram98_run0 0 0 1 9 (66840863519282) true).map Grid.toRows)
private def box5674_11_gram98_right : Option (Grid 12) := box5674_11_gram98_rightRows.map Grid.ofRows
private theorem box5674_11_gram98_right_eq : splitChild? row5674Orientation.signs box5674_11_gram98_run0 0 0 1 9 (66840863519282) true = box5674_11_gram98_right := by decide +kernel

private def box5674_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram98_left.bind (run row5674Orientation.signs 4 0xa173403171964391))).map Grid.toRows)
private def box5674_11_gram99_run0 : Option (Grid 12) := box5674_11_gram99_run0Rows.map Grid.ofRows
private theorem box5674_11_gram99_run0_eq : (box5674_11_gram98_left.bind (run row5674Orientation.signs 4 0xa173403171964391)) = box5674_11_gram99_run0 := by decide +kernel

private theorem box5674_11_gram99_run : box5674_11_gram98_left.bind (run row5674Orientation.signs 4 0xa173403171964391) = box5674_11_gram99_run0 :=
  box5674_11_gram99_run0_eq

private def box5674_11_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram99_run0 0 0 3 9 (-161792147143167) false).map Grid.toRows)
private def box5674_11_gram99_left : Option (Grid 12) := box5674_11_gram99_leftRows.map Grid.ofRows
private theorem box5674_11_gram99_left_eq : splitChild? row5674Orientation.signs box5674_11_gram99_run0 0 0 3 9 (-161792147143167) false = box5674_11_gram99_left := by decide +kernel

private def box5674_11_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram99_run0 0 0 3 9 (-161792147143167) true).map Grid.toRows)
private def box5674_11_gram99_right : Option (Grid 12) := box5674_11_gram99_rightRows.map Grid.ofRows
private theorem box5674_11_gram99_right_eq : splitChild? row5674Orientation.signs box5674_11_gram99_run0 0 0 3 9 (-161792147143167) true = box5674_11_gram99_right := by decide +kernel

private def box5674_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram99_left.bind (run row5674Orientation.signs 8 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a09121909130931065a7a697609790767693907397639063))).map Grid.toRows)
private def box5674_11_gram100_run0 : Option (Grid 12) := box5674_11_gram100_run0Rows.map Grid.ofRows
private theorem box5674_11_gram100_run0_eq : (box5674_11_gram99_left.bind (run row5674Orientation.signs 8 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a09121909130931065a7a697609790767693907397639063)) = box5674_11_gram100_run0 := by decide +kernel

private def box5674_11_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram100_run0.bind (run row5674Orientation.signs 8 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a091219091309310))).map Grid.toRows)
private def box5674_11_gram100_run8 : Option (Grid 12) := box5674_11_gram100_run8Rows.map Grid.ofRows
private theorem box5674_11_gram100_run8_eq : (box5674_11_gram100_run0.bind (run row5674Orientation.signs 8 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a091219091309310)) = box5674_11_gram100_run8 := by decide +kernel

private def box5674_11_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram100_run8.bind (run row5674Orientation.signs 8 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a0979076))).map Grid.toRows)
private def box5674_11_gram100_run16 : Option (Grid 12) := box5674_11_gram100_run16Rows.map Grid.ofRows
private theorem box5674_11_gram100_run16_eq : (box5674_11_gram100_run8.bind (run row5674Orientation.signs 8 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a0979076)) = box5674_11_gram100_run16 := by decide +kernel

private def box5674_11_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram100_run16.bind (run row5674Orientation.signs 8 0x95a0957075606520a097609750979076709397635092))).map Grid.toRows)
private def box5674_11_gram100_run24 : Option (Grid 12) := box5674_11_gram100_run24Rows.map Grid.ofRows
private theorem box5674_11_gram100_run24_eq : (box5674_11_gram100_run16.bind (run row5674Orientation.signs 8 0x95a0957075606520a097609750979076709397635092)) = box5674_11_gram100_run24 := by decide +kernel

private def box5674_11_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram100_run24.bind (run row5674Orientation.signs 3 0x95a095707560))).map Grid.toRows)
private def box5674_11_gram100_run32 : Option (Grid 12) := box5674_11_gram100_run32Rows.map Grid.ofRows
private theorem box5674_11_gram100_run32_eq : (box5674_11_gram100_run24.bind (run row5674Orientation.signs 3 0x95a095707560)) = box5674_11_gram100_run32 := by decide +kernel

private theorem box5674_11_gram100_run : box5674_11_gram99_left.bind (run row5674Orientation.signs 35 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a09121909130931065a7a697609790767693907397639063) = box5674_11_gram100_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a09121909130931065a7a697609790767693907397639063 box5674_11_gram100_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a091219091309310 box5674_11_gram100_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a0979076 box5674_11_gram100_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x95a0957075606520a097609750979076709397635092 box5674_11_gram100_run24_eq (box5674_11_gram100_run32_eq))))

def box5674_11_gram100 : Tree 12 := .close 35 0x95a0957075606520a0976097509790767093976350927691926195a0913061309310a09790767093976350627691a09121909130931065a7a697609790767693907397639063
private theorem box5674_11_gram100_checked : box5674_11_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram99_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram100_run (by decide +kernel)

private def box5674_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram99_right.bind (run row5674Orientation.signs 7 0x321032617290219076939063b932))).map Grid.toRows)
private def box5674_11_gram101_run0 : Option (Grid 12) := box5674_11_gram101_run0Rows.map Grid.ofRows
private theorem box5674_11_gram101_run0_eq : (box5674_11_gram99_right.bind (run row5674Orientation.signs 7 0x321032617290219076939063b932)) = box5674_11_gram101_run0 := by decide +kernel

private theorem box5674_11_gram101_run : box5674_11_gram99_right.bind (run row5674Orientation.signs 7 0x321032617290219076939063b932) = box5674_11_gram101_run0 :=
  box5674_11_gram101_run0_eq

private def box5674_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram101_run0 0 0 7 9 (-48336613357175) false).map Grid.toRows)
private def box5674_11_gram101_left : Option (Grid 12) := box5674_11_gram101_leftRows.map Grid.ofRows
private theorem box5674_11_gram101_left_eq : splitChild? row5674Orientation.signs box5674_11_gram101_run0 0 0 7 9 (-48336613357175) false = box5674_11_gram101_left := by decide +kernel

private def box5674_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram101_run0 0 0 7 9 (-48336613357175) true).map Grid.toRows)
private def box5674_11_gram101_right : Option (Grid 12) := box5674_11_gram101_rightRows.map Grid.ofRows
private theorem box5674_11_gram101_right_eq : splitChild? row5674Orientation.signs box5674_11_gram101_run0 0 0 7 9 (-48336613357175) true = box5674_11_gram101_right := by decide +kernel

private def box5674_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram101_left.bind (run row5674Orientation.signs 8 0xb073b796b396b276b932b796b276b932b796b276b932b796b276b932b79671967693))).map Grid.toRows)
private def box5674_11_gram102_run0 : Option (Grid 12) := box5674_11_gram102_run0Rows.map Grid.ofRows
private theorem box5674_11_gram102_run0_eq : (box5674_11_gram101_left.bind (run row5674Orientation.signs 8 0xb073b796b396b276b932b796b276b932b796b276b932b796b276b932b79671967693)) = box5674_11_gram102_run0 := by decide +kernel

private def box5674_11_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram102_run0.bind (run row5674Orientation.signs 8 0xb073b796b396b276b932b796b276b932b796))).map Grid.toRows)
private def box5674_11_gram102_run8 : Option (Grid 12) := box5674_11_gram102_run8Rows.map Grid.ofRows
private theorem box5674_11_gram102_run8_eq : (box5674_11_gram102_run0.bind (run row5674Orientation.signs 8 0xb073b796b396b276b932b796b276b932b796)) = box5674_11_gram102_run8 := by decide +kernel

private def box5674_11_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram102_run8.bind (run row5674Orientation.signs 1 0xb073))).map Grid.toRows)
private def box5674_11_gram102_run16 : Option (Grid 12) := box5674_11_gram102_run16Rows.map Grid.ofRows
private theorem box5674_11_gram102_run16_eq : (box5674_11_gram102_run8.bind (run row5674Orientation.signs 1 0xb073)) = box5674_11_gram102_run16 := by decide +kernel

private theorem box5674_11_gram102_run : box5674_11_gram101_left.bind (run row5674Orientation.signs 17 0xb073b796b396b276b932b796b276b932b796b276b932b796b276b932b79671967693) = box5674_11_gram102_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb073b796b396b276b932b796b276b932b796b276b932b796b276b932b79671967693 box5674_11_gram102_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb073b796b396b276b932b796b276b932b796 box5674_11_gram102_run8_eq (box5674_11_gram102_run16_eq))

private def box5674_11_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram102_run16 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5674_11_gram102_left : Option (Grid 12) := box5674_11_gram102_leftRows.map Grid.ofRows
private theorem box5674_11_gram102_left_eq : splitChild? row5674Orientation.signs box5674_11_gram102_run16 0 0 1 9 (46168416962190) false = box5674_11_gram102_left := by decide +kernel

private def box5674_11_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram102_run16 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5674_11_gram102_right : Option (Grid 12) := box5674_11_gram102_rightRows.map Grid.ofRows
private theorem box5674_11_gram102_right_eq : splitChild? row5674Orientation.signs box5674_11_gram102_run16 0 0 1 9 (46168416962190) true = box5674_11_gram102_right := by decide +kernel

private def box5674_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram102_left.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796b2769076b062b9327691439192612190))).map Grid.toRows)
private def box5674_11_gram103_run0 : Option (Grid 12) := box5674_11_gram103_run0Rows.map Grid.ofRows
private theorem box5674_11_gram103_run0_eq : (box5674_11_gram102_left.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796b2769076b062b9327691439192612190)) = box5674_11_gram103_run0 := by decide +kernel

private def box5674_11_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram103_run0.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796))).map Grid.toRows)
private def box5674_11_gram103_run8 : Option (Grid 12) := box5674_11_gram103_run8Rows.map Grid.ofRows
private theorem box5674_11_gram103_run8_eq : (box5674_11_gram103_run0.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796)) = box5674_11_gram103_run8 := by decide +kernel

private def box5674_11_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram103_run8.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b93240919261))).map Grid.toRows)
private def box5674_11_gram103_run16 : Option (Grid 12) := box5674_11_gram103_run16Rows.map Grid.ofRows
private theorem box5674_11_gram103_run16_eq : (box5674_11_gram103_run8.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b93240919261)) = box5674_11_gram103_run16 := by decide +kernel

private def box5674_11_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram103_run16.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796))).map Grid.toRows)
private def box5674_11_gram103_run24 : Option (Grid 12) := box5674_11_gram103_run24Rows.map Grid.ofRows
private theorem box5674_11_gram103_run24_eq : (box5674_11_gram103_run16.bind (run row5674Orientation.signs 8 0x321021b6b276b1848174326172902190b43074b86197b796)) = box5674_11_gram103_run24 := by decide +kernel

private def box5674_11_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram103_run24.bind (run row5674Orientation.signs 4 0x321021b6b276b184))).map Grid.toRows)
private def box5674_11_gram103_run32 : Option (Grid 12) := box5674_11_gram103_run32Rows.map Grid.ofRows
private theorem box5674_11_gram103_run32_eq : (box5674_11_gram103_run24.bind (run row5674Orientation.signs 4 0x321021b6b276b184)) = box5674_11_gram103_run32 := by decide +kernel

private theorem box5674_11_gram103_run : box5674_11_gram102_left.bind (run row5674Orientation.signs 36 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796b2769076b062b9327691439192612190) = box5674_11_gram103_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796b2769076b062b9327691439192612190 box5674_11_gram103_run0_eq (run_from_eq row5674Orientation.signs 8 20 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796 box5674_11_gram103_run8_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b93240919261 box5674_11_gram103_run16_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b276b1848174326172902190b43074b86197b796 box5674_11_gram103_run24_eq (box5674_11_gram103_run32_eq))))

def box5674_11_gram103 : Tree 12 := .close 36 0x321021b6b276b1848174326172902190b43074b86197b796b39671969076b073b062b932409192613261603140312190b43032106197b796b2769076b062b9327691439192612190
private theorem box5674_11_gram103_checked : box5674_11_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram103_run (by decide +kernel)

private def box5674_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram102_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097b184817474b87490b430b06243914091))).map Grid.toRows)
private def box5674_11_gram104_run0 : Option (Grid 12) := box5674_11_gram104_run0Rows.map Grid.ofRows
private theorem box5674_11_gram104_run0_eq : (box5674_11_gram102_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097b184817474b87490b430b06243914091)) = box5674_11_gram104_run0 := by decide +kernel

private def box5674_11_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram104_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097))).map Grid.toRows)
private def box5674_11_gram104_run8 : Option (Grid 12) := box5674_11_gram104_run8Rows.map Grid.ofRows
private theorem box5674_11_gram104_run8_eq : (box5674_11_gram104_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097)) = box5674_11_gram104_run8 := by decide +kernel

private def box5674_11_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram104_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b84097b031b43074b8))).map Grid.toRows)
private def box5674_11_gram104_run16 : Option (Grid 12) := box5674_11_gram104_run16Rows.map Grid.ofRows
private theorem box5674_11_gram104_run16_eq : (box5674_11_gram104_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b84097b031b43074b8)) = box5674_11_gram104_run16 := by decide +kernel

private def box5674_11_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram104_run16.bind (run row5674Orientation.signs 2 0x321021b6))).map Grid.toRows)
private def box5674_11_gram104_run24 : Option (Grid 12) := box5674_11_gram104_run24Rows.map Grid.ofRows
private theorem box5674_11_gram104_run24_eq : (box5674_11_gram104_run16.bind (run row5674Orientation.signs 2 0x321021b6)) = box5674_11_gram104_run24 := by decide +kernel

private theorem box5674_11_gram104_run : box5674_11_gram102_right.bind (run row5674Orientation.signs 26 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097b184817474b87490b430b06243914091) = box5674_11_gram104_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097b184817474b87490b430b06243914091 box5674_11_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097 box5674_11_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x321021b6b1848174b43074b84097b031b43074b8 box5674_11_gram104_run16_eq (box5674_11_gram104_run24_eq)))

def box5674_11_gram104 : Tree 12 := .close 26 0x321021b6b1848174b43074b84097b031b43074b8b396b184b162b062b932b291b4304097b184817474b87490b430b06243914091
private theorem box5674_11_gram104_checked : box5674_11_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram102_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram104_run (by decide +kernel)

def box5674_11_gram102 : Tree 12 := .split 17 0xb073b796b396b276b932b796b276b932b796b276b932b796b276b932b79671967693 1 9 (46168416962190) box5674_11_gram103 box5674_11_gram104
private theorem box5674_11_gram102_checked : box5674_11_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram101_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram102_run box5674_11_gram102_left_eq box5674_11_gram102_right_eq box5674_11_gram103_checked box5674_11_gram104_checked

private def box5674_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram101_right.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097b7967196b27691769073716376917290))).map Grid.toRows)
private def box5674_11_gram105_run0 : Option (Grid 12) := box5674_11_gram105_run0Rows.map Grid.ofRows
private theorem box5674_11_gram105_run0_eq : (box5674_11_gram101_right.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097b7967196b27691769073716376917290)) = box5674_11_gram105_run0 := by decide +kernel

private def box5674_11_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram105_run0.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097))).map Grid.toRows)
private def box5674_11_gram105_run8 : Option (Grid 12) := box5674_11_gram105_run8Rows.map Grid.ofRows
private theorem box5674_11_gram105_run8_eq : (box5674_11_gram105_run0.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097)) = box5674_11_gram105_run8 := by decide +kernel

private def box5674_11_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram105_run8.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b9324391))).map Grid.toRows)
private def box5674_11_gram105_run16 : Option (Grid 12) := box5674_11_gram105_run16Rows.map Grid.ofRows
private theorem box5674_11_gram105_run16_eq : (box5674_11_gram105_run8.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b9324391)) = box5674_11_gram105_run16 := by decide +kernel

private def box5674_11_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram105_run16.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396))).map Grid.toRows)
private def box5674_11_gram105_run24 : Option (Grid 12) := box5674_11_gram105_run24Rows.map Grid.ofRows
private theorem box5674_11_gram105_run24_eq : (box5674_11_gram105_run16.bind (run row5674Orientation.signs 8 0x74b8b796b932326174902190b4303210b396)) = box5674_11_gram105_run24 := by decide +kernel

private def box5674_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram105_run24.bind (run row5674Orientation.signs 1 0x74b8))).map Grid.toRows)
private def box5674_11_gram105_run32 : Option (Grid 12) := box5674_11_gram105_run32Rows.map Grid.ofRows
private theorem box5674_11_gram105_run32_eq : (box5674_11_gram105_run24.bind (run row5674Orientation.signs 1 0x74b8)) = box5674_11_gram105_run32 := by decide +kernel

private theorem box5674_11_gram105_run : box5674_11_gram101_right.bind (run row5674Orientation.signs 33 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097b7967196b27691769073716376917290) = box5674_11_gram105_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097b7967196b27691769073716376917290 box5674_11_gram105_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097 box5674_11_gram105_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b9324391 box5674_11_gram105_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x74b8b796b932326174902190b4303210b396 box5674_11_gram105_run24_eq (box5674_11_gram105_run32_eq))))

def box5674_11_gram105 : Tree 12 := .close 33 0x74b8b796b932326174902190b4303210b396b2769276907672a5b073b062b93243914091a261703172902190a69761976097b7967196b27691769073716376917290
private theorem box5674_11_gram105_checked : box5674_11_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram105_run (by decide +kernel)

def box5674_11_gram101 : Tree 12 := .split 7 0x321032617290219076939063b932 7 9 (-48336613357175) box5674_11_gram102 box5674_11_gram105
private theorem box5674_11_gram101_checked : box5674_11_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram99_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram101_run box5674_11_gram101_left_eq box5674_11_gram101_right_eq box5674_11_gram102_checked box5674_11_gram105_checked

def box5674_11_gram99 : Tree 12 := .split 4 0xa173403171964391 3 9 (-161792147143167) box5674_11_gram100 box5674_11_gram101
private theorem box5674_11_gram99_checked : box5674_11_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram98_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram99_run box5674_11_gram99_left_eq box5674_11_gram99_right_eq box5674_11_gram100_checked box5674_11_gram101_checked

private def box5674_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram98_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_11_gram106_run0 : Option (Grid 12) := box5674_11_gram106_run0Rows.map Grid.ofRows
private theorem box5674_11_gram106_run0_eq : (box5674_11_gram98_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_11_gram106_run0 := by decide +kernel

private theorem box5674_11_gram106_run : box5674_11_gram98_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_11_gram106_run0 :=
  box5674_11_gram106_run0_eq

private def box5674_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram106_run0 0 0 3 9 (-158046032461182) false).map Grid.toRows)
private def box5674_11_gram106_left : Option (Grid 12) := box5674_11_gram106_leftRows.map Grid.ofRows
private theorem box5674_11_gram106_left_eq : splitChild? row5674Orientation.signs box5674_11_gram106_run0 0 0 3 9 (-158046032461182) false = box5674_11_gram106_left := by decide +kernel

private def box5674_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram106_run0 0 0 3 9 (-158046032461182) true).map Grid.toRows)
private def box5674_11_gram106_right : Option (Grid 12) := box5674_11_gram106_rightRows.map Grid.ofRows
private theorem box5674_11_gram106_right_eq : splitChild? row5674Orientation.signs box5674_11_gram106_run0 0 0 3 9 (-158046032461182) true = box5674_11_gram106_right := by decide +kernel

private def box5674_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram106_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram107_run0 : Option (Grid 12) := box5674_11_gram107_run0Rows.map Grid.ofRows
private theorem box5674_11_gram107_run0_eq : (box5674_11_gram106_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram107_run0 := by decide +kernel

private theorem box5674_11_gram107_run : box5674_11_gram106_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram107_run0 :=
  box5674_11_gram107_run0_eq

def box5674_11_gram107 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram107_checked : box5674_11_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram107_run (by decide +kernel)

private def box5674_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram106_right.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b93221303210b293409121303296769371939063))).map Grid.toRows)
private def box5674_11_gram108_run0 : Option (Grid 12) := box5674_11_gram108_run0Rows.map Grid.ofRows
private theorem box5674_11_gram108_run0_eq : (box5674_11_gram106_right.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b93221303210b293409121303296769371939063)) = box5674_11_gram108_run0 := by decide +kernel

private def box5674_11_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run0.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b9322130))).map Grid.toRows)
private def box5674_11_gram108_run8 : Option (Grid 12) := box5674_11_gram108_run8Rows.map Grid.ofRows
private theorem box5674_11_gram108_run8_eq : (box5674_11_gram108_run0.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b9322130)) = box5674_11_gram108_run8 := by decide +kernel

private def box5674_11_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run8.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073))).map Grid.toRows)
private def box5674_11_gram108_run16 : Option (Grid 12) := box5674_11_gram108_run16Rows.map Grid.ofRows
private theorem box5674_11_gram108_run16_eq : (box5674_11_gram108_run8.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073)) = box5674_11_gram108_run16 := by decide +kernel

private def box5674_11_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run16.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062))).map Grid.toRows)
private def box5674_11_gram108_run24 : Option (Grid 12) := box5674_11_gram108_run24Rows.map Grid.ofRows
private theorem box5674_11_gram108_run24_eq : (box5674_11_gram108_run16.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062)) = box5674_11_gram108_run24 := by decide +kernel

private def box5674_11_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run24.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b430))).map Grid.toRows)
private def box5674_11_gram108_run32 : Option (Grid 12) := box5674_11_gram108_run32Rows.map Grid.ofRows
private theorem box5674_11_gram108_run32_eq : (box5674_11_gram108_run24.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b430)) = box5674_11_gram108_run32 := by decide +kernel

private def box5674_11_gram108_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run32.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396))).map Grid.toRows)
private def box5674_11_gram108_run40 : Option (Grid 12) := box5674_11_gram108_run40Rows.map Grid.ofRows
private theorem box5674_11_gram108_run40_eq : (box5674_11_gram108_run32.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396)) = box5674_11_gram108_run40 := by decide +kernel

private def box5674_11_gram108_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run40.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932))).map Grid.toRows)
private def box5674_11_gram108_run48 : Option (Grid 12) := box5674_11_gram108_run48Rows.map Grid.ofRows
private theorem box5674_11_gram108_run48_eq : (box5674_11_gram108_run40.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932)) = box5674_11_gram108_run48 := by decide +kernel

private def box5674_11_gram108_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run48.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b430))).map Grid.toRows)
private def box5674_11_gram108_run56 : Option (Grid 12) := box5674_11_gram108_run56Rows.map Grid.ofRows
private theorem box5674_11_gram108_run56_eq : (box5674_11_gram108_run48.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b430)) = box5674_11_gram108_run56 := by decide +kernel

private def box5674_11_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run56.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396))).map Grid.toRows)
private def box5674_11_gram108_run64 : Option (Grid 12) := box5674_11_gram108_run64Rows.map Grid.ofRows
private theorem box5674_11_gram108_run64_eq : (box5674_11_gram108_run56.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396)) = box5674_11_gram108_run64 := by decide +kernel

private def box5674_11_gram108_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run64.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062))).map Grid.toRows)
private def box5674_11_gram108_run72 : Option (Grid 12) := box5674_11_gram108_run72Rows.map Grid.ofRows
private theorem box5674_11_gram108_run72_eq : (box5674_11_gram108_run64.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062)) = box5674_11_gram108_run72 := by decide +kernel

private def box5674_11_gram108_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run72.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b430))).map Grid.toRows)
private def box5674_11_gram108_run80 : Option (Grid 12) := box5674_11_gram108_run80Rows.map Grid.ofRows
private theorem box5674_11_gram108_run80_eq : (box5674_11_gram108_run72.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b430)) = box5674_11_gram108_run80 := by decide +kernel

private def box5674_11_gram108_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run80.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b184))).map Grid.toRows)
private def box5674_11_gram108_run88 : Option (Grid 12) := box5674_11_gram108_run88Rows.map Grid.ofRows
private theorem box5674_11_gram108_run88_eq : (box5674_11_gram108_run80.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b184)) = box5674_11_gram108_run88 := by decide +kernel

private def box5674_11_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run88.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b2914091))).map Grid.toRows)
private def box5674_11_gram108_run96 : Option (Grid 12) := box5674_11_gram108_run96Rows.map Grid.ofRows
private theorem box5674_11_gram108_run96_eq : (box5674_11_gram108_run88.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932b2914091)) = box5674_11_gram108_run96 := by decide +kernel

private def box5674_11_gram108_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram108_run96.bind (run row5674Orientation.signs 4 0x9074709340919041))).map Grid.toRows)
private def box5674_11_gram108_run104 : Option (Grid 12) := box5674_11_gram108_run104Rows.map Grid.ofRows
private theorem box5674_11_gram108_run104_eq : (box5674_11_gram108_run96.bind (run row5674Orientation.signs 4 0x9074709340919041)) = box5674_11_gram108_run104 := by decide +kernel

private theorem box5674_11_gram108_run : box5674_11_gram106_right.bind (run row5674Orientation.signs 108 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b93221303210b293409121303296769371939063) = box5674_11_gram108_run104 :=
  run_from_eq row5674Orientation.signs 8 100 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b93221303210b293409121303296769371939063 box5674_11_gram108_run0_eq (run_from_eq row5674Orientation.signs 8 92 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b9322130 box5674_11_gram108_run8_eq (run_from_eq row5674Orientation.signs 8 84 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073 box5674_11_gram108_run16_eq (run_from_eq row5674Orientation.signs 8 76 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062 box5674_11_gram108_run24_eq (run_from_eq row5674Orientation.signs 8 68 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b430 box5674_11_gram108_run32_eq (run_from_eq row5674Orientation.signs 8 60 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396 box5674_11_gram108_run40_eq (run_from_eq row5674Orientation.signs 8 52 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932 box5674_11_gram108_run48_eq (run_from_eq row5674Orientation.signs 8 44 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b430 box5674_11_gram108_run56_eq (run_from_eq row5674Orientation.signs 8 36 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396 box5674_11_gram108_run64_eq (run_from_eq row5674Orientation.signs 8 28 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062 box5674_11_gram108_run72_eq (run_from_eq row5674Orientation.signs 8 20 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b430 box5674_11_gram108_run80_eq (run_from_eq row5674Orientation.signs 8 12 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b184 box5674_11_gram108_run88_eq (run_from_eq row5674Orientation.signs 8 4 0x9074709340919041749074b84097b7969074b932b2914091 box5674_11_gram108_run96_eq (box5674_11_gram108_run104_eq)))))))))))))

def box5674_11_gram108 : Tree 12 := .close 108 0x9074709340919041749074b84097b7969074b932b291409190417490b43074b84097b796b396b18481749074b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b073b062b932b2917490b43074b84097b796b396b1848174b062b932b2917490b430321074b84097b796b396b1848174b073b162b062b9327490b4302130321074b8b796b396b293b073b062b932b43021303210b796b396b293b073b062b93221303210b796b293b93221303210b293409121303296769371939063
private theorem box5674_11_gram108_checked : box5674_11_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram108_run (by decide +kernel)

def box5674_11_gram106 : Tree 12 := .split 1 0x4391 3 9 (-158046032461182) box5674_11_gram107 box5674_11_gram108
private theorem box5674_11_gram106_checked : box5674_11_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram106_run box5674_11_gram106_left_eq box5674_11_gram106_right_eq box5674_11_gram107_checked box5674_11_gram108_checked

def box5674_11_gram98 : Tree 12 := .split 6 0x93767693a397937676939073 1 9 (66840863519282) box5674_11_gram99 box5674_11_gram106
theorem box5674_11_gram98_checked : box5674_11_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram98_run box5674_11_gram98_left_eq box5674_11_gram98_right_eq box5674_11_gram99_checked box5674_11_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
