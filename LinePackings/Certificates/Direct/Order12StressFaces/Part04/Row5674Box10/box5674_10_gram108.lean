module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram72_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073))).map Grid.toRows)
private def box5674_10_gram108_run0 : Option (Grid 12) := box5674_10_gram108_run0Rows.map Grid.ofRows
private theorem box5674_10_gram108_run0_eq : (box5674_10_gram72_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073)) = box5674_10_gram108_run0 := by decide +kernel

private theorem box5674_10_gram108_run : box5674_10_gram72_right.bind (run row5674Orientation.signs 6 0x93767693a397937676939073) = box5674_10_gram108_run0 :=
  box5674_10_gram108_run0_eq

private def box5674_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram108_run0 0 0 1 9 (66115196030450) false).map Grid.toRows)
private def box5674_10_gram108_left : Option (Grid 12) := box5674_10_gram108_leftRows.map Grid.ofRows
private theorem box5674_10_gram108_left_eq : splitChild? row5674Orientation.signs box5674_10_gram108_run0 0 0 1 9 (66115196030450) false = box5674_10_gram108_left := by decide +kernel

private def box5674_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram108_run0 0 0 1 9 (66115196030450) true).map Grid.toRows)
private def box5674_10_gram108_right : Option (Grid 12) := box5674_10_gram108_rightRows.map Grid.ofRows
private theorem box5674_10_gram108_right_eq : splitChild? row5674Orientation.signs box5674_10_gram108_run0 0 0 1 9 (66115196030450) true = box5674_10_gram108_right := by decide +kernel

private def box5674_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram108_left.bind (run row5674Orientation.signs 4 0xa173403171964391))).map Grid.toRows)
private def box5674_10_gram109_run0 : Option (Grid 12) := box5674_10_gram109_run0Rows.map Grid.ofRows
private theorem box5674_10_gram109_run0_eq : (box5674_10_gram108_left.bind (run row5674Orientation.signs 4 0xa173403171964391)) = box5674_10_gram109_run0 := by decide +kernel

private theorem box5674_10_gram109_run : box5674_10_gram108_left.bind (run row5674Orientation.signs 4 0xa173403171964391) = box5674_10_gram109_run0 :=
  box5674_10_gram109_run0_eq

private def box5674_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram109_run0 0 0 3 9 (-161249750188815) false).map Grid.toRows)
private def box5674_10_gram109_left : Option (Grid 12) := box5674_10_gram109_leftRows.map Grid.ofRows
private theorem box5674_10_gram109_left_eq : splitChild? row5674Orientation.signs box5674_10_gram109_run0 0 0 3 9 (-161249750188815) false = box5674_10_gram109_left := by decide +kernel

private def box5674_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram109_run0 0 0 3 9 (-161249750188815) true).map Grid.toRows)
private def box5674_10_gram109_right : Option (Grid 12) := box5674_10_gram109_rightRows.map Grid.ofRows
private theorem box5674_10_gram109_right_eq : splitChild? row5674Orientation.signs box5674_10_gram109_run0 0 0 3 9 (-161249750188815) true = box5674_10_gram109_right := by decide +kernel

private def box5674_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram109_left.bind (run row5674Orientation.signs 8 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a69760977096907676936093907397639063))).map Grid.toRows)
private def box5674_10_gram110_run0 : Option (Grid 12) := box5674_10_gram110_run0Rows.map Grid.ofRows
private theorem box5674_10_gram110_run0_eq : (box5674_10_gram109_left.bind (run row5674Orientation.signs 8 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a69760977096907676936093907397639063)) = box5674_10_gram110_run0 := by decide +kernel

private def box5674_10_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram110_run0.bind (run row5674Orientation.signs 8 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a697))).map Grid.toRows)
private def box5674_10_gram110_run8 : Option (Grid 12) := box5674_10_gram110_run8Rows.map Grid.ofRows
private theorem box5674_10_gram110_run8_eq : (box5674_10_gram110_run0.bind (run row5674Orientation.signs 8 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a697)) = box5674_10_gram110_run8 := by decide +kernel

private def box5674_10_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram110_run8.bind (run row5674Orientation.signs 8 0x97505092926195a0219091306130a09790767093))).map Grid.toRows)
private def box5674_10_gram110_run16 : Option (Grid 12) := box5674_10_gram110_run16Rows.map Grid.ofRows
private theorem box5674_10_gram110_run16_eq : (box5674_10_gram110_run8.bind (run row5674Orientation.signs 8 0x97505092926195a0219091306130a09790767093)) = box5674_10_gram110_run16 := by decide +kernel

private def box5674_10_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram110_run16.bind (run row5674Orientation.signs 2 0x97505092))).map Grid.toRows)
private def box5674_10_gram110_run24 : Option (Grid 12) := box5674_10_gram110_run24Rows.map Grid.ofRows
private theorem box5674_10_gram110_run24_eq : (box5674_10_gram110_run16.bind (run row5674Orientation.signs 2 0x97505092)) = box5674_10_gram110_run24 := by decide +kernel

private theorem box5674_10_gram110_run : box5674_10_gram109_left.bind (run row5674Orientation.signs 26 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a69760977096907676936093907397639063) = box5674_10_gram110_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a69760977096907676936093907397639063 box5674_10_gram110_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a697 box5674_10_gram110_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x97505092926195a0219091306130a09790767093 box5674_10_gram110_run16_eq (box5674_10_gram110_run24_eq)))

def box5674_10_gram110 : Tree 12 := .close 26 0x97505092926195a0219091306130a09790767093976350627691a0919130931065a7a69760977096907676936093907397639063
private theorem box5674_10_gram110_checked : box5674_10_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram110_run (by decide +kernel)

private def box5674_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram109_right.bind (run row5674Orientation.signs 8 0xb073b062b396b276b796b93232107691729021907693b2939063))).map Grid.toRows)
private def box5674_10_gram111_run0 : Option (Grid 12) := box5674_10_gram111_run0Rows.map Grid.ofRows
private theorem box5674_10_gram111_run0_eq : (box5674_10_gram109_right.bind (run row5674Orientation.signs 8 0xb073b062b396b276b796b93232107691729021907693b2939063)) = box5674_10_gram111_run0 := by decide +kernel

private def box5674_10_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram111_run0.bind (run row5674Orientation.signs 5 0xb073b062b396b276b796))).map Grid.toRows)
private def box5674_10_gram111_run8 : Option (Grid 12) := box5674_10_gram111_run8Rows.map Grid.ofRows
private theorem box5674_10_gram111_run8_eq : (box5674_10_gram111_run0.bind (run row5674Orientation.signs 5 0xb073b062b396b276b796)) = box5674_10_gram111_run8 := by decide +kernel

private theorem box5674_10_gram111_run : box5674_10_gram109_right.bind (run row5674Orientation.signs 13 0xb073b062b396b276b796b93232107691729021907693b2939063) = box5674_10_gram111_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xb073b062b396b276b796b93232107691729021907693b2939063 box5674_10_gram111_run0_eq (box5674_10_gram111_run8_eq)

private def box5674_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram111_run8 0 0 7 9 (-47336463770566) false).map Grid.toRows)
private def box5674_10_gram111_left : Option (Grid 12) := box5674_10_gram111_leftRows.map Grid.ofRows
private theorem box5674_10_gram111_left_eq : splitChild? row5674Orientation.signs box5674_10_gram111_run8 0 0 7 9 (-47336463770566) false = box5674_10_gram111_left := by decide +kernel

private def box5674_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram111_run8 0 0 7 9 (-47336463770566) true).map Grid.toRows)
private def box5674_10_gram111_right : Option (Grid 12) := box5674_10_gram111_rightRows.map Grid.ofRows
private theorem box5674_10_gram111_right_eq : splitChild? row5674Orientation.signs box5674_10_gram111_run8 0 0 7 9 (-47336463770566) true = box5674_10_gram111_right := by decide +kernel

private def box5674_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram111_left.bind (run row5674Orientation.signs 6 0xb073b062b276b79671967693))).map Grid.toRows)
private def box5674_10_gram112_run0 : Option (Grid 12) := box5674_10_gram112_run0Rows.map Grid.ofRows
private theorem box5674_10_gram112_run0_eq : (box5674_10_gram111_left.bind (run row5674Orientation.signs 6 0xb073b062b276b79671967693)) = box5674_10_gram112_run0 := by decide +kernel

private theorem box5674_10_gram112_run : box5674_10_gram111_left.bind (run row5674Orientation.signs 6 0xb073b062b276b79671967693) = box5674_10_gram112_run0 :=
  box5674_10_gram112_run0_eq

private def box5674_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram112_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5674_10_gram112_left : Option (Grid 12) := box5674_10_gram112_leftRows.map Grid.ofRows
private theorem box5674_10_gram112_left_eq : splitChild? row5674Orientation.signs box5674_10_gram112_run0 0 0 1 9 (45260457447350) false = box5674_10_gram112_left := by decide +kernel

private def box5674_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram112_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5674_10_gram112_right : Option (Grid 12) := box5674_10_gram112_rightRows.map Grid.ofRows
private theorem box5674_10_gram112_right_eq : splitChild? row5674Orientation.signs box5674_10_gram112_run0 0 0 1 9 (45260457447350) true = box5674_10_gram112_right := by decide +kernel

private def box5674_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram112_left.bind (run row5674Orientation.signs 8 0x72a5a29575907290907695a25062a29192616031219065a7a697a1976197719691769076a2957691))).map Grid.toRows)
private def box5674_10_gram113_run0 : Option (Grid 12) := box5674_10_gram113_run0Rows.map Grid.ofRows
private theorem box5674_10_gram113_run0_eq : (box5674_10_gram112_left.bind (run row5674Orientation.signs 8 0x72a5a29575907290907695a25062a29192616031219065a7a697a1976197719691769076a2957691)) = box5674_10_gram113_run0 := by decide +kernel

private def box5674_10_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram113_run0.bind (run row5674Orientation.signs 8 0x72a5a29575907290907695a25062a29192616031219065a7))).map Grid.toRows)
private def box5674_10_gram113_run8 : Option (Grid 12) := box5674_10_gram113_run8Rows.map Grid.ofRows
private theorem box5674_10_gram113_run8_eq : (box5674_10_gram113_run0.bind (run row5674Orientation.signs 8 0x72a5a29575907290907695a25062a29192616031219065a7)) = box5674_10_gram113_run8 := by decide +kernel

private def box5674_10_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram113_run8.bind (run row5674Orientation.signs 4 0x72a5a29575907290))).map Grid.toRows)
private def box5674_10_gram113_run16 : Option (Grid 12) := box5674_10_gram113_run16Rows.map Grid.ofRows
private theorem box5674_10_gram113_run16_eq : (box5674_10_gram113_run8.bind (run row5674Orientation.signs 4 0x72a5a29575907290)) = box5674_10_gram113_run16 := by decide +kernel

private theorem box5674_10_gram113_run : box5674_10_gram112_left.bind (run row5674Orientation.signs 20 0x72a5a29575907290907695a25062a29192616031219065a7a697a1976197719691769076a2957691) = box5674_10_gram113_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x72a5a29575907290907695a25062a29192616031219065a7a697a1976197719691769076a2957691 box5674_10_gram113_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a29575907290907695a25062a29192616031219065a7 box5674_10_gram113_run8_eq (box5674_10_gram113_run16_eq))

def box5674_10_gram113 : Tree 12 := .close 20 0x72a5a29575907290907695a25062a29192616031219065a7a697a1976197719691769076a2957691
private theorem box5674_10_gram113_checked : box5674_10_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram113_run (by decide +kernel)

private def box5674_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram112_right.bind (run row5674Orientation.signs 8 0x312021b6b184b2913261b43043104097b184817474b87490b43043914091))).map Grid.toRows)
private def box5674_10_gram114_run0 : Option (Grid 12) := box5674_10_gram114_run0Rows.map Grid.ofRows
private theorem box5674_10_gram114_run0_eq : (box5674_10_gram112_right.bind (run row5674Orientation.signs 8 0x312021b6b184b2913261b43043104097b184817474b87490b43043914091)) = box5674_10_gram114_run0 := by decide +kernel

private def box5674_10_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram114_run0.bind (run row5674Orientation.signs 7 0x312021b6b184b2913261b4304310))).map Grid.toRows)
private def box5674_10_gram114_run8 : Option (Grid 12) := box5674_10_gram114_run8Rows.map Grid.ofRows
private theorem box5674_10_gram114_run8_eq : (box5674_10_gram114_run0.bind (run row5674Orientation.signs 7 0x312021b6b184b2913261b4304310)) = box5674_10_gram114_run8 := by decide +kernel

private theorem box5674_10_gram114_run : box5674_10_gram112_right.bind (run row5674Orientation.signs 15 0x312021b6b184b2913261b43043104097b184817474b87490b43043914091) = box5674_10_gram114_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x312021b6b184b2913261b43043104097b184817474b87490b43043914091 box5674_10_gram114_run0_eq (box5674_10_gram114_run8_eq)

def box5674_10_gram114 : Tree 12 := .close 15 0x312021b6b184b2913261b43043104097b184817474b87490b43043914091
private theorem box5674_10_gram114_checked : box5674_10_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram114_run (by decide +kernel)

def box5674_10_gram112 : Tree 12 := .split 6 0xb073b062b276b79671967693 1 9 (45260457447350) box5674_10_gram113 box5674_10_gram114
private theorem box5674_10_gram112_checked : box5674_10_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram111_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram112_run box5674_10_gram112_left_eq box5674_10_gram112_right_eq box5674_10_gram113_checked box5674_10_gram114_checked

private def box5674_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram111_right.bind (run row5674Orientation.signs 8 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b7967196b27691769076907376917290b430))).map Grid.toRows)
private def box5674_10_gram115_run0 : Option (Grid 12) := box5674_10_gram115_run0Rows.map Grid.ofRows
private theorem box5674_10_gram115_run0_eq : (box5674_10_gram111_right.bind (run row5674Orientation.signs 8 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b7967196b27691769076907376917290b430)) = box5674_10_gram115_run0 := by decide +kernel

private def box5674_10_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram115_run0.bind (run row5674Orientation.signs 8 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b796))).map Grid.toRows)
private def box5674_10_gram115_run8 : Option (Grid 12) := box5674_10_gram115_run8Rows.map Grid.ofRows
private theorem box5674_10_gram115_run8_eq : (box5674_10_gram115_run0.bind (run row5674Orientation.signs 8 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b796)) = box5674_10_gram115_run8 := by decide +kernel

private def box5674_10_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram115_run8.bind (run row5674Orientation.signs 8 0xb78474917490b43074b8b487b7967196b073b062))).map Grid.toRows)
private def box5674_10_gram115_run16 : Option (Grid 12) := box5674_10_gram115_run16Rows.map Grid.ofRows
private theorem box5674_10_gram115_run16_eq : (box5674_10_gram115_run8.bind (run row5674Orientation.signs 8 0xb78474917490b43074b8b487b7967196b073b062)) = box5674_10_gram115_run16 := by decide +kernel

private def box5674_10_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram115_run16.bind (run row5674Orientation.signs 2 0xb7847491))).map Grid.toRows)
private def box5674_10_gram115_run24 : Option (Grid 12) := box5674_10_gram115_run24Rows.map Grid.ofRows
private theorem box5674_10_gram115_run24_eq : (box5674_10_gram115_run16.bind (run row5674Orientation.signs 2 0xb7847491)) = box5674_10_gram115_run24 := by decide +kernel

private theorem box5674_10_gram115_run : box5674_10_gram111_right.bind (run row5674Orientation.signs 26 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b7967196b27691769076907376917290b430) = box5674_10_gram115_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b7967196b27691769076907376917290b430 box5674_10_gram115_run0_eq (run_from_eq row5674Orientation.signs 8 10 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b796 box5674_10_gram115_run8_eq (run_from_eq row5674Orientation.signs 8 2 0xb78474917490b43074b8b487b7967196b073b062 box5674_10_gram115_run16_eq (box5674_10_gram115_run24_eq)))

def box5674_10_gram115 : Tree 12 := .close 26 0xb78474917490b43074b8b487b7967196b073b062b932439140913261743174b86197b7967196b27691769076907376917290b430
private theorem box5674_10_gram115_checked : box5674_10_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram111_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram115_run (by decide +kernel)

def box5674_10_gram111 : Tree 12 := .split 13 0xb073b062b396b276b796b93232107691729021907693b2939063 7 9 (-47336463770566) box5674_10_gram112 box5674_10_gram115
private theorem box5674_10_gram111_checked : box5674_10_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram109_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram111_run box5674_10_gram111_left_eq box5674_10_gram111_right_eq box5674_10_gram112_checked box5674_10_gram115_checked

def box5674_10_gram109 : Tree 12 := .split 4 0xa173403171964391 3 9 (-161249750188815) box5674_10_gram110 box5674_10_gram111
private theorem box5674_10_gram109_checked : box5674_10_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram108_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram109_run box5674_10_gram109_left_eq box5674_10_gram109_right_eq box5674_10_gram110_checked box5674_10_gram111_checked

private def box5674_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram108_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_10_gram116_run0 : Option (Grid 12) := box5674_10_gram116_run0Rows.map Grid.ofRows
private theorem box5674_10_gram116_run0_eq : (box5674_10_gram108_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_10_gram116_run0 := by decide +kernel

private theorem box5674_10_gram116_run : box5674_10_gram108_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_10_gram116_run0 :=
  box5674_10_gram116_run0_eq

private def box5674_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram116_run0 0 0 3 9 (-157968853261097) false).map Grid.toRows)
private def box5674_10_gram116_left : Option (Grid 12) := box5674_10_gram116_leftRows.map Grid.ofRows
private theorem box5674_10_gram116_left_eq : splitChild? row5674Orientation.signs box5674_10_gram116_run0 0 0 3 9 (-157968853261097) false = box5674_10_gram116_left := by decide +kernel

private def box5674_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram116_run0 0 0 3 9 (-157968853261097) true).map Grid.toRows)
private def box5674_10_gram116_right : Option (Grid 12) := box5674_10_gram116_rightRows.map Grid.ofRows
private theorem box5674_10_gram116_right_eq : splitChild? row5674Orientation.signs box5674_10_gram116_run0 0 0 3 9 (-157968853261097) true = box5674_10_gram116_right := by decide +kernel

private def box5674_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram116_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram117_run0 : Option (Grid 12) := box5674_10_gram117_run0Rows.map Grid.ofRows
private theorem box5674_10_gram117_run0_eq : (box5674_10_gram116_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram117_run0 := by decide +kernel

private theorem box5674_10_gram117_run : box5674_10_gram116_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram117_run0 :=
  box5674_10_gram117_run0_eq

def box5674_10_gram117 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram117_checked : box5674_10_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram116_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram117_run (by decide +kernel)

private def box5674_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram116_right.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b93240912130b79632967693b29371939063b932))).map Grid.toRows)
private def box5674_10_gram118_run0 : Option (Grid 12) := box5674_10_gram118_run0Rows.map Grid.ofRows
private theorem box5674_10_gram118_run0_eq : (box5674_10_gram116_right.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b93240912130b79632967693b29371939063b932)) = box5674_10_gram118_run0 := by decide +kernel

private def box5674_10_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run0.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b9324091))).map Grid.toRows)
private def box5674_10_gram118_run8 : Option (Grid 12) := box5674_10_gram118_run8Rows.map Grid.ofRows
private theorem box5674_10_gram118_run8_eq : (box5674_10_gram118_run0.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b9324091)) = box5674_10_gram118_run8 := by decide +kernel

private def box5674_10_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run8.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b4302130))).map Grid.toRows)
private def box5674_10_gram118_run16 : Option (Grid 12) := box5674_10_gram118_run16Rows.map Grid.ofRows
private theorem box5674_10_gram118_run16_eq : (box5674_10_gram118_run8.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b4302130)) = box5674_10_gram118_run16 := by decide +kernel

private def box5674_10_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run16.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8))).map Grid.toRows)
private def box5674_10_gram118_run24 : Option (Grid 12) := box5674_10_gram118_run24Rows.map Grid.ofRows
private theorem box5674_10_gram118_run24_eq : (box5674_10_gram118_run16.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8)) = box5674_10_gram118_run24 := by decide +kernel

private def box5674_10_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run24.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396))).map Grid.toRows)
private def box5674_10_gram118_run32 : Option (Grid 12) := box5674_10_gram118_run32Rows.map Grid.ofRows
private theorem box5674_10_gram118_run32_eq : (box5674_10_gram118_run24.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396)) = box5674_10_gram118_run32 := by decide +kernel

private def box5674_10_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run32.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174))).map Grid.toRows)
private def box5674_10_gram118_run40 : Option (Grid 12) := box5674_10_gram118_run40Rows.map Grid.ofRows
private theorem box5674_10_gram118_run40_eq : (box5674_10_gram118_run32.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174)) = box5674_10_gram118_run40 := by decide +kernel

private def box5674_10_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run40.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932))).map Grid.toRows)
private def box5674_10_gram118_run48 : Option (Grid 12) := box5674_10_gram118_run48Rows.map Grid.ofRows
private theorem box5674_10_gram118_run48_eq : (box5674_10_gram118_run40.bind (run row5674Orientation.signs 8 0x709470934091904174b84097b7969074b932)) = box5674_10_gram118_run48 := by decide +kernel

private def box5674_10_gram118_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram118_run48.bind (run row5674Orientation.signs 1 0x7094))).map Grid.toRows)
private def box5674_10_gram118_run56 : Option (Grid 12) := box5674_10_gram118_run56Rows.map Grid.ofRows
private theorem box5674_10_gram118_run56_eq : (box5674_10_gram118_run48.bind (run row5674Orientation.signs 1 0x7094)) = box5674_10_gram118_run56 := by decide +kernel

private theorem box5674_10_gram118_run : box5674_10_gram116_right.bind (run row5674Orientation.signs 57 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b93240912130b79632967693b29371939063b932) = box5674_10_gram118_run56 :=
  run_from_eq row5674Orientation.signs 8 49 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b93240912130b79632967693b29371939063b932 box5674_10_gram118_run0_eq (run_from_eq row5674Orientation.signs 8 41 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b9324091 box5674_10_gram118_run8_eq (run_from_eq row5674Orientation.signs 8 33 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b4302130 box5674_10_gram118_run16_eq (run_from_eq row5674Orientation.signs 8 25 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8 box5674_10_gram118_run24_eq (run_from_eq row5674Orientation.signs 8 17 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396 box5674_10_gram118_run32_eq (run_from_eq row5674Orientation.signs 8 9 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174 box5674_10_gram118_run40_eq (run_from_eq row5674Orientation.signs 8 1 0x709470934091904174b84097b7969074b932 box5674_10_gram118_run48_eq (box5674_10_gram118_run56_eq)))))))

def box5674_10_gram118 : Tree 12 := .close 57 0x709470934091904174b84097b7969074b932b2917490b43074b84097b796b1848174b062b9327490b43074b84097b796b396b293b073b162b062b932b430321074b8b796b396b293b073b9327490b43021303210b796b396b293b073b062b93240912130b79632967693b29371939063b932
private theorem box5674_10_gram118_checked : box5674_10_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram118_run (by decide +kernel)

def box5674_10_gram116 : Tree 12 := .split 1 0x4391 3 9 (-157968853261097) box5674_10_gram117 box5674_10_gram118
private theorem box5674_10_gram116_checked : box5674_10_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram108_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram116_run box5674_10_gram116_left_eq box5674_10_gram116_right_eq box5674_10_gram117_checked box5674_10_gram118_checked

def box5674_10_gram108 : Tree 12 := .split 6 0x93767693a397937676939073 1 9 (66115196030450) box5674_10_gram109 box5674_10_gram116
theorem box5674_10_gram108_checked : box5674_10_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram108_run box5674_10_gram108_left_eq box5674_10_gram108_right_eq box5674_10_gram109_checked box5674_10_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
