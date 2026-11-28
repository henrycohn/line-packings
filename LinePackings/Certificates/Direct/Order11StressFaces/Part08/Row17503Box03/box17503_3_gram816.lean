module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram815_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram816_run0 : Option (Grid 11) := box17503_3_gram816_run0Rows.map Grid.ofRows
private theorem box17503_3_gram816_run0_eq : (box17503_3_gram815_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram816_run0 := by decide +kernel

private theorem box17503_3_gram816_run : box17503_3_gram815_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram816_run0 :=
  box17503_3_gram816_run0_eq

private def box17503_3_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram816_run0 0 0 8 10 (-15844170408248) false).map Grid.toRows)
private def box17503_3_gram816_left : Option (Grid 11) := box17503_3_gram816_leftRows.map Grid.ofRows
private theorem box17503_3_gram816_left_eq : splitChild? row17503Orientation.signs box17503_3_gram816_run0 0 0 8 10 (-15844170408248) false = box17503_3_gram816_left := by decide +kernel

private def box17503_3_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram816_run0 0 0 8 10 (-15844170408248) true).map Grid.toRows)
private def box17503_3_gram816_right : Option (Grid 11) := box17503_3_gram816_rightRows.map Grid.ofRows
private theorem box17503_3_gram816_right_eq : splitChild? row17503Orientation.signs box17503_3_gram816_run0 0 0 8 10 (-15844170408248) true = box17503_3_gram816_right := by decide +kernel

private theorem box17503_3_gram817_run : box17503_3_gram816_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram816_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram816_left

private def box17503_3_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram816_left 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram817_left : Option (Grid 11) := box17503_3_gram817_leftRows.map Grid.ofRows
private theorem box17503_3_gram817_left_eq : splitChild? row17503Orientation.signs box17503_3_gram816_left 0 0 1 10 (118754469714581) false = box17503_3_gram817_left := by decide +kernel

private def box17503_3_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram816_left 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram817_right : Option (Grid 11) := box17503_3_gram817_rightRows.map Grid.ofRows
private theorem box17503_3_gram817_right_eq : splitChild? row17503Orientation.signs box17503_3_gram816_left 0 0 1 10 (118754469714581) true = box17503_3_gram817_right := by decide +kernel

private def box17503_3_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram817_left.bind (run row17503Orientation.signs 3 0x87a3a381a371))).map Grid.toRows)
private def box17503_3_gram818_run0 : Option (Grid 11) := box17503_3_gram818_run0Rows.map Grid.ofRows
private theorem box17503_3_gram818_run0_eq : (box17503_3_gram817_left.bind (run row17503Orientation.signs 3 0x87a3a381a371)) = box17503_3_gram818_run0 := by decide +kernel

private theorem box17503_3_gram818_run : box17503_3_gram817_left.bind (run row17503Orientation.signs 3 0x87a3a381a371) = box17503_3_gram818_run0 :=
  box17503_3_gram818_run0_eq

private def box17503_3_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram818_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram818_left : Option (Grid 11) := box17503_3_gram818_leftRows.map Grid.ofRows
private theorem box17503_3_gram818_left_eq : splitChild? row17503Orientation.signs box17503_3_gram818_run0 0 0 1 8 (121256414159129) false = box17503_3_gram818_left := by decide +kernel

private def box17503_3_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram818_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram818_right : Option (Grid 11) := box17503_3_gram818_rightRows.map Grid.ofRows
private theorem box17503_3_gram818_right_eq : splitChild? row17503Orientation.signs box17503_3_gram818_run0 0 0 1 8 (121256414159129) true = box17503_3_gram818_right := by decide +kernel

private def box17503_3_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram818_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_3_gram819_run0 : Option (Grid 11) := box17503_3_gram819_run0Rows.map Grid.ofRows
private theorem box17503_3_gram819_run0_eq : (box17503_3_gram818_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_3_gram819_run0 := by decide +kernel

private theorem box17503_3_gram819_run : box17503_3_gram818_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_3_gram819_run0 :=
  box17503_3_gram819_run0_eq

def box17503_3_gram819 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_3_gram819_checked : box17503_3_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram818_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram819_run (by decide +kernel)

private def box17503_3_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram818_right.bind (run row17503Orientation.signs 7 0x807387a1873171a887a3a3818031))).map Grid.toRows)
private def box17503_3_gram820_run0 : Option (Grid 11) := box17503_3_gram820_run0Rows.map Grid.ofRows
private theorem box17503_3_gram820_run0_eq : (box17503_3_gram818_right.bind (run row17503Orientation.signs 7 0x807387a1873171a887a3a3818031)) = box17503_3_gram820_run0 := by decide +kernel

private theorem box17503_3_gram820_run : box17503_3_gram818_right.bind (run row17503Orientation.signs 7 0x807387a1873171a887a3a3818031) = box17503_3_gram820_run0 :=
  box17503_3_gram820_run0_eq

def box17503_3_gram820 : Tree 11 := .close 7 0x807387a1873171a887a3a3818031
private theorem box17503_3_gram820_checked : box17503_3_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram818_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram820_run (by decide +kernel)

def box17503_3_gram818 : Tree 11 := .split 3 0x87a3a381a371 1 8 (121256414159129) box17503_3_gram819 box17503_3_gram820
private theorem box17503_3_gram818_checked : box17503_3_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram817_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram818_run box17503_3_gram818_left_eq box17503_3_gram818_right_eq box17503_3_gram819_checked box17503_3_gram820_checked

private def box17503_3_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram817_right.bind (run row17503Orientation.signs 5 0x9041918484a140a1a041))).map Grid.toRows)
private def box17503_3_gram821_run0 : Option (Grid 11) := box17503_3_gram821_run0Rows.map Grid.ofRows
private theorem box17503_3_gram821_run0_eq : (box17503_3_gram817_right.bind (run row17503Orientation.signs 5 0x9041918484a140a1a041)) = box17503_3_gram821_run0 := by decide +kernel

private theorem box17503_3_gram821_run : box17503_3_gram817_right.bind (run row17503Orientation.signs 5 0x9041918484a140a1a041) = box17503_3_gram821_run0 :=
  box17503_3_gram821_run0_eq

private def box17503_3_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram821_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram821_left : Option (Grid 11) := box17503_3_gram821_leftRows.map Grid.ofRows
private theorem box17503_3_gram821_left_eq : splitChild? row17503Orientation.signs box17503_3_gram821_run0 0 0 1 8 (121256414159129) false = box17503_3_gram821_left := by decide +kernel

private def box17503_3_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram821_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram821_right : Option (Grid 11) := box17503_3_gram821_rightRows.map Grid.ofRows
private theorem box17503_3_gram821_right_eq : splitChild? row17503Orientation.signs box17503_3_gram821_run0 0 0 1 8 (121256414159129) true = box17503_3_gram821_right := by decide +kernel

private def box17503_3_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram821_left.bind (run row17503Orientation.signs 8 0x607363926092923190312130321021a870a8a28587a3938182a0a380a25050a891a4a981a0818031))).map Grid.toRows)
private def box17503_3_gram822_run0 : Option (Grid 11) := box17503_3_gram822_run0Rows.map Grid.ofRows
private theorem box17503_3_gram822_run0_eq : (box17503_3_gram821_left.bind (run row17503Orientation.signs 8 0x607363926092923190312130321021a870a8a28587a3938182a0a380a25050a891a4a981a0818031)) = box17503_3_gram822_run0 := by decide +kernel

private def box17503_3_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram822_run0.bind (run row17503Orientation.signs 8 0x607363926092923190312130321021a870a8a28587a39381))).map Grid.toRows)
private def box17503_3_gram822_run8 : Option (Grid 11) := box17503_3_gram822_run8Rows.map Grid.ofRows
private theorem box17503_3_gram822_run8_eq : (box17503_3_gram822_run0.bind (run row17503Orientation.signs 8 0x607363926092923190312130321021a870a8a28587a39381)) = box17503_3_gram822_run8 := by decide +kernel

private def box17503_3_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram822_run8.bind (run row17503Orientation.signs 4 0x6073639260929231))).map Grid.toRows)
private def box17503_3_gram822_run16 : Option (Grid 11) := box17503_3_gram822_run16Rows.map Grid.ofRows
private theorem box17503_3_gram822_run16_eq : (box17503_3_gram822_run8.bind (run row17503Orientation.signs 4 0x6073639260929231)) = box17503_3_gram822_run16 := by decide +kernel

private theorem box17503_3_gram822_run : box17503_3_gram821_left.bind (run row17503Orientation.signs 20 0x607363926092923190312130321021a870a8a28587a3938182a0a380a25050a891a4a981a0818031) = box17503_3_gram822_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x607363926092923190312130321021a870a8a28587a3938182a0a380a25050a891a4a981a0818031 box17503_3_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x607363926092923190312130321021a870a8a28587a39381 box17503_3_gram822_run8_eq (box17503_3_gram822_run16_eq))

def box17503_3_gram822 : Tree 11 := .close 20 0x607363926092923190312130321021a870a8a28587a3938182a0a380a25050a891a4a981a0818031
private theorem box17503_3_gram822_checked : box17503_3_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram821_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram822_run (by decide +kernel)

private def box17503_3_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram821_right.bind (run row17503Orientation.signs 8 0x93819184518384a0a38053a8a381a08140818031))).map Grid.toRows)
private def box17503_3_gram823_run0 : Option (Grid 11) := box17503_3_gram823_run0Rows.map Grid.ofRows
private theorem box17503_3_gram823_run0_eq : (box17503_3_gram821_right.bind (run row17503Orientation.signs 8 0x93819184518384a0a38053a8a381a08140818031)) = box17503_3_gram823_run0 := by decide +kernel

private def box17503_3_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram823_run0.bind (run row17503Orientation.signs 2 0x93819184))).map Grid.toRows)
private def box17503_3_gram823_run8 : Option (Grid 11) := box17503_3_gram823_run8Rows.map Grid.ofRows
private theorem box17503_3_gram823_run8_eq : (box17503_3_gram823_run0.bind (run row17503Orientation.signs 2 0x93819184)) = box17503_3_gram823_run8 := by decide +kernel

private theorem box17503_3_gram823_run : box17503_3_gram821_right.bind (run row17503Orientation.signs 10 0x93819184518384a0a38053a8a381a08140818031) = box17503_3_gram823_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93819184518384a0a38053a8a381a08140818031 box17503_3_gram823_run0_eq (box17503_3_gram823_run8_eq)

private def box17503_3_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram823_run8 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram823_left : Option (Grid 11) := box17503_3_gram823_leftRows.map Grid.ofRows
private theorem box17503_3_gram823_left_eq : splitChild? row17503Orientation.signs box17503_3_gram823_run8 0 0 1 10 (131618257127873) false = box17503_3_gram823_left := by decide +kernel

private def box17503_3_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram823_run8 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram823_right : Option (Grid 11) := box17503_3_gram823_rightRows.map Grid.ofRows
private theorem box17503_3_gram823_right_eq : splitChild? row17503Orientation.signs box17503_3_gram823_run8 0 0 1 10 (131618257127873) true = box17503_3_gram823_right := by decide +kernel

private def box17503_3_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram823_left.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a075a871a851a887a340a1a981a381a081))).map Grid.toRows)
private def box17503_3_gram824_run0 : Option (Grid 11) := box17503_3_gram824_run0Rows.map Grid.ofRows
private theorem box17503_3_gram824_run0_eq : (box17503_3_gram823_left.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a075a871a851a887a340a1a981a381a081)) = box17503_3_gram824_run0 := by decide +kernel

private def box17503_3_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram824_run0.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a0))).map Grid.toRows)
private def box17503_3_gram824_run8 : Option (Grid 11) := box17503_3_gram824_run8Rows.map Grid.ofRows
private theorem box17503_3_gram824_run8_eq : (box17503_3_gram824_run0.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a0)) = box17503_3_gram824_run8 := by decide +kernel

private def box17503_3_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram824_run8.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a49184908471838173))).map Grid.toRows)
private def box17503_3_gram824_run16 : Option (Grid 11) := box17503_3_gram824_run16Rows.map Grid.ofRows
private theorem box17503_3_gram824_run16_eq : (box17503_3_gram824_run8.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a49184908471838173)) = box17503_3_gram824_run16 := by decide +kernel

private def box17503_3_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram824_run16.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187))).map Grid.toRows)
private def box17503_3_gram824_run24 : Option (Grid 11) := box17503_3_gram824_run24Rows.map Grid.ofRows
private theorem box17503_3_gram824_run24_eq : (box17503_3_gram824_run16.bind (run row17503Orientation.signs 8 0x905250a1908195719231803132a021a0a380a25050a85187)) = box17503_3_gram824_run24 := by decide +kernel

private def box17503_3_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram824_run24.bind (run row17503Orientation.signs 4 0x905250a190819571))).map Grid.toRows)
private def box17503_3_gram824_run32 : Option (Grid 11) := box17503_3_gram824_run32Rows.map Grid.ofRows
private theorem box17503_3_gram824_run32_eq : (box17503_3_gram824_run24.bind (run row17503Orientation.signs 4 0x905250a190819571)) = box17503_3_gram824_run32 := by decide +kernel

private theorem box17503_3_gram824_run : box17503_3_gram823_left.bind (run row17503Orientation.signs 36 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a075a871a851a887a340a1a981a381a081) = box17503_3_gram824_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a075a871a851a887a340a1a981a381a081 box17503_3_gram824_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a0 box17503_3_gram824_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a49184908471838173 box17503_3_gram824_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905250a1908195719231803132a021a0a380a25050a85187 box17503_3_gram824_run24_eq (box17503_3_gram824_run32_eq))))

def box17503_3_gram824 : Tree 11 := .close 36 0x905250a1908195719231803132a021a0a380a25050a85187a0879276728597a4918490847183817387a175a174a182a17481a251873184a075a871a851a887a340a1a981a381a081
private theorem box17503_3_gram824_checked : box17503_3_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram823_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram824_run (by decide +kernel)

private def box17503_3_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram823_right.bind (run row17503Orientation.signs 8 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3a25184a0a38051a851a440a1a381a041))).map Grid.toRows)
private def box17503_3_gram825_run0 : Option (Grid 11) := box17503_3_gram825_run0Rows.map Grid.ofRows
private theorem box17503_3_gram825_run0_eq : (box17503_3_gram823_right.bind (run row17503Orientation.signs 8 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3a25184a0a38051a851a440a1a381a041)) = box17503_3_gram825_run0 := by decide +kernel

private def box17503_3_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram825_run0.bind (run row17503Orientation.signs 8 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3))).map Grid.toRows)
private def box17503_3_gram825_run8 : Option (Grid 11) := box17503_3_gram825_run8Rows.map Grid.ofRows
private theorem box17503_3_gram825_run8_eq : (box17503_3_gram825_run0.bind (run row17503Orientation.signs 8 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3)) = box17503_3_gram825_run8 := by decide +kernel

private def box17503_3_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram825_run8.bind (run row17503Orientation.signs 8 0x9276728575a19781923132a021a0a38075a8))).map Grid.toRows)
private def box17503_3_gram825_run16 : Option (Grid 11) := box17503_3_gram825_run16Rows.map Grid.ofRows
private theorem box17503_3_gram825_run16_eq : (box17503_3_gram825_run8.bind (run row17503Orientation.signs 8 0x9276728575a19781923132a021a0a38075a8)) = box17503_3_gram825_run16 := by decide +kernel

private def box17503_3_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram825_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram825_run24 : Option (Grid 11) := box17503_3_gram825_run24Rows.map Grid.ofRows
private theorem box17503_3_gram825_run24_eq : (box17503_3_gram825_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram825_run24 := by decide +kernel

private theorem box17503_3_gram825_run : box17503_3_gram823_right.bind (run row17503Orientation.signs 25 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3a25184a0a38051a851a440a1a381a041) = box17503_3_gram825_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3a25184a0a38051a851a440a1a381a041 box17503_3_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3 box17503_3_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9276728575a19781923132a021a0a38075a8 box17503_3_gram825_run16_eq (box17503_3_gram825_run24_eq)))

def box17503_3_gram825 : Tree 11 := .close 25 0x9276728575a19781923132a021a0a38075a8a087a285718387a1938182a0918487a3a25184a0a38051a851a440a1a381a041
private theorem box17503_3_gram825_checked : box17503_3_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram823_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram825_run (by decide +kernel)

def box17503_3_gram823 : Tree 11 := .split 10 0x93819184518384a0a38053a8a381a08140818031 1 10 (131618257127873) box17503_3_gram824 box17503_3_gram825
private theorem box17503_3_gram823_checked : box17503_3_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram821_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram823_run box17503_3_gram823_left_eq box17503_3_gram823_right_eq box17503_3_gram824_checked box17503_3_gram825_checked

def box17503_3_gram821 : Tree 11 := .split 5 0x9041918484a140a1a041 1 8 (121256414159129) box17503_3_gram822 box17503_3_gram823
private theorem box17503_3_gram821_checked : box17503_3_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram817_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram821_run box17503_3_gram821_left_eq box17503_3_gram821_right_eq box17503_3_gram822_checked box17503_3_gram823_checked

def box17503_3_gram817 : Tree 11 := .split 0 0x0 1 10 (118754469714581) box17503_3_gram818 box17503_3_gram821
private theorem box17503_3_gram817_checked : box17503_3_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram816_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram817_run box17503_3_gram817_left_eq box17503_3_gram817_right_eq box17503_3_gram818_checked box17503_3_gram821_checked

private def box17503_3_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram816_right.bind (run row17503Orientation.signs 3 0xa081a083a381))).map Grid.toRows)
private def box17503_3_gram826_run0 : Option (Grid 11) := box17503_3_gram826_run0Rows.map Grid.ofRows
private theorem box17503_3_gram826_run0_eq : (box17503_3_gram816_right.bind (run row17503Orientation.signs 3 0xa081a083a381)) = box17503_3_gram826_run0 := by decide +kernel

private theorem box17503_3_gram826_run : box17503_3_gram816_right.bind (run row17503Orientation.signs 3 0xa081a083a381) = box17503_3_gram826_run0 :=
  box17503_3_gram826_run0_eq

private def box17503_3_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram826_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram826_left : Option (Grid 11) := box17503_3_gram826_leftRows.map Grid.ofRows
private theorem box17503_3_gram826_left_eq : splitChild? row17503Orientation.signs box17503_3_gram826_run0 0 0 1 10 (118754469714581) false = box17503_3_gram826_left := by decide +kernel

private def box17503_3_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram826_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram826_right : Option (Grid 11) := box17503_3_gram826_rightRows.map Grid.ofRows
private theorem box17503_3_gram826_right_eq : splitChild? row17503Orientation.signs box17503_3_gram826_run0 0 0 1 10 (118754469714581) true = box17503_3_gram826_right := by decide +kernel

private def box17503_3_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram826_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_3_gram827_run0 : Option (Grid 11) := box17503_3_gram827_run0Rows.map Grid.ofRows
private theorem box17503_3_gram827_run0_eq : (box17503_3_gram826_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_3_gram827_run0 := by decide +kernel

private theorem box17503_3_gram827_run : box17503_3_gram826_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_3_gram827_run0 :=
  box17503_3_gram827_run0_eq

def box17503_3_gram827 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_3_gram827_checked : box17503_3_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram826_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram827_run (by decide +kernel)

private def box17503_3_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram826_right.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a043104398403184a043104031439884a0431040a1a041))).map Grid.toRows)
private def box17503_3_gram828_run0 : Option (Grid 11) := box17503_3_gram828_run0Rows.map Grid.ofRows
private theorem box17503_3_gram828_run0_eq : (box17503_3_gram826_right.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a043104398403184a043104031439884a0431040a1a041)) = box17503_3_gram828_run0 := by decide +kernel

private def box17503_3_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram828_run0.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a0431043984031))).map Grid.toRows)
private def box17503_3_gram828_run8 : Option (Grid 11) := box17503_3_gram828_run8Rows.map Grid.ofRows
private theorem box17503_3_gram828_run8_eq : (box17503_3_gram828_run0.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a0431043984031)) = box17503_3_gram828_run8 := by decide +kernel

private def box17503_3_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram828_run8.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a0431043984031))).map Grid.toRows)
private def box17503_3_gram828_run16 : Option (Grid 11) := box17503_3_gram828_run16Rows.map Grid.ofRows
private theorem box17503_3_gram828_run16_eq : (box17503_3_gram828_run8.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a0431043984031)) = box17503_3_gram828_run16 := by decide +kernel

private def box17503_3_gram828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram828_run16.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384))).map Grid.toRows)
private def box17503_3_gram828_run24 : Option (Grid 11) := box17503_3_gram828_run24Rows.map Grid.ofRows
private theorem box17503_3_gram828_run24_eq : (box17503_3_gram828_run16.bind (run row17503Orientation.signs 8 0x9321213032102187729691849783817387a1923184a0a84071a89384)) = box17503_3_gram828_run24 := by decide +kernel

private def box17503_3_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram828_run24.bind (run row17503Orientation.signs 6 0x932121303210218772969184))).map Grid.toRows)
private def box17503_3_gram828_run32 : Option (Grid 11) := box17503_3_gram828_run32Rows.map Grid.ofRows
private theorem box17503_3_gram828_run32_eq : (box17503_3_gram828_run24.bind (run row17503Orientation.signs 6 0x932121303210218772969184)) = box17503_3_gram828_run32 := by decide +kernel

private theorem box17503_3_gram828_run : box17503_3_gram826_right.bind (run row17503Orientation.signs 38 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a043104398403184a043104031439884a0431040a1a041) = box17503_3_gram828_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a043104398403184a043104031439884a0431040a1a041 box17503_3_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a0431043984031 box17503_3_gram828_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a0431043984031 box17503_3_gram828_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9321213032102187729691849783817387a1923184a0a84071a89384 box17503_3_gram828_run24_eq (box17503_3_gram828_run32_eq))))

def box17503_3_gram828 : Tree 11 := .close 38 0x9321213032102187729691849783817387a1923184a0a84071a89384918487a3a341403184a043104398403184a043104398403184a043104398403184a043104031439884a0431040a1a041
private theorem box17503_3_gram828_checked : box17503_3_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram826_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram828_run (by decide +kernel)

def box17503_3_gram826 : Tree 11 := .split 3 0xa081a083a381 1 10 (118754469714581) box17503_3_gram827 box17503_3_gram828
private theorem box17503_3_gram826_checked : box17503_3_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram816_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram826_run box17503_3_gram826_left_eq box17503_3_gram826_right_eq box17503_3_gram827_checked box17503_3_gram828_checked

def box17503_3_gram816 : Tree 11 := .split 1 0x8031 8 10 (-15844170408248) box17503_3_gram817 box17503_3_gram826
theorem box17503_3_gram816_checked : box17503_3_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram815_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram816_run box17503_3_gram816_left_eq box17503_3_gram816_right_eq box17503_3_gram817_checked box17503_3_gram826_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
