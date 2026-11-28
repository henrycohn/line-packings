module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram96_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073))).map Grid.toRows)
private def box5620_11_gram134_run0 : Option (Grid 12) := box5620_11_gram134_run0Rows.map Grid.ofRows
private theorem box5620_11_gram134_run0_eq : (box5620_11_gram96_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073)) = box5620_11_gram134_run0 := by decide +kernel

private theorem box5620_11_gram134_run : box5620_11_gram96_right.bind (run row5620Orientation.signs 6 0x93767693a397937676939073) = box5620_11_gram134_run0 :=
  box5620_11_gram134_run0_eq

private def box5620_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram134_run0 0 0 1 9 (66840863519282) false).map Grid.toRows)
private def box5620_11_gram134_left : Option (Grid 12) := box5620_11_gram134_leftRows.map Grid.ofRows
private theorem box5620_11_gram134_left_eq : splitChild? row5620Orientation.signs box5620_11_gram134_run0 0 0 1 9 (66840863519282) false = box5620_11_gram134_left := by decide +kernel

private def box5620_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram134_run0 0 0 1 9 (66840863519282) true).map Grid.toRows)
private def box5620_11_gram134_right : Option (Grid 12) := box5620_11_gram134_rightRows.map Grid.ofRows
private theorem box5620_11_gram134_right_eq : splitChild? row5620Orientation.signs box5620_11_gram134_run0 0 0 1 9 (66840863519282) true = box5620_11_gram134_right := by decide +kernel

private def box5620_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram134_left.bind (run row5620Orientation.signs 2 0xa1737196))).map Grid.toRows)
private def box5620_11_gram135_run0 : Option (Grid 12) := box5620_11_gram135_run0Rows.map Grid.ofRows
private theorem box5620_11_gram135_run0_eq : (box5620_11_gram134_left.bind (run row5620Orientation.signs 2 0xa1737196)) = box5620_11_gram135_run0 := by decide +kernel

private theorem box5620_11_gram135_run : box5620_11_gram134_left.bind (run row5620Orientation.signs 2 0xa1737196) = box5620_11_gram135_run0 :=
  box5620_11_gram135_run0_eq

private def box5620_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram135_run0 0 0 3 9 (-161792147143167) false).map Grid.toRows)
private def box5620_11_gram135_left : Option (Grid 12) := box5620_11_gram135_leftRows.map Grid.ofRows
private theorem box5620_11_gram135_left_eq : splitChild? row5620Orientation.signs box5620_11_gram135_run0 0 0 3 9 (-161792147143167) false = box5620_11_gram135_left := by decide +kernel

private def box5620_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram135_run0 0 0 3 9 (-161792147143167) true).map Grid.toRows)
private def box5620_11_gram135_right : Option (Grid 12) := box5620_11_gram135_rightRows.map Grid.ofRows
private theorem box5620_11_gram135_right_eq : splitChild? row5620Orientation.signs box5620_11_gram135_run0 0 0 3 9 (-161792147143167) true = box5620_11_gram135_right := by decide +kernel

private def box5620_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram135_left.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7a6976097907676936093907397639063))).map Grid.toRows)
private def box5620_11_gram136_run0 : Option (Grid 12) := box5620_11_gram136_run0Rows.map Grid.ofRows
private theorem box5620_11_gram136_run0_eq : (box5620_11_gram135_left.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7a6976097907676936093907397639063)) = box5620_11_gram136_run0 := by decide +kernel

private def box5620_11_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram136_run0.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7))).map Grid.toRows)
private def box5620_11_gram136_run8 : Option (Grid 12) := box5620_11_gram136_run8Rows.map Grid.ofRows
private theorem box5620_11_gram136_run8_eq : (box5620_11_gram136_run0.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7)) = box5620_11_gram136_run8 := by decide +kernel

private def box5620_11_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram136_run8.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a0976097))).map Grid.toRows)
private def box5620_11_gram136_run16 : Option (Grid 12) := box5620_11_gram136_run16Rows.map Grid.ofRows
private theorem box5620_11_gram136_run16_eq : (box5620_11_gram136_run8.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a0976097)) = box5620_11_gram136_run16 := by decide +kernel

private def box5620_11_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram136_run16.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691))).map Grid.toRows)
private def box5620_11_gram136_run24 : Option (Grid 12) := box5620_11_gram136_run24Rows.map Grid.ofRows
private theorem box5620_11_gram136_run24_eq : (box5620_11_gram136_run16.bind (run row5620Orientation.signs 8 0x95a0957075606520a097509790767093976350927691)) = box5620_11_gram136_run24 := by decide +kernel

private def box5620_11_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram136_run24.bind (run row5620Orientation.signs 3 0x95a095707560))).map Grid.toRows)
private def box5620_11_gram136_run32 : Option (Grid 12) := box5620_11_gram136_run32Rows.map Grid.ofRows
private theorem box5620_11_gram136_run32_eq : (box5620_11_gram136_run24.bind (run row5620Orientation.signs 3 0x95a095707560)) = box5620_11_gram136_run32 := by decide +kernel

private theorem box5620_11_gram136_run : box5620_11_gram135_left.bind (run row5620Orientation.signs 35 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7a6976097907676936093907397639063) = box5620_11_gram136_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7a6976097907676936093907397639063 box5620_11_gram136_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7 box5620_11_gram136_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a0976097 box5620_11_gram136_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x95a0957075606520a097509790767093976350927691 box5620_11_gram136_run24_eq (box5620_11_gram136_run32_eq))))

def box5620_11_gram136 : Tree 12 := .close 35 0x95a0957075606520a097509790767093976350927691926195a02190913061309310a09760979076709350627691a0919130931065a7a6976097907676936093907397639063
private theorem box5620_11_gram136_checked : box5620_11_gram136.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram135_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram136_run (by decide +kernel)

private def box5620_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram135_right.bind (run row5620Orientation.signs 2 0x76939063))).map Grid.toRows)
private def box5620_11_gram137_run0 : Option (Grid 12) := box5620_11_gram137_run0Rows.map Grid.ofRows
private theorem box5620_11_gram137_run0_eq : (box5620_11_gram135_right.bind (run row5620Orientation.signs 2 0x76939063)) = box5620_11_gram137_run0 := by decide +kernel

private theorem box5620_11_gram137_run : box5620_11_gram135_right.bind (run row5620Orientation.signs 2 0x76939063) = box5620_11_gram137_run0 :=
  box5620_11_gram137_run0_eq

private def box5620_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram137_run0 0 0 7 9 (-48336613357175) false).map Grid.toRows)
private def box5620_11_gram137_left : Option (Grid 12) := box5620_11_gram137_leftRows.map Grid.ofRows
private theorem box5620_11_gram137_left_eq : splitChild? row5620Orientation.signs box5620_11_gram137_run0 0 0 7 9 (-48336613357175) false = box5620_11_gram137_left := by decide +kernel

private def box5620_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram137_run0 0 0 7 9 (-48336613357175) true).map Grid.toRows)
private def box5620_11_gram137_right : Option (Grid 12) := box5620_11_gram137_rightRows.map Grid.ofRows
private theorem box5620_11_gram137_right_eq : splitChild? row5620Orientation.signs box5620_11_gram137_run0 0 0 7 9 (-48336613357175) true = box5620_11_gram137_right := by decide +kernel

private def box5620_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram137_left.bind (run row5620Orientation.signs 2 0xa173a397))).map Grid.toRows)
private def box5620_11_gram138_run0 : Option (Grid 12) := box5620_11_gram138_run0Rows.map Grid.ofRows
private theorem box5620_11_gram138_run0_eq : (box5620_11_gram137_left.bind (run row5620Orientation.signs 2 0xa173a397)) = box5620_11_gram138_run0 := by decide +kernel

private theorem box5620_11_gram138_run : box5620_11_gram137_left.bind (run row5620Orientation.signs 2 0xa173a397) = box5620_11_gram138_run0 :=
  box5620_11_gram138_run0_eq

private def box5620_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram138_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5620_11_gram138_left : Option (Grid 12) := box5620_11_gram138_leftRows.map Grid.ofRows
private theorem box5620_11_gram138_left_eq : splitChild? row5620Orientation.signs box5620_11_gram138_run0 0 0 1 9 (46168416962190) false = box5620_11_gram138_left := by decide +kernel

private def box5620_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram138_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5620_11_gram138_right : Option (Grid 12) := box5620_11_gram138_rightRows.map Grid.ofRows
private theorem box5620_11_gram138_right_eq : splitChild? row5620Orientation.signs box5620_11_gram138_run0 0 0 1 9 (46168416962190) true = box5620_11_gram138_right := by decide +kernel

private def box5620_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram138_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a197619771969076a295607395a27691a29192612190))).map Grid.toRows)
private def box5620_11_gram139_run0 : Option (Grid 12) := box5620_11_gram139_run0Rows.map Grid.ofRows
private theorem box5620_11_gram139_run0_eq : (box5620_11_gram138_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a197619771969076a295607395a27691a29192612190)) = box5620_11_gram139_run0 := by decide +kernel

private def box5620_11_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram139_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a19761977196))).map Grid.toRows)
private def box5620_11_gram139_run8 : Option (Grid 12) := box5620_11_gram139_run8Rows.map Grid.ofRows
private theorem box5620_11_gram139_run8_eq : (box5620_11_gram139_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a19761977196)) = box5620_11_gram139_run8 := by decide +kernel

private def box5620_11_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram139_run8.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a291))).map Grid.toRows)
private def box5620_11_gram139_run16 : Option (Grid 12) := box5620_11_gram139_run16Rows.map Grid.ofRows
private theorem box5620_11_gram139_run16_eq : (box5620_11_gram139_run8.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a291)) = box5620_11_gram139_run16 := by decide +kernel

private def box5620_11_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram139_run16.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a2917590))).map Grid.toRows)
private def box5620_11_gram139_run24 : Option (Grid 12) := box5620_11_gram139_run24Rows.map Grid.ofRows
private theorem box5620_11_gram139_run24_eq : (box5620_11_gram139_run16.bind (run row5620Orientation.signs 8 0x32103297219772a5a29595a2a2917590)) = box5620_11_gram139_run24 := by decide +kernel

private theorem box5620_11_gram139_run : box5620_11_gram138_left.bind (run row5620Orientation.signs 32 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a197619771969076a295607395a27691a29192612190) = box5620_11_gram139_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a197619771969076a295607395a27691a29192612190 box5620_11_gram139_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a19761977196 box5620_11_gram139_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a291 box5620_11_gram139_run16_eq (box5620_11_gram139_run24_eq)))

def box5620_11_gram139 : Tree 12 := .close 32 0x32103297219772a5a29595a2a291759072902190a176907695a25062a691a29192616031219065a7a697a197619771969076a295607395a27691a29192612190
private theorem box5620_11_gram139_checked : box5620_11_gram139.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram138_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram139_run (by decide +kernel)

private def box5620_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram138_right.bind (run row5620Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5620_11_gram140_run0 : Option (Grid 12) := box5620_11_gram140_run0Rows.map Grid.ofRows
private theorem box5620_11_gram140_run0_eq : (box5620_11_gram138_right.bind (run row5620Orientation.signs 1 0x4391)) = box5620_11_gram140_run0 := by decide +kernel

private theorem box5620_11_gram140_run : box5620_11_gram138_right.bind (run row5620Orientation.signs 1 0x4391) = box5620_11_gram140_run0 :=
  box5620_11_gram140_run0_eq

private def box5620_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram140_run0 0 0 3 9 (-145514888802153) false).map Grid.toRows)
private def box5620_11_gram140_left : Option (Grid 12) := box5620_11_gram140_leftRows.map Grid.ofRows
private theorem box5620_11_gram140_left_eq : splitChild? row5620Orientation.signs box5620_11_gram140_run0 0 0 3 9 (-145514888802153) false = box5620_11_gram140_left := by decide +kernel

private def box5620_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram140_run0 0 0 3 9 (-145514888802153) true).map Grid.toRows)
private def box5620_11_gram140_right : Option (Grid 12) := box5620_11_gram140_rightRows.map Grid.ofRows
private theorem box5620_11_gram140_right_eq : splitChild? row5620Orientation.signs box5620_11_gram140_run0 0 0 3 9 (-145514888802153) true = box5620_11_gram140_right := by decide +kernel

private def box5620_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram140_left.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b387879683968194769370939073906398434391))).map Grid.toRows)
private def box5620_11_gram141_run0 : Option (Grid 12) := box5620_11_gram141_run0Rows.map Grid.ofRows
private theorem box5620_11_gram141_run0_eq : (box5620_11_gram140_left.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b387879683968194769370939073906398434391)) = box5620_11_gram141_run0 := by decide +kernel

private def box5620_11_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram141_run0.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b3878796))).map Grid.toRows)
private def box5620_11_gram141_run8 : Option (Grid 12) := box5620_11_gram141_run8Rows.map Grid.ofRows
private theorem box5620_11_gram141_run8_eq : (box5620_11_gram141_run0.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b3878796)) = box5620_11_gram141_run8 := by decide +kernel

private def box5620_11_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram141_run8.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043))).map Grid.toRows)
private def box5620_11_gram141_run16 : Option (Grid 12) := box5620_11_gram141_run16Rows.map Grid.ofRows
private theorem box5620_11_gram141_run16_eq : (box5620_11_gram141_run8.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043)) = box5620_11_gram141_run16 := by decide +kernel

private def box5620_11_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram141_run16.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b243806282914291))).map Grid.toRows)
private def box5620_11_gram141_run24 : Option (Grid 12) := box5620_11_gram141_run24Rows.map Grid.ofRows
private theorem box5620_11_gram141_run24_eq : (box5620_11_gram141_run16.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b243806282914291)) = box5620_11_gram141_run24 := by decide +kernel

private def box5620_11_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram141_run24.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294))).map Grid.toRows)
private def box5620_11_gram141_run32 : Option (Grid 12) := box5620_11_gram141_run32Rows.map Grid.ofRows
private theorem box5620_11_gram141_run32_eq : (box5620_11_gram141_run24.bind (run row5620Orientation.signs 8 0x8342829142919841982143212190927032408130972072b887968396329692868294)) = box5620_11_gram141_run32 := by decide +kernel

private def box5620_11_gram141_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram141_run32.bind (run row5620Orientation.signs 8 0x834282914291984198214321219092703240))).map Grid.toRows)
private def box5620_11_gram141_run40 : Option (Grid 12) := box5620_11_gram141_run40Rows.map Grid.ofRows
private theorem box5620_11_gram141_run40_eq : (box5620_11_gram141_run32.bind (run row5620Orientation.signs 8 0x834282914291984198214321219092703240)) = box5620_11_gram141_run40 := by decide +kernel

private def box5620_11_gram141_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram141_run40.bind (run row5620Orientation.signs 1 0x8342))).map Grid.toRows)
private def box5620_11_gram141_run48 : Option (Grid 12) := box5620_11_gram141_run48Rows.map Grid.ofRows
private theorem box5620_11_gram141_run48_eq : (box5620_11_gram141_run40.bind (run row5620Orientation.signs 1 0x8342)) = box5620_11_gram141_run48 := by decide +kernel

private theorem box5620_11_gram141_run : box5620_11_gram140_left.bind (run row5620Orientation.signs 49 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b387879683968194769370939073906398434391) = box5620_11_gram141_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b387879683968194769370939073906398434391 box5620_11_gram141_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b3878796 box5620_11_gram141_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043 box5620_11_gram141_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b243806282914291 box5620_11_gram141_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x8342829142919841982143212190927032408130972072b887968396329692868294 box5620_11_gram141_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x834282914291984198214321219092703240 box5620_11_gram141_run40_eq (box5620_11_gram141_run48_eq))))))

def box5620_11_gram141 : Tree 12 := .close 49 0x8342829142919841982143212190927032408130972072b887968396329692868294819487b342834083b2438062829142919841429081303210b38787b3b4838043806282914091326180312190b387879683968194769370939073906398434391
private theorem box5620_11_gram141_checked : box5620_11_gram141.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram140_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram141_run (by decide +kernel)

private def box5620_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram140_right.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832213032108294429142902130321050624091219065a7a6976097329676939063))).map Grid.toRows)
private def box5620_11_gram142_run0 : Option (Grid 12) := box5620_11_gram142_run0Rows.map Grid.ofRows
private theorem box5620_11_gram142_run0_eq : (box5620_11_gram140_right.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832213032108294429142902130321050624091219065a7a6976097329676939063)) = box5620_11_gram142_run0 := by decide +kernel

private def box5620_11_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run0.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b387879683963296928681948162983282919841213032969286819481629832829198412130321081948162983221303210829442914290213032105062))).map Grid.toRows)
private def box5620_11_gram142_run8 : Option (Grid 12) := box5620_11_gram142_run8Rows.map Grid.ofRows
private theorem box5620_11_gram142_run8_eq : (box5620_11_gram142_run0.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b387879683963296928681948162983282919841213032969286819481629832829198412130321081948162983221303210829442914290213032105062)) = box5620_11_gram142_run8 := by decide +kernel

private def box5620_11_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run8.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832))).map Grid.toRows)
private def box5620_11_gram142_run16 : Option (Grid 12) := box5620_11_gram142_run16Rows.map Grid.ofRows
private theorem box5620_11_gram142_run16_eq : (box5620_11_gram142_run8.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832)) = box5620_11_gram142_run16 := by decide +kernel

private def box5620_11_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run16.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b38787968396329692868194816298328291984121303296928681948162))).map Grid.toRows)
private def box5620_11_gram142_run24 : Option (Grid 12) := box5620_11_gram142_run24Rows.map Grid.ofRows
private theorem box5620_11_gram142_run24_eq : (box5620_11_gram142_run16.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b38787968396329692868194816298328291984121303296928681948162)) = box5620_11_gram142_run24 := by decide +kernel

private def box5620_11_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run24.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b387879683963296928681948162))).map Grid.toRows)
private def box5620_11_gram142_run32 : Option (Grid 12) := box5620_11_gram142_run32Rows.map Grid.ofRows
private theorem box5620_11_gram142_run32_eq : (box5620_11_gram142_run24.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b387879683963296928681948162)) = box5620_11_gram142_run32 := by decide +kernel

private def box5620_11_gram142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run32.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b381629832829198412130))).map Grid.toRows)
private def box5620_11_gram142_run40 : Option (Grid 12) := box5620_11_gram142_run40Rows.map Grid.ofRows
private theorem box5620_11_gram142_run40_eq : (box5620_11_gram142_run32.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b381629832829198412130)) = box5620_11_gram142_run40 := by decide +kernel

private def box5620_11_gram142_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run40.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b387879683963296))).map Grid.toRows)
private def box5620_11_gram142_run48 : Option (Grid 12) := box5620_11_gram142_run48Rows.map Grid.ofRows
private theorem box5620_11_gram142_run48_eq : (box5620_11_gram142_run40.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b387879683963296)) = box5620_11_gram142_run48 := by decide +kernel

private def box5620_11_gram142_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run48.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b97381629832))).map Grid.toRows)
private def box5620_11_gram142_run56 : Option (Grid 12) := box5620_11_gram142_run56Rows.map Grid.ofRows
private theorem box5620_11_gram142_run56_eq : (box5620_11_gram142_run48.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b97381629832)) = box5620_11_gram142_run56 := by decide +kernel

private def box5620_11_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run56.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b3878796839632969286))).map Grid.toRows)
private def box5620_11_gram142_run64 : Option (Grid 12) := box5620_11_gram142_run64Rows.map Grid.ofRows
private theorem box5620_11_gram142_run64_eq : (box5620_11_gram142_run56.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b3878796839632969286)) = box5620_11_gram142_run64 := by decide +kernel

private def box5620_11_gram142_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run64.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841))).map Grid.toRows)
private def box5620_11_gram142_run72 : Option (Grid 12) := box5620_11_gram142_run72Rows.map Grid.ofRows
private theorem box5620_11_gram142_run72_eq : (box5620_11_gram142_run64.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841)) = box5620_11_gram142_run72 := by decide +kernel

private def box5620_11_gram142_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run72.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483))).map Grid.toRows)
private def box5620_11_gram142_run80 : Option (Grid 12) := box5620_11_gram142_run80Rows.map Grid.ofRows
private theorem box5620_11_gram142_run80_eq : (box5620_11_gram142_run72.bind (run row5620Orientation.signs 8 0x80b7b097b0928062b052b291b091b981984192868194b984b483)) = box5620_11_gram142_run80 := by decide +kernel

private def box5620_11_gram142_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram142_run80.bind (run row5620Orientation.signs 5 0x80b7b097b0928062b052))).map Grid.toRows)
private def box5620_11_gram142_run88 : Option (Grid 12) := box5620_11_gram142_run88Rows.map Grid.ofRows
private theorem box5620_11_gram142_run88_eq : (box5620_11_gram142_run80.bind (run row5620Orientation.signs 5 0x80b7b097b0928062b052)) = box5620_11_gram142_run88 := by decide +kernel

private theorem box5620_11_gram142_run : box5620_11_gram140_right.bind (run row5620Orientation.signs 93 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832213032108294429142902130321050624091219065a7a6976097329676939063) = box5620_11_gram142_run88 :=
  run_from_eq row5620Orientation.signs 8 85 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832213032108294429142902130321050624091219065a7a6976097329676939063 box5620_11_gram142_run0_eq (run_from_eq row5620Orientation.signs 8 77 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b387879683963296928681948162983282919841213032969286819481629832829198412130321081948162983221303210829442914290213032105062 box5620_11_gram142_run8_eq (run_from_eq row5620Orientation.signs 8 69 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832 box5620_11_gram142_run16_eq (run_from_eq row5620Orientation.signs 8 61 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b38787968396329692868194816298328291984121303296928681948162 box5620_11_gram142_run24_eq (run_from_eq row5620Orientation.signs 8 53 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b387879683963296928681948162 box5620_11_gram142_run32_eq (run_from_eq row5620Orientation.signs 8 45 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b381629832829198412130 box5620_11_gram142_run40_eq (run_from_eq row5620Orientation.signs 8 37 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b387879683963296 box5620_11_gram142_run48_eq (run_from_eq row5620Orientation.signs 8 29 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b97381629832 box5620_11_gram142_run56_eq (run_from_eq row5620Orientation.signs 8 21 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b3878796839632969286 box5620_11_gram142_run64_eq (run_from_eq row5620Orientation.signs 8 13 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841 box5620_11_gram142_run72_eq (run_from_eq row5620Orientation.signs 8 5 0x80b7b097b0928062b052b291b091b981984192868194b984b483 box5620_11_gram142_run80_eq (box5620_11_gram142_run88_eq)))))))))))

def box5620_11_gram142 : Tree 12 := .close 93 0x80b7b097b0928062b052b291b091b981984192868194b984b483b183b073b19281629832b29182919841803121303210b38787968396329692868194b98487b3b483b183b973816298328291984121303210b3878796839632969286819487b3816298328291984121303210b3878796839632969286819481629832829198412130329692868194816298328291984121303210819481629832213032108294429142902130321050624091219065a7a6976097329676939063
private theorem box5620_11_gram142_checked : box5620_11_gram142.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram140_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram142_run (by decide +kernel)

def box5620_11_gram140 : Tree 12 := .split 1 0x4391 3 9 (-145514888802153) box5620_11_gram141 box5620_11_gram142
private theorem box5620_11_gram140_checked : box5620_11_gram140.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram140_run box5620_11_gram140_left_eq box5620_11_gram140_right_eq box5620_11_gram141_checked box5620_11_gram142_checked

def box5620_11_gram138 : Tree 12 := .split 2 0xa173a397 1 9 (46168416962190) box5620_11_gram139 box5620_11_gram140
private theorem box5620_11_gram138_checked : box5620_11_gram138.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram137_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram138_run box5620_11_gram138_left_eq box5620_11_gram138_right_eq box5620_11_gram139_checked box5620_11_gram140_checked

private def box5620_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram137_right.bind (run row5620Orientation.signs 8 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b38787967196917690769073607371637691))).map Grid.toRows)
private def box5620_11_gram143_run0 : Option (Grid 12) := box5620_11_gram143_run0Rows.map Grid.ofRows
private theorem box5620_11_gram143_run0_eq : (box5620_11_gram137_right.bind (run row5620Orientation.signs 8 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b38787967196917690769073607371637691)) = box5620_11_gram143_run0 := by decide +kernel

private def box5620_11_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram143_run0.bind (run row5620Orientation.signs 8 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b387))).map Grid.toRows)
private def box5620_11_gram143_run8 : Option (Grid 12) := box5620_11_gram143_run8Rows.map Grid.ofRows
private theorem box5620_11_gram143_run8_eq : (box5620_11_gram143_run0.bind (run row5620Orientation.signs 8 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b387)) = box5620_11_gram143_run8 := by decide +kernel

private def box5620_11_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram143_run8.bind (run row5620Orientation.signs 8 0x83b7879698419870816280627031219071969276827691769076))).map Grid.toRows)
private def box5620_11_gram143_run16 : Option (Grid 12) := box5620_11_gram143_run16Rows.map Grid.ofRows
private theorem box5620_11_gram143_run16_eq : (box5620_11_gram143_run8.bind (run row5620Orientation.signs 8 0x83b7879698419870816280627031219071969276827691769076)) = box5620_11_gram143_run16 := by decide +kernel

private def box5620_11_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram143_run16.bind (run row5620Orientation.signs 5 0x83b78796984198708162))).map Grid.toRows)
private def box5620_11_gram143_run24 : Option (Grid 12) := box5620_11_gram143_run24Rows.map Grid.ofRows
private theorem box5620_11_gram143_run24_eq : (box5620_11_gram143_run16.bind (run row5620Orientation.signs 5 0x83b78796984198708162)) = box5620_11_gram143_run24 := by decide +kernel

private theorem box5620_11_gram143_run : box5620_11_gram137_right.bind (run row5620Orientation.signs 29 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b38787967196917690769073607371637691) = box5620_11_gram143_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b38787967196917690769073607371637691 box5620_11_gram143_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b387 box5620_11_gram143_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x83b7879698419870816280627031219071969276827691769076 box5620_11_gram143_run16_eq (box5620_11_gram143_run24_eq)))

def box5620_11_gram143 : Tree 12 := .close 29 0x83b787969841987081628062703121907196927682769176907672a5819487b38073729061976097b38787967196917690769073607371637691
private theorem box5620_11_gram143_checked : box5620_11_gram143.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram137_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram143_run (by decide +kernel)

def box5620_11_gram137 : Tree 12 := .split 2 0x76939063 7 9 (-48336613357175) box5620_11_gram138 box5620_11_gram143
private theorem box5620_11_gram137_checked : box5620_11_gram137.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram135_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram137_run box5620_11_gram137_left_eq box5620_11_gram137_right_eq box5620_11_gram138_checked box5620_11_gram143_checked

def box5620_11_gram135 : Tree 12 := .split 2 0xa1737196 3 9 (-161792147143167) box5620_11_gram136 box5620_11_gram137
private theorem box5620_11_gram135_checked : box5620_11_gram135.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram134_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram135_run box5620_11_gram135_left_eq box5620_11_gram135_right_eq box5620_11_gram136_checked box5620_11_gram137_checked

private def box5620_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram134_right.bind (run row5620Orientation.signs 8 0x321032969286218681948261984198219321813021303210839692862186819480628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_11_gram144_run0 : Option (Grid 12) := box5620_11_gram144_run0Rows.map Grid.ofRows
private theorem box5620_11_gram144_run0_eq : (box5620_11_gram134_right.bind (run row5620Orientation.signs 8 0x321032969286218681948261984198219321813021303210839692862186819480628291984180318130806282918031839681949321)) = box5620_11_gram144_run0 := by decide +kernel

private def box5620_11_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram144_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819482619841982193218130213032108396928621868194806282919841))).map Grid.toRows)
private def box5620_11_gram144_run8 : Option (Grid 12) := box5620_11_gram144_run8Rows.map Grid.ofRows
private theorem box5620_11_gram144_run8_eq : (box5620_11_gram144_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819482619841982193218130213032108396928621868194806282919841)) = box5620_11_gram144_run8 := by decide +kernel

private def box5620_11_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram144_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194826198419821932181302130))).map Grid.toRows)
private def box5620_11_gram144_run16 : Option (Grid 12) := box5620_11_gram144_run16Rows.map Grid.ofRows
private theorem box5620_11_gram144_run16_eq : (box5620_11_gram144_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194826198419821932181302130)) = box5620_11_gram144_run16 := by decide +kernel

private def box5620_11_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram144_run16.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_11_gram144_run24 : Option (Grid 12) := box5620_11_gram144_run24Rows.map Grid.ofRows
private theorem box5620_11_gram144_run24_eq : (box5620_11_gram144_run16.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_11_gram144_run24 := by decide +kernel

private theorem box5620_11_gram144_run : box5620_11_gram134_right.bind (run row5620Orientation.signs 27 0x321032969286218681948261984198219321813021303210839692862186819480628291984180318130806282918031839681949321) = box5620_11_gram144_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x321032969286218681948261984198219321813021303210839692862186819480628291984180318130806282918031839681949321 box5620_11_gram144_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329692862186819482619841982193218130213032108396928621868194806282919841 box5620_11_gram144_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x32103296928621868194826198419821932181302130 box5620_11_gram144_run16_eq (box5620_11_gram144_run24_eq)))

def box5620_11_gram144 : Tree 12 := .close 27 0x321032969286218681948261984198219321813021303210839692862186819480628291984180318130806282918031839681949321
private theorem box5620_11_gram144_checked : box5620_11_gram144.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram134_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram144_run (by decide +kernel)

def box5620_11_gram134 : Tree 12 := .split 6 0x93767693a397937676939073 1 9 (66840863519282) box5620_11_gram135 box5620_11_gram144
theorem box5620_11_gram134_checked : box5620_11_gram134.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram134_run box5620_11_gram134_left_eq box5620_11_gram134_right_eq box5620_11_gram135_checked box5620_11_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
