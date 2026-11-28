module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram4_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
private def box30129_15_gram5_run0 : Option (Grid 12) := box30129_15_gram5_run0Rows.map Grid.ofRows
private theorem box30129_15_gram5_run0_eq : (box30129_15_gram4_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_15_gram5_run0 := by decide +kernel

private theorem box30129_15_gram5_run : box30129_15_gram4_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_15_gram5_run0 :=
  box30129_15_gram5_run0_eq

private def box30129_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram5_run0 0 0 2 8 (-176082766348873) false).map Grid.toRows)
private def box30129_15_gram5_left : Option (Grid 12) := box30129_15_gram5_leftRows.map Grid.ofRows
private theorem box30129_15_gram5_left_eq : splitChild? row30129Orientation.signs box30129_15_gram5_run0 0 0 2 8 (-176082766348873) false = box30129_15_gram5_left := by decide +kernel

private def box30129_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram5_run0 0 0 2 8 (-176082766348873) true).map Grid.toRows)
private def box30129_15_gram5_right : Option (Grid 12) := box30129_15_gram5_rightRows.map Grid.ofRows
private theorem box30129_15_gram5_right_eq : splitChild? row30129Orientation.signs box30129_15_gram5_run0 0 0 2 8 (-176082766348873) true = box30129_15_gram5_right := by decide +kernel

private def box30129_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram5_left.bind (run row30129Orientation.signs 18 0xb48591545491915454919154549191545491915454919154549191545491915454919154))).map Grid.toRows)
private def box30129_15_gram6_run0 : Option (Grid 12) := box30129_15_gram6_run0Rows.map Grid.ofRows
private theorem box30129_15_gram6_run0_eq : (box30129_15_gram5_left.bind (run row30129Orientation.signs 18 0xb48591545491915454919154549191545491915454919154549191545491915454919154)) = box30129_15_gram6_run0 := by decide +kernel

private theorem box30129_15_gram6_run : box30129_15_gram5_left.bind (run row30129Orientation.signs 18 0xb48591545491915454919154549191545491915454919154549191545491915454919154) = box30129_15_gram6_run0 :=
  box30129_15_gram6_run0_eq

private def box30129_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram6_run0 0 0 5 8 (-112421498256568) false).map Grid.toRows)
private def box30129_15_gram6_left : Option (Grid 12) := box30129_15_gram6_leftRows.map Grid.ofRows
private theorem box30129_15_gram6_left_eq : splitChild? row30129Orientation.signs box30129_15_gram6_run0 0 0 5 8 (-112421498256568) false = box30129_15_gram6_left := by decide +kernel

private def box30129_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram6_run0 0 0 5 8 (-112421498256568) true).map Grid.toRows)
private def box30129_15_gram6_right : Option (Grid 12) := box30129_15_gram6_rightRows.map Grid.ofRows
private theorem box30129_15_gram6_right_eq : splitChild? row30129Orientation.signs box30129_15_gram6_run0 0 0 5 8 (-112421498256568) true = box30129_15_gram6_right := by decide +kernel

private def box30129_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram6_left.bind (run row30129Orientation.signs 32 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba815081408185ba21ba74b971b986b564b5a1b581b5b7a5ba85a2852185b265b194b084b75465828652408185ba64b8b5a8b2a8ba85b485b1857594b58498548052))).map Grid.toRows)
private def box30129_15_gram7_run0 : Option (Grid 12) := box30129_15_gram7_run0Rows.map Grid.ofRows
private theorem box30129_15_gram7_run0_eq : (box30129_15_gram6_left.bind (run row30129Orientation.signs 32 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba815081408185ba21ba74b971b986b564b5a1b581b5b7a5ba85a2852185b265b194b084b75465828652408185ba64b8b5a8b2a8ba85b485b1857594b58498548052)) = box30129_15_gram7_run0 := by decide +kernel

private def box30129_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram7_run0.bind (run row30129Orientation.signs 32 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba81))).map Grid.toRows)
private def box30129_15_gram7_run32 : Option (Grid 12) := box30129_15_gram7_run32Rows.map Grid.ofRows
private theorem box30129_15_gram7_run32_eq : (box30129_15_gram7_run0.bind (run row30129Orientation.signs 32 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba81)) = box30129_15_gram7_run32 := by decide +kernel

private def box30129_15_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram7_run32.bind (run row30129Orientation.signs 17 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1))).map Grid.toRows)
private def box30129_15_gram7_run64 : Option (Grid 12) := box30129_15_gram7_run64Rows.map Grid.ofRows
private theorem box30129_15_gram7_run64_eq : (box30129_15_gram7_run32.bind (run row30129Orientation.signs 17 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1)) = box30129_15_gram7_run64 := by decide +kernel

private theorem box30129_15_gram7_run : box30129_15_gram6_left.bind (run row30129Orientation.signs 81 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba815081408185ba21ba74b971b986b564b5a1b581b5b7a5ba85a2852185b265b194b084b75465828652408185ba64b8b5a8b2a8ba85b485b1857594b58498548052) = box30129_15_gram7_run64 :=
  run_from_eq row30129Orientation.signs 32 49 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba815081408185ba21ba74b971b986b564b5a1b581b5b7a5ba85a2852185b265b194b084b75465828652408185ba64b8b5a8b2a8ba85b485b1857594b58498548052 box30129_15_gram7_run0_eq (run_from_eq row30129Orientation.signs 32 17 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba81 box30129_15_gram7_run32_eq (box30129_15_gram7_run64_eq))

def box30129_15_gram7 : Tree 12 := .close 81 0x981090a7a0979087a0b580b57085a9547063b06280628052764298b187a176a160a1ba81a981a0815061b2514251b0519051502185ba61baa6b8a6b5a4b564b5a1b581b521b572a571956485a28542852185b26575946054658286526152a052ba815081408185ba21ba74b971b986b564b5a1b581b5b7a5ba85a2852185b265b194b084b75465828652408185ba64b8b5a8b2a8ba85b485b1857594b58498548052
private theorem box30129_15_gram7_checked : box30129_15_gram7.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram7_run (by decide +kernel)

private def box30129_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram6_right.bind (run row30129Orientation.signs 4 0x64b87594b1945491))).map Grid.toRows)
private def box30129_15_gram8_run0 : Option (Grid 12) := box30129_15_gram8_run0Rows.map Grid.ofRows
private theorem box30129_15_gram8_run0_eq : (box30129_15_gram6_right.bind (run row30129Orientation.signs 4 0x64b87594b1945491)) = box30129_15_gram8_run0 := by decide +kernel

private theorem box30129_15_gram8_run : box30129_15_gram6_right.bind (run row30129Orientation.signs 4 0x64b87594b1945491) = box30129_15_gram8_run0 :=
  box30129_15_gram8_run0_eq

private def box30129_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram8_run0 0 0 2 8 (-192890811999156) false).map Grid.toRows)
private def box30129_15_gram8_left : Option (Grid 12) := box30129_15_gram8_leftRows.map Grid.ofRows
private theorem box30129_15_gram8_left_eq : splitChild? row30129Orientation.signs box30129_15_gram8_run0 0 0 2 8 (-192890811999156) false = box30129_15_gram8_left := by decide +kernel

private def box30129_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram8_run0 0 0 2 8 (-192890811999156) true).map Grid.toRows)
private def box30129_15_gram8_right : Option (Grid 12) := box30129_15_gram8_rightRows.map Grid.ofRows
private theorem box30129_15_gram8_right_eq : splitChild? row30129Orientation.signs box30129_15_gram8_run0 0 0 2 8 (-192890811999156) true = box30129_15_gram8_right := by decide +kernel

private def box30129_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram8_left.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_15_gram9_run0 : Option (Grid 12) := box30129_15_gram9_run0Rows.map Grid.ofRows
private theorem box30129_15_gram9_run0_eq : (box30129_15_gram8_left.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_15_gram9_run0 := by decide +kernel

private theorem box30129_15_gram9_run : box30129_15_gram8_left.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_15_gram9_run0 :=
  box30129_15_gram9_run0_eq

private def box30129_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram9_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram9_left : Option (Grid 12) := box30129_15_gram9_leftRows.map Grid.ofRows
private theorem box30129_15_gram9_left_eq : splitChild? row30129Orientation.signs box30129_15_gram9_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram9_left := by decide +kernel

private def box30129_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram9_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram9_right : Option (Grid 12) := box30129_15_gram9_rightRows.map Grid.ofRows
private theorem box30129_15_gram9_right_eq : splitChild? row30129Orientation.signs box30129_15_gram9_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram9_right := by decide +kernel

private def box30129_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram9_left.bind (run row30129Orientation.signs 5 0xb56265b8b5a8b2a8a285))).map Grid.toRows)
private def box30129_15_gram10_run0 : Option (Grid 12) := box30129_15_gram10_run0Rows.map Grid.ofRows
private theorem box30129_15_gram10_run0_eq : (box30129_15_gram9_left.bind (run row30129Orientation.signs 5 0xb56265b8b5a8b2a8a285)) = box30129_15_gram10_run0 := by decide +kernel

private theorem box30129_15_gram10_run : box30129_15_gram9_left.bind (run row30129Orientation.signs 5 0xb56265b8b5a8b2a8a285) = box30129_15_gram10_run0 :=
  box30129_15_gram10_run0_eq

def box30129_15_gram10 : Tree 12 := .close 5 0xb56265b8b5a8b2a8a285
private theorem box30129_15_gram10_checked : box30129_15_gram10.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram10_run (by decide +kernel)

private def box30129_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram9_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_15_gram11_run0 : Option (Grid 12) := box30129_15_gram11_run0Rows.map Grid.ofRows
private theorem box30129_15_gram11_run0_eq : (box30129_15_gram9_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_15_gram11_run0 := by decide +kernel

private theorem box30129_15_gram11_run : box30129_15_gram9_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_15_gram11_run0 :=
  box30129_15_gram11_run0_eq

def box30129_15_gram11 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_15_gram11_checked : box30129_15_gram11.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram11_run (by decide +kernel)

def box30129_15_gram9 : Tree 12 := .split 4 0x6582865265828652 5 8 (-100068816658213) box30129_15_gram10 box30129_15_gram11
private theorem box30129_15_gram9_checked : box30129_15_gram9.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram9_run box30129_15_gram9_left_eq box30129_15_gram9_right_eq box30129_15_gram10_checked box30129_15_gram11_checked

private def box30129_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram8_right.bind (run row30129Orientation.signs 17 0xa6b89051504164b5a68564852194a68265828652408142b8b2a8a285b26565828052))).map Grid.toRows)
private def box30129_15_gram12_run0 : Option (Grid 12) := box30129_15_gram12_run0Rows.map Grid.ofRows
private theorem box30129_15_gram12_run0_eq : (box30129_15_gram8_right.bind (run row30129Orientation.signs 17 0xa6b89051504164b5a68564852194a68265828652408142b8b2a8a285b26565828052)) = box30129_15_gram12_run0 := by decide +kernel

private theorem box30129_15_gram12_run : box30129_15_gram8_right.bind (run row30129Orientation.signs 17 0xa6b89051504164b5a68564852194a68265828652408142b8b2a8a285b26565828052) = box30129_15_gram12_run0 :=
  box30129_15_gram12_run0_eq

private def box30129_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram12_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram12_left : Option (Grid 12) := box30129_15_gram12_leftRows.map Grid.ofRows
private theorem box30129_15_gram12_left_eq : splitChild? row30129Orientation.signs box30129_15_gram12_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram12_left := by decide +kernel

private def box30129_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram12_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram12_right : Option (Grid 12) := box30129_15_gram12_rightRows.map Grid.ofRows
private theorem box30129_15_gram12_right_eq : splitChild? row30129Orientation.signs box30129_15_gram12_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram12_right := by decide +kernel

private def box30129_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram12_left.bind (run row30129Orientation.signs 32 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b0527642654240815041502161ba74b9a6b864b8a6b586b581b5b7a572a5ba85648575a4b194b75421546582865261424081b5a881b5b485a485a28542852185a46565828052))).map Grid.toRows)
private def box30129_15_gram13_run0 : Option (Grid 12) := box30129_15_gram13_run0Rows.map Grid.ofRows
private theorem box30129_15_gram13_run0_eq : (box30129_15_gram12_left.bind (run row30129Orientation.signs 32 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b0527642654240815041502161ba74b9a6b864b8a6b586b581b5b7a572a5ba85648575a4b194b75421546582865261424081b5a881b5b485a485a28542852185a46565828052)) = box30129_15_gram13_run0 := by decide +kernel

private def box30129_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram13_run0.bind (run row30129Orientation.signs 32 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b05276426542))).map Grid.toRows)
private def box30129_15_gram13_run32 : Option (Grid 12) := box30129_15_gram13_run32Rows.map Grid.ofRows
private theorem box30129_15_gram13_run32_eq : (box30129_15_gram13_run0.bind (run row30129Orientation.signs 32 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b05276426542)) = box30129_15_gram13_run32 := by decide +kernel

private theorem box30129_15_gram13_run : box30129_15_gram12_left.bind (run row30129Orientation.signs 64 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b0527642654240815041502161ba74b9a6b864b8a6b586b581b5b7a572a5ba85648575a4b194b75421546582865261424081b5a881b5b485a485a28542852185a46565828052) = box30129_15_gram13_run32 :=
  run_from_eq row30129Orientation.signs 32 32 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b0527642654240815041502161ba74b9a6b864b8a6b586b581b5b7a572a5ba85648575a4b194b75421546582865261424081b5a881b5b485a485a28542852185a46565828052 box30129_15_gram13_run0_eq (box30129_15_gram13_run32_eq)

def box30129_15_gram13 : Tree 12 := .close 64 0x10b8b065806550748154b054605460737063658240628052764250616451612061baa6b864b886b5a1658165768460546073a682658286526152b0527642654240815041502161ba74b9a6b864b8a6b586b581b5b7a572a5ba85648575a4b194b75421546582865261424081b5a881b5b485a485a28542852185a46565828052
private theorem box30129_15_gram13_checked : box30129_15_gram13.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram13_run (by decide +kernel)

private def box30129_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram12_right.bind (run row30129Orientation.signs 32 0x87107195758487548154706380628152764260a161ba64b8b1a686b587a576a5a685648575a4a18472542154a092658286526152a0526142a941a6b874a886b572a5ba85a485a28542852185a46565828652))).map Grid.toRows)
private def box30129_15_gram14_run0 : Option (Grid 12) := box30129_15_gram14_run0Rows.map Grid.ofRows
private theorem box30129_15_gram14_run0_eq : (box30129_15_gram12_right.bind (run row30129Orientation.signs 32 0x87107195758487548154706380628152764260a161ba64b8b1a686b587a576a5a685648575a4a18472542154a092658286526152a0526142a941a6b874a886b572a5ba85a485a28542852185a46565828652)) = box30129_15_gram14_run0 := by decide +kernel

private def box30129_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram14_run0.bind (run row30129Orientation.signs 9 0x871071957584875481547063806281527642))).map Grid.toRows)
private def box30129_15_gram14_run32 : Option (Grid 12) := box30129_15_gram14_run32Rows.map Grid.ofRows
private theorem box30129_15_gram14_run32_eq : (box30129_15_gram14_run0.bind (run row30129Orientation.signs 9 0x871071957584875481547063806281527642)) = box30129_15_gram14_run32 := by decide +kernel

private theorem box30129_15_gram14_run : box30129_15_gram12_right.bind (run row30129Orientation.signs 41 0x87107195758487548154706380628152764260a161ba64b8b1a686b587a576a5a685648575a4a18472542154a092658286526152a0526142a941a6b874a886b572a5ba85a485a28542852185a46565828652) = box30129_15_gram14_run32 :=
  run_from_eq row30129Orientation.signs 32 9 0x87107195758487548154706380628152764260a161ba64b8b1a686b587a576a5a685648575a4a18472542154a092658286526152a0526142a941a6b874a886b572a5ba85a485a28542852185a46565828652 box30129_15_gram14_run0_eq (box30129_15_gram14_run32_eq)

def box30129_15_gram14 : Tree 12 := .close 41 0x87107195758487548154706380628152764260a161ba64b8b1a686b587a576a5a685648575a4a18472542154a092658286526152a0526142a941a6b874a886b572a5ba85a485a28542852185a46565828652
private theorem box30129_15_gram14_checked : box30129_15_gram14.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram14_run (by decide +kernel)

def box30129_15_gram12 : Tree 12 := .split 17 0xa6b89051504164b5a68564852194a68265828652408142b8b2a8a285b26565828052 5 8 (-100068816658213) box30129_15_gram13 box30129_15_gram14
private theorem box30129_15_gram12_checked : box30129_15_gram12.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram12_run box30129_15_gram12_left_eq box30129_15_gram12_right_eq box30129_15_gram13_checked box30129_15_gram14_checked

def box30129_15_gram8 : Tree 12 := .split 4 0x64b87594b1945491 2 8 (-192890811999156) box30129_15_gram9 box30129_15_gram12
private theorem box30129_15_gram8_checked : box30129_15_gram8.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram8_run box30129_15_gram8_left_eq box30129_15_gram8_right_eq box30129_15_gram9_checked box30129_15_gram12_checked

def box30129_15_gram6 : Tree 12 := .split 18 0xb48591545491915454919154549191545491915454919154549191545491915454919154 5 8 (-112421498256568) box30129_15_gram7 box30129_15_gram8
private theorem box30129_15_gram6_checked : box30129_15_gram6.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram6_run box30129_15_gram6_left_eq box30129_15_gram6_right_eq box30129_15_gram7_checked box30129_15_gram8_checked

private def box30129_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram5_right.bind (run row30129Orientation.signs 21 0x64b891545491915454917195b48575949154549191545491915454919154549191545491915454919154))).map Grid.toRows)
private def box30129_15_gram15_run0 : Option (Grid 12) := box30129_15_gram15_run0Rows.map Grid.ofRows
private theorem box30129_15_gram15_run0_eq : (box30129_15_gram5_right.bind (run row30129Orientation.signs 21 0x64b891545491915454917195b48575949154549191545491915454919154549191545491915454919154)) = box30129_15_gram15_run0 := by decide +kernel

private theorem box30129_15_gram15_run : box30129_15_gram5_right.bind (run row30129Orientation.signs 21 0x64b891545491915454917195b48575949154549191545491915454919154549191545491915454919154) = box30129_15_gram15_run0 :=
  box30129_15_gram15_run0_eq

private def box30129_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram15_run0 0 0 5 8 (-112421498256568) false).map Grid.toRows)
private def box30129_15_gram15_left : Option (Grid 12) := box30129_15_gram15_leftRows.map Grid.ofRows
private theorem box30129_15_gram15_left_eq : splitChild? row30129Orientation.signs box30129_15_gram15_run0 0 0 5 8 (-112421498256568) false = box30129_15_gram15_left := by decide +kernel

private def box30129_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram15_run0 0 0 5 8 (-112421498256568) true).map Grid.toRows)
private def box30129_15_gram15_right : Option (Grid 12) := box30129_15_gram15_rightRows.map Grid.ofRows
private theorem box30129_15_gram15_right_eq : splitChild? row30129Orientation.signs box30129_15_gram15_run0 0 0 5 8 (-112421498256568) true = box30129_15_gram15_right := by decide +kernel

private def box30129_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram15_left.bind (run row30129Orientation.signs 32 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b864b5a1b581b521b5b7a5ba85b26598b4b1942194b754b25480526542504285ba74b942b8b5a8b2a864b5b7a5b2a5ba85b485a285b185b5849854b75465825491))).map Grid.toRows)
private def box30129_15_gram16_run0 : Option (Grid 12) := box30129_15_gram16_run0Rows.map Grid.ofRows
private theorem box30129_15_gram16_run0_eq : (box30129_15_gram15_left.bind (run row30129Orientation.signs 32 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b864b5a1b581b521b5b7a5ba85b26598b4b1942194b754b25480526542504285ba74b942b8b5a8b2a864b5b7a5b2a5ba85b485a285b185b5849854b75465825491)) = box30129_15_gram16_run0 := by decide +kernel

private def box30129_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram16_run0.bind (run row30129Orientation.signs 32 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b8))).map Grid.toRows)
private def box30129_15_gram16_run32 : Option (Grid 12) := box30129_15_gram16_run32Rows.map Grid.ofRows
private theorem box30129_15_gram16_run32_eq : (box30129_15_gram16_run0.bind (run row30129Orientation.signs 32 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b8)) = box30129_15_gram16_run32 := by decide +kernel

private def box30129_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram16_run32.bind (run row30129Orientation.signs 32 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b06240626152805260527642))).map Grid.toRows)
private def box30129_15_gram16_run64 : Option (Grid 12) := box30129_15_gram16_run64Rows.map Grid.ofRows
private theorem box30129_15_gram16_run64_eq : (box30129_15_gram16_run32.bind (run row30129Orientation.signs 32 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b06240626152805260527642)) = box30129_15_gram16_run64 := by decide +kernel

private def box30129_15_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram16_run64.bind (run row30129Orientation.signs 16 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062))).map Grid.toRows)
private def box30129_15_gram16_run96 : Option (Grid 12) := box30129_15_gram16_run96Rows.map Grid.ofRows
private theorem box30129_15_gram16_run96_eq : (box30129_15_gram16_run64.bind (run row30129Orientation.signs 16 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062)) = box30129_15_gram16_run96 := by decide +kernel

private theorem box30129_15_gram16_run : box30129_15_gram15_left.bind (run row30129Orientation.signs 112 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b864b5a1b581b521b5b7a5ba85b26598b4b1942194b754b25480526542504285ba74b942b8b5a8b2a864b5b7a5b2a5ba85b485a285b185b5849854b75465825491) = box30129_15_gram16_run96 :=
  run_from_eq row30129Orientation.signs 32 80 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b864b5a1b581b521b5b7a5ba85b26598b4b1942194b754b25480526542504285ba74b942b8b5a8b2a864b5b7a5b2a5ba85b485a285b185b5849854b75465825491 box30129_15_gram16_run0_eq (run_from_eq row30129Orientation.signs 32 48 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b8 box30129_15_gram16_run32_eq (run_from_eq row30129Orientation.signs 32 16 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b06240626152805260527642 box30129_15_gram16_run64_eq (box30129_15_gram16_run96_eq)))

def box30129_15_gram16 : Tree 12 := .close 112 0x71307120721071b970b9719831a721b5b265b0655074b7546054607370634062405276426542504250b1b7a187a190816081a361645131707198a6b586b564b542b5a1b581b561b572a5a285b265726470638092b062406261528052605276426542504298b187a1ba8190814051502185ba42b864b5a1b581b521b592a572a57195a285b265759480926542a9b1ba819081b2519051502185ba74b971b942b864b5a1b581b521b5b7a5ba85b26598b4b1942194b754b25480526542504285ba74b942b8b5a8b2a864b5b7a5b2a5ba85b485a285b185b5849854b75465825491
private theorem box30129_15_gram16_checked : box30129_15_gram16.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram16_run (by decide +kernel)

private def box30129_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram15_right.bind (run row30129Orientation.signs 9 0x219442b8b2a8a285b265b194985465828652))).map Grid.toRows)
private def box30129_15_gram17_run0 : Option (Grid 12) := box30129_15_gram17_run0Rows.map Grid.ofRows
private theorem box30129_15_gram17_run0_eq : (box30129_15_gram15_right.bind (run row30129Orientation.signs 9 0x219442b8b2a8a285b265b194985465828652)) = box30129_15_gram17_run0 := by decide +kernel

private theorem box30129_15_gram17_run : box30129_15_gram15_right.bind (run row30129Orientation.signs 9 0x219442b8b2a8a285b265b194985465828652) = box30129_15_gram17_run0 :=
  box30129_15_gram17_run0_eq

private def box30129_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram17_run0 0 0 2 8 (-159274720698590) false).map Grid.toRows)
private def box30129_15_gram17_left : Option (Grid 12) := box30129_15_gram17_leftRows.map Grid.ofRows
private theorem box30129_15_gram17_left_eq : splitChild? row30129Orientation.signs box30129_15_gram17_run0 0 0 2 8 (-159274720698590) false = box30129_15_gram17_left := by decide +kernel

private def box30129_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram17_run0 0 0 2 8 (-159274720698590) true).map Grid.toRows)
private def box30129_15_gram17_right : Option (Grid 12) := box30129_15_gram17_rightRows.map Grid.ofRows
private theorem box30129_15_gram17_right_eq : splitChild? row30129Orientation.signs box30129_15_gram17_run0 0 0 2 8 (-159274720698590) true = box30129_15_gram17_right := by decide +kernel

private def box30129_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram17_left.bind (run row30129Orientation.signs 14 0x408161b864b5658286528152615280524051502121544285219442b8))).map Grid.toRows)
private def box30129_15_gram18_run0 : Option (Grid 12) := box30129_15_gram18_run0Rows.map Grid.ofRows
private theorem box30129_15_gram18_run0_eq : (box30129_15_gram17_left.bind (run row30129Orientation.signs 14 0x408161b864b5658286528152615280524051502121544285219442b8)) = box30129_15_gram18_run0 := by decide +kernel

private theorem box30129_15_gram18_run : box30129_15_gram17_left.bind (run row30129Orientation.signs 14 0x408161b864b5658286528152615280524051502121544285219442b8) = box30129_15_gram18_run0 :=
  box30129_15_gram18_run0_eq

private def box30129_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram18_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram18_left : Option (Grid 12) := box30129_15_gram18_leftRows.map Grid.ofRows
private theorem box30129_15_gram18_left_eq : splitChild? row30129Orientation.signs box30129_15_gram18_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram18_left := by decide +kernel

private def box30129_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram18_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram18_right : Option (Grid 12) := box30129_15_gram18_rightRows.map Grid.ofRows
private theorem box30129_15_gram18_right_eq : splitChild? row30129Orientation.signs box30129_15_gram18_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram18_right := by decide +kernel

private def box30129_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram18_left.bind (run row30129Orientation.signs 32 0x60737642604240716451704171206120721064b5719575a46054706365824062764264516051504174a886b564b561b5a485b19460546582a4526152b5a872a5b485a2854285))).map Grid.toRows)
private def box30129_15_gram19_run0 : Option (Grid 12) := box30129_15_gram19_run0Rows.map Grid.ofRows
private theorem box30129_15_gram19_run0_eq : (box30129_15_gram18_left.bind (run row30129Orientation.signs 32 0x60737642604240716451704171206120721064b5719575a46054706365824062764264516051504174a886b564b561b5a485b19460546582a4526152b5a872a5b485a2854285)) = box30129_15_gram19_run0 := by decide +kernel

private def box30129_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram19_run0.bind (run row30129Orientation.signs 3 0x607376426042))).map Grid.toRows)
private def box30129_15_gram19_run32 : Option (Grid 12) := box30129_15_gram19_run32Rows.map Grid.ofRows
private theorem box30129_15_gram19_run32_eq : (box30129_15_gram19_run0.bind (run row30129Orientation.signs 3 0x607376426042)) = box30129_15_gram19_run32 := by decide +kernel

private theorem box30129_15_gram19_run : box30129_15_gram18_left.bind (run row30129Orientation.signs 35 0x60737642604240716451704171206120721064b5719575a46054706365824062764264516051504174a886b564b561b5a485b19460546582a4526152b5a872a5b485a2854285) = box30129_15_gram19_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x60737642604240716451704171206120721064b5719575a46054706365824062764264516051504174a886b564b561b5a485b19460546582a4526152b5a872a5b485a2854285 box30129_15_gram19_run0_eq (box30129_15_gram19_run32_eq)

def box30129_15_gram19 : Tree 12 := .close 35 0x60737642604240716451704171206120721064b5719575a46054706365824062764264516051504174a886b564b561b5a485b19460546582a4526152b5a872a5b485a2854285
private theorem box30129_15_gram19_checked : box30129_15_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram19_run (by decide +kernel)

private def box30129_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram18_right.bind (run row30129Orientation.signs 30 0x21707210719575a47254706376426451612064b874a886b572a5a48572a42154605465824062a4525042408164b886b5a28542856054658286528052))).map Grid.toRows)
private def box30129_15_gram20_run0 : Option (Grid 12) := box30129_15_gram20_run0Rows.map Grid.ofRows
private theorem box30129_15_gram20_run0_eq : (box30129_15_gram18_right.bind (run row30129Orientation.signs 30 0x21707210719575a47254706376426451612064b874a886b572a5a48572a42154605465824062a4525042408164b886b5a28542856054658286528052)) = box30129_15_gram20_run0 := by decide +kernel

private theorem box30129_15_gram20_run : box30129_15_gram18_right.bind (run row30129Orientation.signs 30 0x21707210719575a47254706376426451612064b874a886b572a5a48572a42154605465824062a4525042408164b886b5a28542856054658286528052) = box30129_15_gram20_run0 :=
  box30129_15_gram20_run0_eq

def box30129_15_gram20 : Tree 12 := .close 30 0x21707210719575a47254706376426451612064b874a886b572a5a48572a42154605465824062a4525042408164b886b5a28542856054658286528052
private theorem box30129_15_gram20_checked : box30129_15_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram20_run (by decide +kernel)

def box30129_15_gram18 : Tree 12 := .split 14 0x408161b864b5658286528152615280524051502121544285219442b8 5 8 (-100068816658213) box30129_15_gram19 box30129_15_gram20
private theorem box30129_15_gram18_checked : box30129_15_gram18.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram18_run box30129_15_gram18_left_eq box30129_15_gram18_right_eq box30129_15_gram19_checked box30129_15_gram20_checked

private def box30129_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram17_right.bind (run row30129Orientation.signs 9 0x92542154612042852154615242b8b2656582))).map Grid.toRows)
private def box30129_15_gram21_run0 : Option (Grid 12) := box30129_15_gram21_run0Rows.map Grid.ofRows
private theorem box30129_15_gram21_run0_eq : (box30129_15_gram17_right.bind (run row30129Orientation.signs 9 0x92542154612042852154615242b8b2656582)) = box30129_15_gram21_run0 := by decide +kernel

private theorem box30129_15_gram21_run : box30129_15_gram17_right.bind (run row30129Orientation.signs 9 0x92542154612042852154615242b8b2656582) = box30129_15_gram21_run0 :=
  box30129_15_gram21_run0_eq

private def box30129_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram21_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram21_left : Option (Grid 12) := box30129_15_gram21_leftRows.map Grid.ofRows
private theorem box30129_15_gram21_left_eq : splitChild? row30129Orientation.signs box30129_15_gram21_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram21_left := by decide +kernel

private def box30129_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram21_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram21_right : Option (Grid 12) := box30129_15_gram21_rightRows.map Grid.ofRows
private theorem box30129_15_gram21_right_eq : splitChild? row30129Orientation.signs box30129_15_gram21_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram21_right := by decide +kernel

private def box30129_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram21_left.bind (run row30129Orientation.signs 28 0x217071207210719575a470636052764265426451502174a864b5a48572a42154a452615261b8b5a872a5b485a485a2854285b18565828152))).map Grid.toRows)
private def box30129_15_gram22_run0 : Option (Grid 12) := box30129_15_gram22_run0Rows.map Grid.ofRows
private theorem box30129_15_gram22_run0_eq : (box30129_15_gram21_left.bind (run row30129Orientation.signs 28 0x217071207210719575a470636052764265426451502174a864b5a48572a42154a452615261b8b5a872a5b485a485a2854285b18565828152)) = box30129_15_gram22_run0 := by decide +kernel

private theorem box30129_15_gram22_run : box30129_15_gram21_left.bind (run row30129Orientation.signs 28 0x217071207210719575a470636052764265426451502174a864b5a48572a42154a452615261b8b5a872a5b485a485a2854285b18565828152) = box30129_15_gram22_run0 :=
  box30129_15_gram22_run0_eq

def box30129_15_gram22 : Tree 12 := .close 28 0x217071207210719575a470636052764265426451502174a864b5a48572a42154a452615261b8b5a872a5b485a485a2854285b18565828152
private theorem box30129_15_gram22_checked : box30129_15_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram22_run (by decide +kernel)

private def box30129_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram21_right.bind (run row30129Orientation.signs 32 0x7210719872957185708581949854925421547063805260527642654287a172a164519841502161b8719864b587a572a5a2854285a185218581546582985286528152))).map Grid.toRows)
private def box30129_15_gram23_run0 : Option (Grid 12) := box30129_15_gram23_run0Rows.map Grid.ofRows
private theorem box30129_15_gram23_run0_eq : (box30129_15_gram21_right.bind (run row30129Orientation.signs 32 0x7210719872957185708581949854925421547063805260527642654287a172a164519841502161b8719864b587a572a5a2854285a185218581546582985286528152)) = box30129_15_gram23_run0 := by decide +kernel

private def box30129_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram23_run0.bind (run row30129Orientation.signs 1 0x7210))).map Grid.toRows)
private def box30129_15_gram23_run32 : Option (Grid 12) := box30129_15_gram23_run32Rows.map Grid.ofRows
private theorem box30129_15_gram23_run32_eq : (box30129_15_gram23_run0.bind (run row30129Orientation.signs 1 0x7210)) = box30129_15_gram23_run32 := by decide +kernel

private theorem box30129_15_gram23_run : box30129_15_gram21_right.bind (run row30129Orientation.signs 33 0x7210719872957185708581949854925421547063805260527642654287a172a164519841502161b8719864b587a572a5a2854285a185218581546582985286528152) = box30129_15_gram23_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x7210719872957185708581949854925421547063805260527642654287a172a164519841502161b8719864b587a572a5a2854285a185218581546582985286528152 box30129_15_gram23_run0_eq (box30129_15_gram23_run32_eq)

def box30129_15_gram23 : Tree 12 := .close 33 0x7210719872957185708581949854925421547063805260527642654287a172a164519841502161b8719864b587a572a5a2854285a185218581546582985286528152
private theorem box30129_15_gram23_checked : box30129_15_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram23_run (by decide +kernel)

def box30129_15_gram21 : Tree 12 := .split 9 0x92542154612042852154615242b8b2656582 5 8 (-100068816658213) box30129_15_gram22 box30129_15_gram23
private theorem box30129_15_gram21_checked : box30129_15_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram21_run box30129_15_gram21_left_eq box30129_15_gram21_right_eq box30129_15_gram22_checked box30129_15_gram23_checked

def box30129_15_gram17 : Tree 12 := .split 9 0x219442b8b2a8a285b265b194985465828652 2 8 (-159274720698590) box30129_15_gram18 box30129_15_gram21
private theorem box30129_15_gram17_checked : box30129_15_gram17.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram17_run box30129_15_gram17_left_eq box30129_15_gram17_right_eq box30129_15_gram18_checked box30129_15_gram21_checked

def box30129_15_gram15 : Tree 12 := .split 21 0x64b891545491915454917195b48575949154549191545491915454919154549191545491915454919154 5 8 (-112421498256568) box30129_15_gram16 box30129_15_gram17
private theorem box30129_15_gram15_checked : box30129_15_gram15.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram15_run box30129_15_gram15_left_eq box30129_15_gram15_right_eq box30129_15_gram16_checked box30129_15_gram17_checked

def box30129_15_gram5 : Tree 12 := .split 1 0x4295 2 8 (-176082766348873) box30129_15_gram6 box30129_15_gram15
theorem box30129_15_gram5_checked : box30129_15_gram5.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram5_run box30129_15_gram5_left_eq box30129_15_gram5_right_eq box30129_15_gram6_checked box30129_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
