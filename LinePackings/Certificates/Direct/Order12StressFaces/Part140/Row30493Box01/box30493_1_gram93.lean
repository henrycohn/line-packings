module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram85_right.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_1_gram93_run0 : Option (Grid 12) := box30493_1_gram93_run0Rows.map Grid.ofRows
private theorem box30493_1_gram93_run0_eq : (box30493_1_gram85_right.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_1_gram93_run0 := by decide +kernel

private theorem box30493_1_gram93_run : box30493_1_gram85_right.bind (run row30493Orientation.signs 2 0x87207032) = box30493_1_gram93_run0 :=
  box30493_1_gram93_run0_eq

private def box30493_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram93_run0 0 0 3 5 (-38411486819983) false).map Grid.toRows)
private def box30493_1_gram93_left : Option (Grid 12) := box30493_1_gram93_leftRows.map Grid.ofRows
private theorem box30493_1_gram93_left_eq : splitChild? row30493Orientation.signs box30493_1_gram93_run0 0 0 3 5 (-38411486819983) false = box30493_1_gram93_left := by decide +kernel

private def box30493_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram93_run0 0 0 3 5 (-38411486819983) true).map Grid.toRows)
private def box30493_1_gram93_right : Option (Grid 12) := box30493_1_gram93_rightRows.map Grid.ofRows
private theorem box30493_1_gram93_right_eq : splitChild? row30493Orientation.signs box30493_1_gram93_run0 0 0 3 5 (-38411486819983) true = box30493_1_gram93_right := by decide +kernel

private def box30493_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram93_left.bind (run row30493Orientation.signs 13 0x8732872080738720807387208073872080738720807387538253))).map Grid.toRows)
private def box30493_1_gram94_run0 : Option (Grid 12) := box30493_1_gram94_run0Rows.map Grid.ofRows
private theorem box30493_1_gram94_run0_eq : (box30493_1_gram93_left.bind (run row30493Orientation.signs 13 0x8732872080738720807387208073872080738720807387538253)) = box30493_1_gram94_run0 := by decide +kernel

private theorem box30493_1_gram94_run : box30493_1_gram93_left.bind (run row30493Orientation.signs 13 0x8732872080738720807387208073872080738720807387538253) = box30493_1_gram94_run0 :=
  box30493_1_gram94_run0_eq

private def box30493_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram94_run0 0 0 2 3 (97738368295837) false).map Grid.toRows)
private def box30493_1_gram94_left : Option (Grid 12) := box30493_1_gram94_leftRows.map Grid.ofRows
private theorem box30493_1_gram94_left_eq : splitChild? row30493Orientation.signs box30493_1_gram94_run0 0 0 2 3 (97738368295837) false = box30493_1_gram94_left := by decide +kernel

private def box30493_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram94_run0 0 0 2 3 (97738368295837) true).map Grid.toRows)
private def box30493_1_gram94_right : Option (Grid 12) := box30493_1_gram94_rightRows.map Grid.ofRows
private theorem box30493_1_gram94_right_eq : splitChild? row30493Orientation.signs box30493_1_gram94_run0 0 0 2 3 (97738368295837) true = box30493_1_gram94_right := by decide +kernel

private def box30493_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram94_left.bind (run row30493Orientation.signs 18 0xa2b73120a7b3b0724051816021602150b37580738653b253635260529832753270325032))).map Grid.toRows)
private def box30493_1_gram95_run0 : Option (Grid 12) := box30493_1_gram95_run0Rows.map Grid.ofRows
private theorem box30493_1_gram95_run0_eq : (box30493_1_gram94_left.bind (run row30493Orientation.signs 18 0xa2b73120a7b3b0724051816021602150b37580738653b253635260529832753270325032)) = box30493_1_gram95_run0 := by decide +kernel

private theorem box30493_1_gram95_run : box30493_1_gram94_left.bind (run row30493Orientation.signs 18 0xa2b73120a7b3b0724051816021602150b37580738653b253635260529832753270325032) = box30493_1_gram95_run0 :=
  box30493_1_gram95_run0_eq

private def box30493_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram95_run0 0 0 3 5 (-50276863115154) false).map Grid.toRows)
private def box30493_1_gram95_left : Option (Grid 12) := box30493_1_gram95_leftRows.map Grid.ofRows
private theorem box30493_1_gram95_left_eq : splitChild? row30493Orientation.signs box30493_1_gram95_run0 0 0 3 5 (-50276863115154) false = box30493_1_gram95_left := by decide +kernel

private def box30493_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram95_run0 0 0 3 5 (-50276863115154) true).map Grid.toRows)
private def box30493_1_gram95_right : Option (Grid 12) := box30493_1_gram95_rightRows.map Grid.ofRows
private theorem box30493_1_gram95_right_eq : splitChild? row30493Orientation.signs box30493_1_gram95_run0 0 0 3 5 (-50276863115154) true = box30493_1_gram95_right := by decide +kernel

private def box30493_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram95_left.bind (run row30493Orientation.signs 32 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6a685a18561859175a7b3a5b3b953b85398539753b253b86081607160216021508120a3b86185b37580739563b853875386537653825381536352605275325032))).map Grid.toRows)
private def box30493_1_gram96_run0 : Option (Grid 12) := box30493_1_gram96_run0Rows.map Grid.ofRows
private theorem box30493_1_gram96_run0_eq : (box30493_1_gram95_left.bind (run row30493Orientation.signs 32 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6a685a18561859175a7b3a5b3b953b85398539753b253b86081607160216021508120a3b86185b37580739563b853875386537653825381536352605275325032)) = box30493_1_gram96_run0 := by decide +kernel

private def box30493_1_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram96_run0.bind (run row30493Orientation.signs 28 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6))).map Grid.toRows)
private def box30493_1_gram96_run32 : Option (Grid 12) := box30493_1_gram96_run32Rows.map Grid.ofRows
private theorem box30493_1_gram96_run32_eq : (box30493_1_gram96_run0.bind (run row30493Orientation.signs 28 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6)) = box30493_1_gram96_run32 := by decide +kernel

private theorem box30493_1_gram96_run : box30493_1_gram95_left.bind (run row30493Orientation.signs 60 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6a685a18561859175a7b3a5b3b953b85398539753b253b86081607160216021508120a3b86185b37580739563b853875386537653825381536352605275325032) = box30493_1_gram96_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6a685a18561859175a7b3a5b3b953b85398539753b253b86081607160216021508120a3b86185b37580739563b853875386537653825381536352605275325032 box30493_1_gram96_run0_eq (box30493_1_gram96_run32_eq)

def box30493_1_gram96 : Tree 12 := .close 60 0x31baa3b83196618591a4a194a982a941b8a0a28081608120a076a1856185a6b3a5b3a2b3b1532153b072a051816081203120a3b8a5b792b6a685a18561859175a7b3a5b3b953b85398539753b253b86081607160216021508120a3b86185b37580739563b853875386537653825381536352605275325032
private theorem box30493_1_gram96_checked : box30493_1_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram95_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram96_run (by decide +kernel)

private def box30493_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram95_right.bind (run row30493Orientation.signs 32 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753b253b1538492a76154614051a680816071604210a3b8a5b792b66185b975b3758265a0838073b5639563b8539853875386537653425321536352605275325032))).map Grid.toRows)
private def box30493_1_gram97_run0 : Option (Grid 12) := box30493_1_gram97_run0Rows.map Grid.ofRows
private theorem box30493_1_gram97_run0_eq : (box30493_1_gram95_right.bind (run row30493Orientation.signs 32 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753b253b1538492a76154614051a680816071604210a3b8a5b792b66185b975b3758265a0838073b5639563b8539853875386537653425321536352605275325032)) = box30493_1_gram97_run0 := by decide +kernel

private def box30493_1_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram97_run0.bind (run row30493Orientation.signs 32 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753))).map Grid.toRows)
private def box30493_1_gram97_run32 : Option (Grid 12) := box30493_1_gram97_run32Rows.map Grid.ofRows
private theorem box30493_1_gram97_run32_eq : (box30493_1_gram97_run0.bind (run row30493Orientation.signs 32 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753)) = box30493_1_gram97_run32 := by decide +kernel

private def box30493_1_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram97_run32.bind (run row30493Orientation.signs 9 0x764176217460745074307130213031206410))).map Grid.toRows)
private def box30493_1_gram97_run64 : Option (Grid 12) := box30493_1_gram97_run64Rows.map Grid.ofRows
private theorem box30493_1_gram97_run64_eq : (box30493_1_gram97_run32.bind (run row30493Orientation.signs 9 0x764176217460745074307130213031206410)) = box30493_1_gram97_run64 := by decide +kernel

private theorem box30493_1_gram97_run : box30493_1_gram95_right.bind (run row30493Orientation.signs 73 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753b253b1538492a76154614051a680816071604210a3b8a5b792b66185b975b3758265a0838073b5639563b8539853875386537653425321536352605275325032) = box30493_1_gram97_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753b253b1538492a76154614051a680816071604210a3b8a5b792b66185b975b3758265a0838073b5639563b8539853875386537653425321536352605275325032 box30493_1_gram97_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753 box30493_1_gram97_run32_eq (box30493_1_gram97_run64_eq))

def box30493_1_gram97 : Tree 12 := .close 73 0x764176217460745074307130213031206410541074ba40ba64b921b7a07671b531b56185b194b953b072a761a061a0514051a680b4804380b86081607160a176a07676b56185b3759175a083b563b8539753b253b1538492a76154614051a680816071604210a3b8a5b792b66185b975b3758265a0838073b5639563b8539853875386537653425321536352605275325032
private theorem box30493_1_gram97_checked : box30493_1_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram95_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram97_run (by decide +kernel)

def box30493_1_gram95 : Tree 12 := .split 18 0xa2b73120a7b3b0724051816021602150b37580738653b253635260529832753270325032 3 5 (-50276863115154) box30493_1_gram96 box30493_1_gram97
private theorem box30493_1_gram95_checked : box30493_1_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram94_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram95_run box30493_1_gram95_left_eq box30493_1_gram95_right_eq box30493_1_gram96_checked box30493_1_gram97_checked

private def box30493_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram94_right.bind (run row30493Orientation.signs 25 0x849281204210a7b32153b07240313120a3b8b85340512160b375807350738653b25382534253635260529832753270325032))).map Grid.toRows)
private def box30493_1_gram98_run0 : Option (Grid 12) := box30493_1_gram98_run0Rows.map Grid.ofRows
private theorem box30493_1_gram98_run0_eq : (box30493_1_gram94_right.bind (run row30493Orientation.signs 25 0x849281204210a7b32153b07240313120a3b8b85340512160b375807350738653b25382534253635260529832753270325032)) = box30493_1_gram98_run0 := by decide +kernel

private theorem box30493_1_gram98_run : box30493_1_gram94_right.bind (run row30493Orientation.signs 25 0x849281204210a7b32153b07240313120a3b8b85340512160b375807350738653b25382534253635260529832753270325032) = box30493_1_gram98_run0 :=
  box30493_1_gram98_run0_eq

private def box30493_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram98_run0 0 0 3 5 (-50276863115154) false).map Grid.toRows)
private def box30493_1_gram98_left : Option (Grid 12) := box30493_1_gram98_leftRows.map Grid.ofRows
private theorem box30493_1_gram98_left_eq : splitChild? row30493Orientation.signs box30493_1_gram98_run0 0 0 3 5 (-50276863115154) false = box30493_1_gram98_left := by decide +kernel

private def box30493_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram98_run0 0 0 3 5 (-50276863115154) true).map Grid.toRows)
private def box30493_1_gram98_right : Option (Grid 12) := box30493_1_gram98_rightRows.map Grid.ofRows
private theorem box30493_1_gram98_right_eq : splitChild? row30493Orientation.signs box30493_1_gram98_run0 0 0 3 5 (-50276863115154) true = box30493_1_gram98_right := by decide +kernel

private def box30493_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram98_left.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3b153b480b45081203120a3b8a185b85321538492b0725481403181602160812031206185b375b075a5b38073507387538653b2538253815321536352605275325032))).map Grid.toRows)
private def box30493_1_gram99_run0 : Option (Grid 12) := box30493_1_gram99_run0Rows.map Grid.ofRows
private theorem box30493_1_gram99_run0_eq : (box30493_1_gram98_left.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3b153b480b45081203120a3b8a185b85321538492b0725481403181602160812031206185b375b075a5b38073507387538653b2538253815321536352605275325032)) = box30493_1_gram99_run0 := by decide +kernel

private def box30493_1_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram99_run0.bind (run row30493Orientation.signs 5 0x81baa185b1a4a5b3b153))).map Grid.toRows)
private def box30493_1_gram99_run32 : Option (Grid 12) := box30493_1_gram99_run32Rows.map Grid.ofRows
private theorem box30493_1_gram99_run32_eq : (box30493_1_gram99_run0.bind (run row30493Orientation.signs 5 0x81baa185b1a4a5b3b153)) = box30493_1_gram99_run32 := by decide +kernel

private theorem box30493_1_gram99_run : box30493_1_gram98_left.bind (run row30493Orientation.signs 37 0x81baa185b1a4a5b3b153b480b45081203120a3b8a185b85321538492b0725481403181602160812031206185b375b075a5b38073507387538653b2538253815321536352605275325032) = box30493_1_gram99_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x81baa185b1a4a5b3b153b480b45081203120a3b8a185b85321538492b0725481403181602160812031206185b375b075a5b38073507387538653b2538253815321536352605275325032 box30493_1_gram99_run0_eq (box30493_1_gram99_run32_eq)

def box30493_1_gram99 : Tree 12 := .close 37 0x81baa185b1a4a5b3b153b480b45081203120a3b8a185b85321538492b0725481403181602160812031206185b375b075a5b38073507387538653b2538253815321536352605275325032
private theorem box30493_1_gram99_checked : box30493_1_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram99_run (by decide +kernel)

private def box30493_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram98_right.bind (run row30493Orientation.signs 32 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b9539753b1535481a7614051a680b480b8608160716021608120a3b8a1856185b375a5b3a08380739563b063b8538753865376538153215363526052753250328160))).map Grid.toRows)
private def box30493_1_gram100_run0 : Option (Grid 12) := box30493_1_gram100_run0Rows.map Grid.ofRows
private theorem box30493_1_gram100_run0_eq : (box30493_1_gram98_right.bind (run row30493Orientation.signs 32 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b9539753b1535481a7614051a680b480b8608160716021608120a3b8a1856185b375a5b3a08380739563b063b8538753865376538153215363526052753250328160)) = box30493_1_gram100_run0 := by decide +kernel

private def box30493_1_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram100_run0.bind (run row30493Orientation.signs 23 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b953))).map Grid.toRows)
private def box30493_1_gram100_run32 : Option (Grid 12) := box30493_1_gram100_run32Rows.map Grid.ofRows
private theorem box30493_1_gram100_run32_eq : (box30493_1_gram100_run0.bind (run row30493Orientation.signs 23 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b953)) = box30493_1_gram100_run32 := by decide +kernel

private theorem box30493_1_gram100_run : box30493_1_gram98_right.bind (run row30493Orientation.signs 55 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b9539753b1535481a7614051a680b480b8608160716021608120a3b8a1856185b375a5b3a08380739563b063b8538753865376538153215363526052753250328160) = box30493_1_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b9539753b1535481a7614051a680b480b8608160716021608120a3b8a1856185b375a5b3a08380739563b063b8538753865376538153215363526052753250328160 box30493_1_gram100_run0_eq (box30493_1_gram100_run32_eq)

def box30493_1_gram100 : Tree 12 := .close 55 0x917471545493745374b154b143b1b4a1b531b431543143807160312074ba71baa1b791b631b56185b1a4a1b3b9539753b1535481a7614051a680b480b8608160716021608120a3b8a1856185b375a5b3a08380739563b063b8538753865376538153215363526052753250328160
private theorem box30493_1_gram100_checked : box30493_1_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram100_run (by decide +kernel)

def box30493_1_gram98 : Tree 12 := .split 25 0x849281204210a7b32153b07240313120a3b8b85340512160b375807350738653b25382534253635260529832753270325032 3 5 (-50276863115154) box30493_1_gram99 box30493_1_gram100
private theorem box30493_1_gram98_checked : box30493_1_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram94_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram98_run box30493_1_gram98_left_eq box30493_1_gram98_right_eq box30493_1_gram99_checked box30493_1_gram100_checked

def box30493_1_gram94 : Tree 12 := .split 13 0x8732872080738720807387208073872080738720807387538253 2 3 (97738368295837) box30493_1_gram95 box30493_1_gram98
private theorem box30493_1_gram94_checked : box30493_1_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram93_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram94_run box30493_1_gram94_left_eq box30493_1_gram94_right_eq box30493_1_gram95_checked box30493_1_gram98_checked

private def box30493_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram93_right.bind (run row30493Orientation.signs 29 0x42108073215387323120a3b821608265a7b36052405186b0872050b38073b0728720b37580739563b853985387538653b2534253635275325032))).map Grid.toRows)
private def box30493_1_gram101_run0 : Option (Grid 12) := box30493_1_gram101_run0Rows.map Grid.ofRows
private theorem box30493_1_gram101_run0_eq : (box30493_1_gram93_right.bind (run row30493Orientation.signs 29 0x42108073215387323120a3b821608265a7b36052405186b0872050b38073b0728720b37580739563b853985387538653b2534253635275325032)) = box30493_1_gram101_run0 := by decide +kernel

private theorem box30493_1_gram101_run : box30493_1_gram93_right.bind (run row30493Orientation.signs 29 0x42108073215387323120a3b821608265a7b36052405186b0872050b38073b0728720b37580739563b853985387538653b2534253635275325032) = box30493_1_gram101_run0 :=
  box30493_1_gram101_run0_eq

private def box30493_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram101_run0 0 0 2 3 (97738368295837) false).map Grid.toRows)
private def box30493_1_gram101_left : Option (Grid 12) := box30493_1_gram101_leftRows.map Grid.ofRows
private theorem box30493_1_gram101_left_eq : splitChild? row30493Orientation.signs box30493_1_gram101_run0 0 0 2 3 (97738368295837) false = box30493_1_gram101_left := by decide +kernel

private def box30493_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram101_run0 0 0 2 3 (97738368295837) true).map Grid.toRows)
private def box30493_1_gram101_right : Option (Grid 12) := box30493_1_gram101_rightRows.map Grid.ofRows
private theorem box30493_1_gram101_right_eq : splitChild? row30493Orientation.signs box30493_1_gram101_run0 0 0 2 3 (97738368295837) true = box30493_1_gram101_right := by decide +kernel

private def box30493_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram101_left.bind (run row30493Orientation.signs 32 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a7614051a680b4804380b86071607620421092b676b563b5b3758265a0838073b563b95386537653b253925321538492b072635260528732953275327032503286b0))).map Grid.toRows)
private def box30493_1_gram102_run0 : Option (Grid 12) := box30493_1_gram102_run0Rows.map Grid.ofRows
private theorem box30493_1_gram102_run0_eq : (box30493_1_gram101_left.bind (run row30493Orientation.signs 32 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a7614051a680b4804380b86071607620421092b676b563b5b3758265a0838073b563b95386537653b253925321538492b072635260528732953275327032503286b0)) = box30493_1_gram102_run0 := by decide +kernel

private def box30493_1_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram102_run0.bind (run row30493Orientation.signs 32 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a761))).map Grid.toRows)
private def box30493_1_gram102_run32 : Option (Grid 12) := box30493_1_gram102_run32Rows.map Grid.ofRows
private theorem box30493_1_gram102_run32_eq : (box30493_1_gram102_run0.bind (run row30493Orientation.signs 32 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a761)) = box30493_1_gram102_run32 := by decide +kernel

private def box30493_1_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram102_run32.bind (run row30493Orientation.signs 3 0x9043905243b1))).map Grid.toRows)
private def box30493_1_gram102_run64 : Option (Grid 12) := box30493_1_gram102_run64Rows.map Grid.ofRows
private theorem box30493_1_gram102_run64_eq : (box30493_1_gram102_run32.bind (run row30493Orientation.signs 3 0x9043905243b1)) = box30493_1_gram102_run64 := by decide +kernel

private theorem box30493_1_gram102_run : box30493_1_gram101_left.bind (run row30493Orientation.signs 67 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a7614051a680b4804380b86071607620421092b676b563b5b3758265a0838073b563b95386537653b253925321538492b072635260528732953275327032503286b0) = box30493_1_gram102_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a7614051a680b4804380b86071607620421092b676b563b5b3758265a0838073b563b95386537653b253925321538492b072635260528732953275327032503286b0 box30493_1_gram102_run0_eq (run_from_eq row30493Orientation.signs 32 3 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a761 box30493_1_gram102_run32_eq (box30493_1_gram102_run64_eq))

def box30493_1_gram102 : Tree 12 := .close 67 0x9043905243b150b140b14391b0514051b43131b0b1309130549731b5b375b1947493b9539753b07290729532b48074ba92b69175b563b953b8539753b2538492b0729532a7614051a680b4804380b86071607620421092b676b563b5b3758265a0838073b563b95386537653b253925321538492b072635260528732953275327032503286b0
private theorem box30493_1_gram102_checked : box30493_1_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram101_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram102_run (by decide +kernel)

private def box30493_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram101_right.bind (run row30493Orientation.signs 32 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563b853b1538492b072405186b0a680816071604210a3b8b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b081203120))).map Grid.toRows)
private def box30493_1_gram103_run0 : Option (Grid 12) := box30493_1_gram103_run0Rows.map Grid.ofRows
private theorem box30493_1_gram103_run0_eq : (box30493_1_gram101_right.bind (run row30493Orientation.signs 32 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563b853b1538492b072405186b0a680816071604210a3b8b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b081203120)) = box30493_1_gram103_run0 := by decide +kernel

private def box30493_1_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram103_run0.bind (run row30493Orientation.signs 12 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563))).map Grid.toRows)
private def box30493_1_gram103_run32 : Option (Grid 12) := box30493_1_gram103_run32Rows.map Grid.ofRows
private theorem box30493_1_gram103_run32_eq : (box30493_1_gram103_run0.bind (run row30493Orientation.signs 12 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563)) = box30493_1_gram103_run32 := by decide +kernel

private theorem box30493_1_gram103_run : box30493_1_gram101_right.bind (run row30493Orientation.signs 44 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563b853b1538492b072405186b0a680816071604210a3b8b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b081203120) = box30493_1_gram103_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563b853b1538492b072405186b0a680816071604210a3b8b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b081203120 box30493_1_gram103_run0_eq (box30493_1_gram103_run32_eq)

def box30493_1_gram103 : Tree 12 := .close 44 0x7130312021b771b531b5b1a4b480a17676b56185a7b3b563b853b1538492b072405186b0a680816071604210a3b8b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b081203120
private theorem box30493_1_gram103_checked : box30493_1_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram101_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram103_run (by decide +kernel)

def box30493_1_gram101 : Tree 12 := .split 29 0x42108073215387323120a3b821608265a7b36052405186b0872050b38073b0728720b37580739563b853985387538653b2534253635275325032 2 3 (97738368295837) box30493_1_gram102 box30493_1_gram103
private theorem box30493_1_gram101_checked : box30493_1_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram93_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram101_run box30493_1_gram101_left_eq box30493_1_gram101_right_eq box30493_1_gram102_checked box30493_1_gram103_checked

def box30493_1_gram93 : Tree 12 := .split 2 0x87207032 3 5 (-38411486819983) box30493_1_gram94 box30493_1_gram101
theorem box30493_1_gram93_checked : box30493_1_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram93_run box30493_1_gram93_left_eq box30493_1_gram93_right_eq box30493_1_gram94_checked box30493_1_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
