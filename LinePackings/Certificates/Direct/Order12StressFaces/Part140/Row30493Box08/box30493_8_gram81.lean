module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram80_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
private def box30493_8_gram81_run0 : Option (Grid 12) := box30493_8_gram81_run0Rows.map Grid.ofRows
private theorem box30493_8_gram81_run0_eq : (box30493_8_gram80_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_8_gram81_run0 := by decide +kernel

private theorem box30493_8_gram81_run : box30493_8_gram80_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_8_gram81_run0 :=
  box30493_8_gram81_run0_eq

private def box30493_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram81_run0 0 0 2 3 (103116809605574) false).map Grid.toRows)
private def box30493_8_gram81_left : Option (Grid 12) := box30493_8_gram81_leftRows.map Grid.ofRows
private theorem box30493_8_gram81_left_eq : splitChild? row30493Orientation.signs box30493_8_gram81_run0 0 0 2 3 (103116809605574) false = box30493_8_gram81_left := by decide +kernel

private def box30493_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram81_run0 0 0 2 3 (103116809605574) true).map Grid.toRows)
private def box30493_8_gram81_right : Option (Grid 12) := box30493_8_gram81_rightRows.map Grid.ofRows
private theorem box30493_8_gram81_right_eq : splitChild? row30493Orientation.signs box30493_8_gram81_run0 0 0 2 3 (103116809605574) true = box30493_8_gram81_right := by decide +kernel

private def box30493_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram81_left.bind (run row30493Orientation.signs 8 0x60727650872071207032503240313120))).map Grid.toRows)
private def box30493_8_gram82_run0 : Option (Grid 12) := box30493_8_gram82_run0Rows.map Grid.ofRows
private theorem box30493_8_gram82_run0_eq : (box30493_8_gram81_left.bind (run row30493Orientation.signs 8 0x60727650872071207032503240313120)) = box30493_8_gram82_run0 := by decide +kernel

private theorem box30493_8_gram82_run : box30493_8_gram81_left.bind (run row30493Orientation.signs 8 0x60727650872071207032503240313120) = box30493_8_gram82_run0 :=
  box30493_8_gram82_run0_eq

private def box30493_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram82_run0 0 0 3 5 (-103116809605574) false).map Grid.toRows)
private def box30493_8_gram82_left : Option (Grid 12) := box30493_8_gram82_leftRows.map Grid.ofRows
private theorem box30493_8_gram82_left_eq : splitChild? row30493Orientation.signs box30493_8_gram82_run0 0 0 3 5 (-103116809605574) false = box30493_8_gram82_left := by decide +kernel

private def box30493_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram82_run0 0 0 3 5 (-103116809605574) true).map Grid.toRows)
private def box30493_8_gram82_right : Option (Grid 12) := box30493_8_gram82_rightRows.map Grid.ofRows
private theorem box30493_8_gram82_right_eq : splitChild? row30493Orientation.signs box30493_8_gram82_run0 0 0 3 5 (-103116809605574) true = box30493_8_gram82_right := by decide +kernel

private def box30493_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram82_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b475749254715061743142314031b860b56086507450743043105496b0759783807387534392607275626152763250614231403131206410715361532153635295325032))).map Grid.toRows)
private def box30493_8_gram83_run0 : Option (Grid 12) := box30493_8_gram83_run0Rows.map Grid.ofRows
private theorem box30493_8_gram83_run0_eq : (box30493_8_gram82_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b475749254715061743142314031b860b56086507450743043105496b0759783807387534392607275626152763250614231403131206410715361532153635295325032)) = box30493_8_gram83_run0 := by decide +kernel

private def box30493_8_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram83_run0.bind (run row30493Orientation.signs 19 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b4757492))).map Grid.toRows)
private def box30493_8_gram83_run32 : Option (Grid 12) := box30493_8_gram83_run32Rows.map Grid.ofRows
private theorem box30493_8_gram83_run32_eq : (box30493_8_gram83_run0.bind (run row30493Orientation.signs 19 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b4757492)) = box30493_8_gram83_run32 := by decide +kernel

private theorem box30493_8_gram83_run : box30493_8_gram82_left.bind (run row30493Orientation.signs 51 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b475749254715061743142314031b860b56086507450743043105496b0759783807387534392607275626152763250614231403131206410715361532153635295325032) = box30493_8_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b475749254715061743142314031b860b56086507450743043105496b0759783807387534392607275626152763250614231403131206410715361532153635295325032 box30493_8_gram83_run0_eq (box30493_8_gram83_run32_eq)

def box30493_8_gram83 : Tree 12 := .close 51 0x638586b0b8a0b0a8b061a041b8604085b075b1a4a184b16081608650b45084ba5497b475749254715061743142314031b860b56086507450743043105496b0759783807387534392607275626152763250614231403131206410715361532153635295325032
private theorem box30493_8_gram83_checked : box30493_8_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram83_run (by decide +kernel)

private def box30493_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram82_right.bind (run row30493Orientation.signs 1 0xb153))).map Grid.toRows)
private def box30493_8_gram84_run0 : Option (Grid 12) := box30493_8_gram84_run0Rows.map Grid.ofRows
private theorem box30493_8_gram84_run0_eq : (box30493_8_gram82_right.bind (run row30493Orientation.signs 1 0xb153)) = box30493_8_gram84_run0 := by decide +kernel

private theorem box30493_8_gram84_run : box30493_8_gram82_right.bind (run row30493Orientation.signs 1 0xb153) = box30493_8_gram84_run0 :=
  box30493_8_gram84_run0_eq

private def box30493_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram84_run0 0 0 2 3 (97339254233611) false).map Grid.toRows)
private def box30493_8_gram84_left : Option (Grid 12) := box30493_8_gram84_leftRows.map Grid.ofRows
private theorem box30493_8_gram84_left_eq : splitChild? row30493Orientation.signs box30493_8_gram84_run0 0 0 2 3 (97339254233611) false = box30493_8_gram84_left := by decide +kernel

private def box30493_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram84_run0 0 0 2 3 (97339254233611) true).map Grid.toRows)
private def box30493_8_gram84_right : Option (Grid 12) := box30493_8_gram84_rightRows.map Grid.ofRows
private theorem box30493_8_gram84_right_eq : splitChild? row30493Orientation.signs box30493_8_gram84_run0 0 0 2 3 (97339254233611) true = box30493_8_gram84_right := by decide +kernel

private def box30493_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram84_left.bind (run row30493Orientation.signs 32 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b56084bab450548184bab450b0754392548142314031b860b5608160817384924392607276324231865071204210b075807387534392635275327032503242313120))).map Grid.toRows)
private def box30493_8_gram85_run0 : Option (Grid 12) := box30493_8_gram85_run0Rows.map Grid.ofRows
private theorem box30493_8_gram85_run0_eq : (box30493_8_gram84_left.bind (run row30493Orientation.signs 32 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b56084bab450548184bab450b0754392548142314031b860b5608160817384924392607276324231865071204210b075807387534392635275327032503242313120)) = box30493_8_gram85_run0 := by decide +kernel

private def box30493_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram85_run0.bind (run row30493Orientation.signs 20 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b560))).map Grid.toRows)
private def box30493_8_gram85_run32 : Option (Grid 12) := box30493_8_gram85_run32Rows.map Grid.ofRows
private theorem box30493_8_gram85_run32_eq : (box30493_8_gram85_run0.bind (run row30493Orientation.signs 20 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b560)) = box30493_8_gram85_run32 := by decide +kernel

private theorem box30493_8_gram85_run : box30493_8_gram84_left.bind (run row30493Orientation.signs 52 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b56084bab450548184bab450b0754392548142314031b860b5608160817384924392607276324231865071204210b075807387534392635275327032503242313120) = box30493_8_gram85_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b56084bab450548184bab450b0754392548142314031b860b5608160817384924392607276324231865071204210b075807387534392635275327032503242313120 box30493_8_gram85_run0_eq (box30493_8_gram85_run32_eq)

private def box30493_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram85_run32 0 0 3 5 (-97339254233611) false).map Grid.toRows)
private def box30493_8_gram85_left : Option (Grid 12) := box30493_8_gram85_leftRows.map Grid.ofRows
private theorem box30493_8_gram85_left_eq : splitChild? row30493Orientation.signs box30493_8_gram85_run32 0 0 3 5 (-97339254233611) false = box30493_8_gram85_left := by decide +kernel

private def box30493_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram85_run32 0 0 3 5 (-97339254233611) true).map Grid.toRows)
private def box30493_8_gram85_right : Option (Grid 12) := box30493_8_gram85_rightRows.map Grid.ofRows
private theorem box30493_8_gram85_right_eq : splitChild? row30493Orientation.signs box30493_8_gram85_run32 0 0 3 5 (-97339254233611) true = box30493_8_gram85_right := by decide +kernel

private def box30493_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram85_left.bind (run row30493Orientation.signs 32 0x853181baa185a5b3a3b1b860b560b16081608650a3b8b375b075b1a4a1b38173615360727632b860b560b1608650b45071203120a3b8b375b0758073b8538753b153215363526052753250325481))).map Grid.toRows)
private def box30493_8_gram86_run0 : Option (Grid 12) := box30493_8_gram86_run0Rows.map Grid.ofRows
private theorem box30493_8_gram86_run0_eq : (box30493_8_gram85_left.bind (run row30493Orientation.signs 32 0x853181baa185a5b3a3b1b860b560b16081608650a3b8b375b075b1a4a1b38173615360727632b860b560b1608650b45071203120a3b8b375b0758073b8538753b153215363526052753250325481)) = box30493_8_gram86_run0 := by decide +kernel

private def box30493_8_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram86_run0.bind (run row30493Orientation.signs 7 0x853181baa185a5b3a3b1b860b560))).map Grid.toRows)
private def box30493_8_gram86_run32 : Option (Grid 12) := box30493_8_gram86_run32Rows.map Grid.ofRows
private theorem box30493_8_gram86_run32_eq : (box30493_8_gram86_run0.bind (run row30493Orientation.signs 7 0x853181baa185a5b3a3b1b860b560)) = box30493_8_gram86_run32 := by decide +kernel

private theorem box30493_8_gram86_run : box30493_8_gram85_left.bind (run row30493Orientation.signs 39 0x853181baa185a5b3a3b1b860b560b16081608650a3b8b375b075b1a4a1b38173615360727632b860b560b1608650b45071203120a3b8b375b0758073b8538753b153215363526052753250325481) = box30493_8_gram86_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x853181baa185a5b3a3b1b860b560b16081608650a3b8b375b075b1a4a1b38173615360727632b860b560b1608650b45071203120a3b8b375b0758073b8538753b153215363526052753250325481 box30493_8_gram86_run0_eq (box30493_8_gram86_run32_eq)

def box30493_8_gram86 : Tree 12 := .close 39 0x853181baa185a5b3a3b1b860b560b16081608650a3b8b375b075b1a4a1b38173615360727632b860b560b1608650b45071203120a3b8b375b0758073b8538753b153215363526052753250325481
private theorem box30493_8_gram86_checked : box30493_8_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram85_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram86_run (by decide +kernel)

private def box30493_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram85_right.bind (run row30493Orientation.signs 22 0x81baa185b1a4a5b3a1b38173b560b160a3b8b375b075b860b5608160b0758073875386536352605275325032))).map Grid.toRows)
private def box30493_8_gram87_run0 : Option (Grid 12) := box30493_8_gram87_run0Rows.map Grid.ofRows
private theorem box30493_8_gram87_run0_eq : (box30493_8_gram85_right.bind (run row30493Orientation.signs 22 0x81baa185b1a4a5b3a1b38173b560b160a3b8b375b075b860b5608160b0758073875386536352605275325032)) = box30493_8_gram87_run0 := by decide +kernel

private theorem box30493_8_gram87_run : box30493_8_gram85_right.bind (run row30493Orientation.signs 22 0x81baa185b1a4a5b3a1b38173b560b160a3b8b375b075b860b5608160b0758073875386536352605275325032) = box30493_8_gram87_run0 :=
  box30493_8_gram87_run0_eq

def box30493_8_gram87 : Tree 12 := .close 22 0x81baa185b1a4a5b3a1b38173b560b160a3b8b375b075b860b5608160b0758073875386536352605275325032
private theorem box30493_8_gram87_checked : box30493_8_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram85_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram87_run (by decide +kernel)

def box30493_8_gram85 : Tree 12 := .split 52 0x84bab860b560b450b375b075548184bab450a1845481b860b56084bab450b07554814031b860b56084bab450548184bab450b0754392548142314031b860b5608160817384924392607276324231865071204210b075807387534392635275327032503242313120 3 5 (-97339254233611) box30493_8_gram86 box30493_8_gram87
private theorem box30493_8_gram85_checked : box30493_8_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram85_run box30493_8_gram85_left_eq box30493_8_gram85_right_eq box30493_8_gram86_checked box30493_8_gram87_checked

private def box30493_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram84_right.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450a3b85496b375b0754031b860b56086506410b0754392607275627632506142314031712031208073875361532153439275626352763295327032503242313120))).map Grid.toRows)
private def box30493_8_gram88_run0 : Option (Grid 12) := box30493_8_gram88_run0Rows.map Grid.ofRows
private theorem box30493_8_gram88_run0_eq : (box30493_8_gram84_right.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450a3b85496b375b0754031b860b56086506410b0754392607275627632506142314031712031208073875361532153439275626352763295327032503242313120)) = box30493_8_gram88_run0 := by decide +kernel

private def box30493_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram88_run0.bind (run row30493Orientation.signs 27 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450))).map Grid.toRows)
private def box30493_8_gram88_run32 : Option (Grid 12) := box30493_8_gram88_run32Rows.map Grid.ofRows
private theorem box30493_8_gram88_run32_eq : (box30493_8_gram88_run0.bind (run row30493Orientation.signs 27 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450)) = box30493_8_gram88_run32 := by decide +kernel

private theorem box30493_8_gram88_run : box30493_8_gram84_right.bind (run row30493Orientation.signs 59 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450a3b85496b375b0754031b860b56086506410b0754392607275627632506142314031712031208073875361532153439275626352763295327032503242313120) = box30493_8_gram88_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450a3b85496b375b0754031b860b56086506410b0754392607275627632506142314031712031208073875361532153439275626352763295327032503242313120 box30493_8_gram88_run0_eq (box30493_8_gram88_run32_eq)

def box30493_8_gram88 : Tree 12 := .close 59 0xa0b6b0a6a086b07550736072756276b1b061a061a6b0a680b560b075b1a4a083b061a041b410a3b8b375b1a4a1b3b860b560b160b450a3b85496b375b0754031b860b56086506410b0754392607275627632506142314031712031208073875361532153439275626352763295327032503242313120
private theorem box30493_8_gram88_checked : box30493_8_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram88_run (by decide +kernel)

def box30493_8_gram84 : Tree 12 := .split 1 0xb153 2 3 (97339254233611) box30493_8_gram85 box30493_8_gram88
private theorem box30493_8_gram84_checked : box30493_8_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram84_run box30493_8_gram84_left_eq box30493_8_gram84_right_eq box30493_8_gram85_checked box30493_8_gram88_checked

def box30493_8_gram82 : Tree 12 := .split 8 0x60727650872071207032503240313120 3 5 (-103116809605574) box30493_8_gram83 box30493_8_gram84
private theorem box30493_8_gram82_checked : box30493_8_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram82_run box30493_8_gram82_left_eq box30493_8_gram82_right_eq box30493_8_gram83_checked box30493_8_gram84_checked

private def box30493_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram81_right.bind (run row30493Orientation.signs 32 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430872043105496b0758073875343926072876275626152913250617631712031206410865342536153215343926352605276329532703250324231403121303120))).map Grid.toRows)
private def box30493_8_gram89_run0 : Option (Grid 12) := box30493_8_gram89_run0Rows.map Grid.ofRows
private theorem box30493_8_gram89_run0_eq : (box30493_8_gram81_right.bind (run row30493Orientation.signs 32 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430872043105496b0758073875343926072876275626152913250617631712031206410865342536153215343926352605276329532703250324231403121303120)) = box30493_8_gram89_run0 := by decide +kernel

private def box30493_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram89_run0.bind (run row30493Orientation.signs 32 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430))).map Grid.toRows)
private def box30493_8_gram89_run32 : Option (Grid 12) := box30493_8_gram89_run32Rows.map Grid.ofRows
private theorem box30493_8_gram89_run32_eq : (box30493_8_gram89_run0.bind (run row30493Orientation.signs 32 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430)) = box30493_8_gram89_run32 := by decide +kernel

private def box30493_8_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram89_run32.bind (run row30493Orientation.signs 4 0xb8a0b8608650b075))).map Grid.toRows)
private def box30493_8_gram89_run64 : Option (Grid 12) := box30493_8_gram89_run64Rows.map Grid.ofRows
private theorem box30493_8_gram89_run64_eq : (box30493_8_gram89_run32.bind (run row30493Orientation.signs 4 0xb8a0b8608650b075)) = box30493_8_gram89_run64 := by decide +kernel

private theorem box30493_8_gram89_run : box30493_8_gram81_right.bind (run row30493Orientation.signs 68 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430872043105496b0758073875343926072876275626152913250617631712031206410865342536153215343926352605276329532703250324231403121303120) = box30493_8_gram89_run64 :=
  run_from_eq row30493Orientation.signs 32 36 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430872043105496b0758073875343926072876275626152913250617631712031206410865342536153215343926352605276329532703250324231403121303120 box30493_8_gram89_run0_eq (run_from_eq row30493Orientation.signs 32 4 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430 box30493_8_gram89_run32_eq (box30493_8_gram89_run64_eq))

def box30493_8_gram89 : Tree 12 := .close 68 0xb8a0b8608650b0758073875360725072756276b1b061a0414085b1a4a184b16081608650b450872084ba5497b475b0758073749250619731543142314031b860b560865074507430872043105496b0758073875343926072876275626152913250617631712031206410865342536153215343926352605276329532703250324231403121303120
private theorem box30493_8_gram89_checked : box30493_8_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram89_run (by decide +kernel)

def box30493_8_gram81 : Tree 12 := .split 1 0x2153 2 3 (103116809605574) box30493_8_gram82 box30493_8_gram89
theorem box30493_8_gram81_checked : box30493_8_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram80_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram81_run box30493_8_gram81_left_eq box30493_8_gram81_right_eq box30493_8_gram82_checked box30493_8_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
